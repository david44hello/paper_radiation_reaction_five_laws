-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import RadiationReaction.Defs
public import RadiationReaction.Proofs.BesselK

open scoped ContDiff RealInnerProductSpace
open Filter Topology MeasureTheory

@[expose] public section

namespace RadiationReaction

/-!
# Proof of Theorem 5(a): Exact Analytic Properties of the Ritus--Erber Quantum Gaunt Factor $g(\chi)$
-/

set_option maxHeartbeats 1600000

local notation "μ₊" => volume.restrict (Set.Ioi (0 : ℝ))

private noncomputable def pref : ℝ :=
  9 * Real.sqrt 3 / (8 * Real.pi)

private lemma pref_pos : 0 < pref := by
  unfold pref
  positivity

private lemma positive_ae : ∀ᵐ y : ℝ ∂μ₊, 0 < y :=
  ae_restrict_mem measurableSet_Ioi

private lemma measurable_K (ν : ℝ) : Measurable (besselK ν) := by
  let f : ℝ × ℝ → ℝ :=
    fun z => Real.exp (-z.1 * Real.cosh z.2) * Real.cosh (ν * z.2)
  have hf : Measurable f := by
    unfold f
    fun_prop
  have h : StronglyMeasurable (fun x : ℝ => ∫ t, f (x, t) ∂μ₊) :=
    hf.stronglyMeasurable.integral_prod_right
  exact h.measurable

private lemma moment_ne_zero :
    (∫ y, y ^ 2 * besselK (5 / 3) y ∂μ₊) ≠ 0 := by
  rw [besselK_moment_five_thirds]
  positivity

private lemma moment_integrable :
    Integrable (fun y : ℝ => y ^ 2 * besselK (5 / 3) y) μ₊ := by
  by_contra h
  exact moment_ne_zero (integral_undef h)

private lemma integral_strict {f g : ℝ → ℝ}
    (hf : Integrable f μ₊) (hg : Integrable g μ₊)
    (hlt : ∀ᵐ x ∂μ₊, f x < g x) :
    (∫ x, f x ∂μ₊) < ∫ x, g x ∂μ₊ := by
  have : NeZero μ₊ := ⟨by
    intro h
    have hn := moment_ne_zero
    rw [h] at hn
    simp at hn⟩
  have hle : ∀ᵐ x ∂μ₊, f x ≤ g x := hlt.mono fun _ h => h.le
  refine lt_of_le_of_ne (integral_mono_ae hf hg hle) ?_
  intro he
  have hz : (∫ x, (g x - f x) ∂μ₊) = 0 := by
    rw [integral_sub hg hf, he, sub_self]
  have hn : ∀ᵐ x ∂μ₊, 0 ≤ g x - f x :=
    hle.mono fun _ h => sub_nonneg.mpr h
  have hae := (integral_eq_zero_iff_of_nonneg_ae hn (hg.sub hf)).mp hz
  obtain ⟨x, hx, hx'⟩ := (hlt.and hae).exists
  change g x - f x = 0 at hx'
  exact (sub_pos.mpr hx).ne' hx'

private noncomputable def tail5 (y : ℝ) : ℝ :=
  ∫ x in Set.Ioi y, besselK (5 / 3) x

private noncomputable def T (y : ℝ) : ℝ :=
  y * tail5 y

private noncomputable def B (y : ℝ) : ℝ :=
  y * besselK (2 / 3) y

private lemma measurable_tail5 : Measurable tail5 := by
  let f : ℝ × ℝ → ℝ :=
    fun z => if z.1 < z.2 then besselK (5 / 3) z.2 else 0
  have hf : Measurable f := by
    exact Measurable.ite (measurableSet_lt measurable_fst measurable_snd)
      ((measurable_K (5 / 3)).comp measurable_snd) measurable_const
  have hm : StronglyMeasurable (fun y : ℝ => ∫ x : ℝ, f (y, x)) :=
    hf.stronglyMeasurable.integral_prod_right
  have he : tail5 = fun y : ℝ => ∫ x : ℝ, f (y, x) := by
    funext y
    have hi : (fun x : ℝ => f (y, x)) =
        (Set.Ioi y).indicator (besselK (5 / 3)) := by
      funext x
      by_cases h : y < x <;> simp [f, h]
    rw [hi, integral_indicator measurableSet_Ioi]
    rfl
  rw [he]
  exact hm.measurable

private lemma measurable_T : Measurable T :=
  measurable_id.mul measurable_tail5

private lemma measurable_B : Measurable B :=
  measurable_id.mul (measurable_K (2 / 3))

private lemma B_pos {y : ℝ} (hy : 0 < y) : 0 < B y :=
  mul_pos hy (besselK_pos _ hy)

private lemma B_lt_T {y : ℝ} (hy : 0 < y) : B y < T y :=
  mul_lt_mul_of_pos_left (besselK_tail_gt hy).2 hy

private lemma T_pos {y : ℝ} (hy : 0 < y) : 0 < T y :=
  lt_trans (B_pos hy) (B_lt_T hy)

private noncomputable def weight (a y : ℝ) : ℝ :=
  y / (1 + a * y) ^ 3

private noncomputable def primitive (a y : ℝ) : ℝ :=
  y ^ 2 / (2 * (1 + a * y) ^ 2)

private noncomputable def leftTerm (a x : ℝ) : ℝ :=
  primitive a x * besselK (5 / 3) x

private noncomputable def triangle (a : ℝ) (z : ℝ × ℝ) : ℝ :=
  if z.2 ≤ z.1 then weight a z.2 * besselK (5 / 3) z.1 else 0

private lemma primitive_deriv {a y : ℝ} (ha : 0 ≤ a) (hy : 0 ≤ y) :
    HasDerivAt (primitive a) (weight a y) y := by
  have hd : 0 < 1 + a * y := by positivity
  have hi := hasDerivAt_id' y
  have hn := hi.pow 2
  have hq := ((((hi.const_mul a).const_add (1 : ℝ)).pow 2).const_mul (2 : ℝ))
  have hne : 2 * (1 + a * y) ^ 2 ≠ 0 := by positivity
  unfold primitive weight
  convert hn.div hq hne using 1
  norm_num
  field_simp
  ring

private lemma weight_interval {a x : ℝ} (ha : 0 ≤ a) (hx : 0 < x) :
    IntervalIntegrable (weight a) volume 0 x := by
  have hc : ContinuousOn (weight a) (Set.uIcc 0 x) := by
    rw [Set.uIcc_of_le hx.le]
    intro y hy
    have hy' : 0 ≤ y := hy.1
    have hd : 1 + a * y ≠ 0 := by positivity
    apply ContinuousAt.continuousWithinAt
    unfold weight
    fun_prop (disch := positivity)
  exact hc.intervalIntegrable

private lemma weight_integral {a x : ℝ} (ha : 0 ≤ a) (hx : 0 < x) :
    (∫ y in Set.Ioc (0 : ℝ) x, weight a y) = primitive a x := by
  have hd : ∀ y ∈ Set.uIcc (0 : ℝ) x,
      HasDerivAt (primitive a) (weight a y) y := by
    rw [Set.uIcc_of_le hx.le]
    exact fun _ hy => primitive_deriv ha hy.1
  rw [← intervalIntegral.integral_of_le hx.le,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hd (weight_interval ha hx)]
  simp [primitive]

private lemma leftTerm_integrable {a : ℝ} (ha : 0 ≤ a) :
    Integrable (leftTerm a) μ₊ := by
  have hm : Measurable (leftTerm a) := by
    have hk := measurable_K (5 / 3)
    unfold leftTerm primitive
    fun_prop
  refine moment_integrable.mono' hm.aestronglyMeasurable ?_
  filter_upwards [positive_ae] with x hx
  have hk := besselK_pos (5 / 3) hx
  have hp : 0 ≤ primitive a x := by
    unfold primitive
    positivity
  have hq : primitive a x ≤ x ^ 2 := by
    unfold primitive
    have hd : 1 ≤ (1 + a * x) ^ 2 :=
      one_le_pow₀ (by nlinarith [mul_nonneg ha hx.le])
    rw [div_le_iff₀ (by positivity)]
    exact le_mul_of_one_le_right (sq_nonneg x) (by linarith)
  unfold leftTerm
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hp hk.le)]
  exact mul_le_mul_of_nonneg_right hq hk.le

private lemma triangle_measurable (a : ℝ) : Measurable (triangle a) := by
  have hw : Measurable (weight a) := by
    unfold weight
    fun_prop
  exact Measurable.ite (measurableSet_le measurable_snd measurable_fst)
    ((hw.comp measurable_snd).mul ((measurable_K (5 / 3)).comp measurable_fst))
    measurable_const

private lemma triangle_section (a x : ℝ) :
    (fun y => triangle a (x, y)) =
      (Set.Iic x).indicator (fun y => weight a y * besselK (5 / 3) x) := by
  funext y
  by_cases h : y ≤ x <;> simp [triangle, h]

private lemma triangle_section_integrable {a x : ℝ} (ha : 0 ≤ a) (hx : 0 < x) :
    Integrable (fun y => triangle a (x, y)) μ₊ := by
  rw [triangle_section, integrable_indicator_iff measurableSet_Iic]
  unfold IntegrableOn
  rw [Measure.restrict_restrict measurableSet_Iic, Set.inter_comm]
  have hw : IntegrableOn (weight a) (Set.Ioc 0 x) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hx.le).mp (weight_interval ha hx)
  exact hw.mul_const _

private lemma triangle_section_integral {a x : ℝ} (ha : 0 ≤ a) (hx : 0 < x) :
    (∫ y, triangle a (x, y) ∂μ₊) = leftTerm a x := by
  rw [triangle_section, integral_indicator measurableSet_Iic,
    Measure.restrict_restrict measurableSet_Iic, Set.inter_comm]
  change (∫ y in Set.Ioc (0 : ℝ) x, weight a y * besselK (5 / 3) x) = _
  rw [integral_mul_const, weight_integral ha hx]
  rfl

private lemma triangle_integrable {a : ℝ} (ha : 0 ≤ a) :
    Integrable (triangle a) (μ₊.prod μ₊) := by
  refine (integrable_prod_iff
    (triangle_measurable a).aestronglyMeasurable).mpr ⟨?_, ?_⟩
  · filter_upwards [positive_ae] with x hx
    exact triangle_section_integrable ha hx
  · refine (leftTerm_integrable ha).congr ?_
    filter_upwards [positive_ae] with x hx
    rw [← triangle_section_integral ha hx]
    apply integral_congr_ae
    filter_upwards [positive_ae] with y hy
    have hk := besselK_pos (5 / 3) hx
    have hn : 0 ≤ triangle a (x, y) := by
      unfold triangle weight
      split_ifs <;> positivity
    exact (Real.norm_of_nonneg hn).symm

private lemma triangle_other_integral (a : ℝ) {y : ℝ} (hy : 0 < y) :
    (∫ x, triangle a (x, y) ∂μ₊) = T y / (1 + a * y) ^ 3 := by
  have he : (fun x => triangle a (x, y)) =
      (Set.Ici y).indicator (fun x => weight a y * besselK (5 / 3) x) := by
    funext x
    by_cases h : y ≤ x <;> simp [triangle, h]
  have hs : Set.Ici y ⊆ Set.Ioi (0 : ℝ) :=
    fun _ hx => lt_of_lt_of_le hy hx
  rw [he, integral_indicator measurableSet_Ici,
    Measure.restrict_restrict measurableSet_Ici, Set.inter_eq_left.mpr hs,
    integral_Ici_eq_integral_Ioi, integral_const_mul]
  unfold weight T tail5
  ring

private lemma tail_identity {a : ℝ} (ha : 0 ≤ a) :
    (∫ x, leftTerm a x ∂μ₊) =
      ∫ y, T y / (1 + a * y) ^ 3 ∂μ₊ := by
  calc
    _ = ∫ x, ∫ y, triangle a (x, y) ∂μ₊ ∂μ₊ := by
      apply integral_congr_ae
      filter_upwards [positive_ae] with x hx
      exact (triangle_section_integral ha hx).symm
    _ = ∫ y, ∫ x, triangle a (x, y) ∂μ₊ ∂μ₊ :=
      integral_integral_swap (f := fun x y => triangle a (x, y))
        (triangle_integrable ha)
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [positive_ae] with y hy
      exact triangle_other_integral a hy

private lemma integral_T :
    (∫ y, T y ∂μ₊) = (1 / 2 : ℝ) * (16 * Real.pi / (9 * Real.sqrt 3)) := by
  have h := tail_identity (a := 0) le_rfl
  simp only [zero_mul, add_zero, one_pow, div_one] at h
  rw [← h, ← besselK_moment_five_thirds, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with y
  unfold leftTerm primitive
  ring

private lemma T_integrable : Integrable T μ₊ := by
  by_contra h
  have hn := integral_T
  rw [integral_undef h] at hn
  exact (show (0 : ℝ) < 1 / 2 * (16 * Real.pi / (9 * Real.sqrt 3)) by
    positivity).ne hn

private noncomputable def U (χ y : ℝ) : ℝ :=
  (3 / 2) * χ * y

private noncomputable def firstTerm (χ y : ℝ) : ℝ :=
  T y / (1 + U χ y) ^ 3

private noncomputable def secondTerm (χ y : ℝ) : ℝ :=
  (U χ y) ^ 2 * B y / (1 + U χ y) ^ 4

private noncomputable def J (χ y : ℝ) : ℝ :=
  firstTerm χ y + secondTerm χ y

private lemma U_nonneg {χ y : ℝ} (hχ : 0 ≤ χ) (hy : 0 < y) :
    0 ≤ U χ y := by
  unfold U
  positivity

private lemma first_integrable {χ : ℝ} (hχ : 0 ≤ χ) :
    Integrable (firstTerm χ) μ₊ := by
  have hm : Measurable (firstTerm χ) := by
    have ht := measurable_T
    unfold firstTerm U
    fun_prop
  refine T_integrable.mono' hm.aestronglyMeasurable ?_
  filter_upwards [positive_ae] with y hy
  have ht := T_pos hy
  have hu := U_nonneg hχ hy
  unfold firstTerm
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity),
    div_le_iff₀ (by positivity)]
  exact le_mul_of_one_le_right ht.le (one_le_pow₀ (by linarith))

private lemma second_integrable {χ : ℝ} (hχ : 0 ≤ χ) :
    Integrable (secondTerm χ) μ₊ := by
  have hm : Measurable (secondTerm χ) := by
    have hb := measurable_B
    unfold secondTerm U
    fun_prop
  refine T_integrable.mono' hm.aestronglyMeasurable ?_
  filter_upwards [positive_ae] with y hy
  have ht := T_pos hy
  have hb := B_pos hy
  have hbt := B_lt_T hy
  have hu := U_nonneg hχ hy
  have hp : U χ y ^ 2 ≤ (1 + U χ y) ^ 4 := by
    nlinarith [sq_nonneg (U χ y), pow_nonneg hu 3, pow_nonneg hu 4]
  unfold secondTerm
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity),
    div_le_iff₀ (by positivity)]
  calc
    _ ≤ U χ y ^ 2 * T y :=
      mul_le_mul_of_nonneg_left hbt.le (sq_nonneg _)
    _ = T y * U χ y ^ 2 := mul_comm _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left hp ht.le

private lemma J_integrable {χ : ℝ} (hχ : 0 ≤ χ) :
    Integrable (J χ) μ₊ :=
  (first_integrable hχ).add (second_integrable hχ)

private noncomputable def original (χ y : ℝ) : ℝ :=
  2 * y ^ 2 * besselK (5 / 3) y / (2 + 3 * χ * y) ^ 2 +
    4 * y * (3 * χ * y) ^ 2 * besselK (2 / 3) y / (2 + 3 * χ * y) ^ 4

private lemma original_split {χ y : ℝ} (hχ : 0 ≤ χ) (hy : 0 < y) :
    original χ y =
      leftTerm ((3 / 2) * χ) y + secondTerm χ y := by
  have hd : 0 < 1 + (3 / 2 : ℝ) * χ * y := by positivity
  have he : 2 + 3 * χ * y = 2 * (1 + (3 / 2 : ℝ) * χ * y) := by ring
  unfold original leftTerm primitive secondTerm U B
  rw [he]
  field_simp
  ring

private lemma gaunt_eq_J {χ : ℝ} (hχ : 0 ≤ χ) :
    gaunt χ = pref * ∫ y, J χ y ∂μ₊ := by
  change pref * (∫ y, original χ y ∂μ₊) = _
  have ha : 0 ≤ (3 / 2 : ℝ) * χ := by positivity
  have hi := leftTerm_integrable ha
  have hj := second_integrable hχ
  have he : (∫ y, original χ y ∂μ₊) =
      ∫ y, leftTerm ((3 / 2) * χ) y + secondTerm χ y ∂μ₊ := by
    apply integral_congr_ae
    filter_upwards [positive_ae] with y hy
    exact original_split hχ hy
  rw [he, integral_add hi hj, tail_identity ha]
  unfold J
  rw [integral_add (first_integrable hχ) hj]
  rfl

private lemma gaunt_eq_alt (χ : ℝ) (hχ : 0 ≤ χ) :
    gaunt χ = gauntAlt χ := by
  rw [gaunt_eq_J hχ]
  unfold gauntAlt pref
  congr 1
  apply integral_congr_ae
  filter_upwards with y
  unfold J firstTerm secondTerm U T B tail5
  ring

private lemma gaunt_zero : gaunt 0 = 1 := by
  rw [gaunt_eq_J (χ := 0) le_rfl]
  have he : J 0 = T := by
    funext y
    simp [J, firstTerm, secondTerm, U]
  rw [he, integral_T]
  unfold pref
  have hs : 0 < Real.sqrt 3 := by positivity
  have hp := Real.pi_pos
  field_simp
  ring

private noncomputable def rationalDeriv (t b u : ℝ) : ℝ :=
  (-3 * (1 + u) * t + (2 * u - 2 * u ^ 2) * b) / (1 + u) ^ 5

private noncomputable def D (χ y : ℝ) : ℝ :=
  rationalDeriv (T y) (B y) (U χ y) * ((3 / 2) * y)

private lemma rational_deriv (t b : ℝ) {u : ℝ} (hu : 0 ≤ u) :
    HasDerivAt
      (fun v : ℝ => t / (1 + v) ^ 3 + v ^ 2 * b / (1 + v) ^ 4)
      (rationalDeriv t b u) u := by
  have hd : 0 < 1 + u := by linarith
  have hi := hasDerivAt_id' u
  have hq := hi.const_add (1 : ℝ)
  have h₁ := (hasDerivAt_const u t).div (hq.pow 3)
    (show (1 + u) ^ 3 ≠ 0 by positivity)
  have h₂ := ((hi.pow 2).mul_const b).div (hq.pow 4)
    (show (1 + u) ^ 4 ≠ 0 by positivity)
  unfold rationalDeriv
  convert h₁.add h₂ using 1
  norm_num
  field_simp
  ring

private lemma rational_deriv_neg {t b u : ℝ}
    (hb : 0 < b) (hbt : b < t) (hu : 0 ≤ u) :
    rationalDeriv t b u < 0 := by
  unfold rationalDeriv
  apply div_neg_of_neg_of_pos _ (by positivity)
  have hd : 0 < t - b := sub_pos.mpr hbt
  rw [show -3 * (1 + u) * t + (2 * u - 2 * u ^ 2) * b =
    -((3 + u + 2 * u ^ 2) * b + 3 * (1 + u) * (t - b)) by ring]
  exact neg_neg_of_pos (by positivity)

private lemma rational_deriv_bound {t b u : ℝ}
    (hb : 0 < b) (hbt : b < t) (hu : 0 ≤ u) :
    u * (-rationalDeriv t b u) ≤ t := by
  have ht : 0 < t := lt_trans hb hbt
  have hd : 0 < t - b := sub_pos.mpr hbt
  unfold rationalDeriv
  rw [← neg_div, ← mul_div_assoc, div_le_iff₀ (by positivity)]
  apply sub_nonneg.mp
  rw [show t * (1 + u) ^ 5 -
      u * -(-3 * (1 + u) * t + (2 * u - 2 * u ^ 2) * b) =
      (1 + 2 * u + 7 * u ^ 2 + 8 * u ^ 3 + 5 * u ^ 4 + u ^ 5) * t +
        2 * u ^ 2 * b + 2 * u ^ 3 * (t - b) by ring]
  positivity

private lemma J_hasDerivAt {χ y : ℝ} (hχ : 0 ≤ χ) (hy : 0 < y) :
    HasDerivAt (fun x => J x y) (D χ y) χ := by
  have hu : HasDerivAt (fun x => U x y) ((3 / 2 : ℝ) * y) χ := by
    unfold U
    simpa using (((hasDerivAt_id' χ).const_mul (3 / 2 : ℝ)).mul_const y)
  exact (rational_deriv (T y) (B y) (U_nonneg hχ hy)).comp χ hu

private lemma D_neg {χ y : ℝ} (hχ : 0 ≤ χ) (hy : 0 < y) :
    D χ y < 0 := by
  unfold D
  exact mul_neg_of_neg_of_pos
    (rational_deriv_neg (B_pos hy) (B_lt_T hy) (U_nonneg hχ hy))
    (by positivity)

private lemma D_measurable (χ : ℝ) : Measurable (D χ) := by
  have ht := measurable_T
  have hb := measurable_B
  unfold D rationalDeriv U
  fun_prop

private lemma D_bound {χ x y : ℝ} (hχ : 0 < χ)
    (hx : χ / 2 < x) (hy : 0 < y) :
    ‖D x y‖ ≤ T y / (χ / 2) := by
  have hx' : 0 ≤ x := by linarith
  have hd := D_neg hx' hy
  rw [Real.norm_eq_abs, abs_of_neg hd, le_div_iff₀ (by positivity)]
  calc
    -D x y * (χ / 2) ≤ -D x y * x :=
      mul_le_mul_of_nonneg_left hx.le (neg_nonneg.mpr hd.le)
    _ = U x y * (-rationalDeriv (T y) (B y) (U x y)) := by
      unfold D U
      ring
    _ ≤ _ := rational_deriv_bound (B_pos hy) (B_lt_T hy) (U_nonneg hx' hy)

private lemma gaunt_deriv (χ : ℝ) (hχ : 0 < χ) :
    DifferentiableAt ℝ gaunt χ ∧ deriv gaunt χ < 0 := by
  have hs : Set.Ioi (χ / 2) ∈ 𝓝 χ :=
    Ioi_mem_nhds (by linarith)
  have hm : ∀ᶠ x in 𝓝 χ, AEStronglyMeasurable (J x) μ₊ := by
    filter_upwards [Ioi_mem_nhds hχ] with x hx
    exact (J_integrable (le_of_lt hx)).aestronglyMeasurable
  have hb : ∀ᵐ y ∂μ₊, ∀ x ∈ Set.Ioi (χ / 2),
      ‖D x y‖ ≤ T y / (χ / 2) := by
    filter_upwards [positive_ae] with y hy
    exact fun _ hx => D_bound hχ hx hy
  have hdiff : ∀ᵐ y ∂μ₊, ∀ x ∈ Set.Ioi (χ / 2),
      HasDerivAt (fun z => J z y) (D x y) x := by
    filter_upwards [positive_ae] with y hy
    intro x hx
    have hx' : χ / 2 < x := hx
    exact J_hasDerivAt (by linarith) hy
  have hdom : Integrable (fun y => T y / (χ / 2)) μ₊ :=
    T_integrable.div_const _
  obtain ⟨hi, hd⟩ :=
    hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := J) (F' := D) (bound := fun y => T y / (χ / 2))
      hs hm (J_integrable hχ.le) (D_measurable χ).aestronglyMeasurable
      hb hdom hdiff
  have hg : HasDerivAt gaunt (pref * ∫ y, D χ y ∂μ₊) χ := by
    apply (hd.const_mul pref).congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds hχ] with x hx
    exact gaunt_eq_J (le_of_lt hx)
  have hn : (∫ y, D χ y ∂μ₊) < 0 := by
    have hz : Integrable (fun _ : ℝ => (0 : ℝ)) μ₊ := integrable_zero _ _ _
    have hlt := integral_strict hi hz
      (positive_ae.mono fun _ hy => D_neg hχ.le hy)
    simpa using hlt
  exact ⟨hg.differentiableAt, hg.deriv ▸ mul_neg_of_pos_of_neg pref_pos hn⟩

private lemma J_strictAnti {y : ℝ} (hy : 0 < y) :
    StrictAntiOn (fun χ => J χ y) (Set.Ici (0 : ℝ)) := by
  apply strictAntiOn_of_deriv_neg (convex_Ici 0)
  · intro χ hχ
    exact (J_hasDerivAt hχ hy).continuousAt.continuousWithinAt
  · intro χ hχ
    have hx : χ ∈ Set.Ici (0 : ℝ) := interior_subset hχ
    rw [(J_hasDerivAt hx hy).deriv]
    exact D_neg hx hy

private lemma gaunt_strictAnti : StrictAntiOn gaunt (Set.Ici 0) := by
  intro a ha b hb hab
  rw [gaunt_eq_J hb, gaunt_eq_J ha]
  apply mul_lt_mul_of_pos_left _ pref_pos
  apply integral_strict (J_integrable hb) (J_integrable ha)
  filter_upwards [positive_ae] with y hy
  exact J_strictAnti hy ha hb hab

private noncomputable def betaWeight (a b t : ℝ) : ℝ :=
  t ^ (a - 1) / (2 + t) ^ b

private noncomputable def betaValue (a b : ℝ) : ℝ :=
  2 ^ (a - b) * (Real.Gamma a * Real.Gamma (b - a) / Real.Gamma b)

private noncomputable def gammaBound (ν : ℝ) : ℝ :=
  2 ^ (ν - 1) * Real.Gamma ν

private noncomputable def scaledK (ν x : ℝ) : ℝ :=
  x ^ ν * besselK ν x

private noncomputable def scaledIntegrand (χ t : ℝ) : ℝ :=
  2 * betaWeight (4 / 3) 2 t * scaledK (5 / 3) (t / (3 * χ)) +
    4 * betaWeight (10 / 3) 4 t * scaledK (2 / 3) (t / (3 * χ))

private noncomputable def limitIntegrand (t : ℝ) : ℝ :=
  2 * betaWeight (4 / 3) 2 t * gammaBound (5 / 3) +
    4 * betaWeight (10 / 3) 4 t * gammaBound (2 / 3)

private noncomputable def scaledPref : ℝ :=
  pref / (3 : ℝ) ^ ((4 : ℝ) / 3)

private lemma scaledPref_pos : 0 < scaledPref := by
  unfold scaledPref
  exact div_pos pref_pos (by positivity)

private lemma betaWeight_pos (a b : ℝ) {t : ℝ} (ht : 0 < t) :
    0 < betaWeight a b t := by
  unfold betaWeight
  positivity

private lemma betaWeight_integral {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    (∫ t, betaWeight a b t ∂μ₊) = betaValue a b :=
  beta_shifted_integral ha hab

private lemma betaWeight_integrable {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    Integrable (betaWeight a b) μ₊ := by
  have hb : 0 < b := lt_trans ha hab
  have hg₁ := Real.Gamma_pos_of_pos ha
  have hg₂ := Real.Gamma_pos_of_pos (sub_pos.mpr hab)
  have hg₃ := Real.Gamma_pos_of_pos hb
  have hp : 0 < betaValue a b := by
    unfold betaValue
    positivity
  by_contra h
  have he := betaWeight_integral ha hab
  rw [integral_undef h] at he
  exact hp.ne he

private lemma betaWeight_one_integrable :
    Integrable (betaWeight (4 / 3) 2) μ₊ :=
  betaWeight_integrable (by norm_num) (by norm_num)

private lemma betaWeight_two_integrable :
    Integrable (betaWeight (10 / 3) 4) μ₊ :=
  betaWeight_integrable (by norm_num) (by norm_num)

private lemma limitIntegrand_integrable : Integrable limitIntegrand μ₊ := by
  exact ((betaWeight_one_integrable.const_mul 2).mul_const (gammaBound (5 / 3))).add
    ((betaWeight_two_integrable.const_mul 4).mul_const (gammaBound (2 / 3)))

private lemma scaledK_pos (ν : ℝ) {x : ℝ} (hx : 0 < x) :
    0 < scaledK ν x :=
  mul_pos (Real.rpow_pos_of_pos hx _) (besselK_pos _ hx)

private lemma scaledK_measurable (ν : ℝ) : Measurable (scaledK ν) := by
  have hk := measurable_K ν
  unfold scaledK
  fun_prop

private lemma scaledIntegrand_measurable (χ : ℝ) :
    Measurable (scaledIntegrand χ) := by
  have h₁ := scaledK_measurable (5 / 3)
  have h₂ := scaledK_measurable (2 / 3)
  unfold scaledIntegrand betaWeight
  fun_prop

private lemma scaledIntegrand_bound {χ t : ℝ} (hχ : 0 < χ) (ht : 0 < t) :
    ‖scaledIntegrand χ t‖ ≤ limitIntegrand t := by
  have hx : 0 < t / (3 * χ) := by positivity
  have hw₁ := betaWeight_pos (4 / 3) 2 ht
  have hw₂ := betaWeight_pos (10 / 3) 4 ht
  have hk₁ := scaledK_pos (5 / 3) hx
  have hk₂ := scaledK_pos (2 / 3) hx
  have h₁ : scaledK (5 / 3) (t / (3 * χ)) ≤ gammaBound (5 / 3) :=
    (besselK_mul_rpow_lt_gamma (by norm_num) hx).le
  have h₂ : scaledK (2 / 3) (t / (3 * χ)) ≤ gammaBound (2 / 3) :=
    (besselK_mul_rpow_lt_gamma (by norm_num) hx).le
  unfold scaledIntegrand limitIntegrand
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  exact add_le_add
    (mul_le_mul_of_nonneg_left h₁ (by positivity))
    (mul_le_mul_of_nonneg_left h₂ (by positivity))

private lemma scaledIntegrand_integrable {χ : ℝ} (hχ : 0 < χ) :
    Integrable (scaledIntegrand χ) μ₊ := by
  refine limitIntegrand_integrable.mono'
    (scaledIntegrand_measurable χ).aestronglyMeasurable ?_
  filter_upwards [positive_ae] with t ht
  exact scaledIntegrand_bound hχ ht

private lemma rpow_two_real (x : ℝ) : x ^ (2 : ℝ) = x ^ 2 := by
  simpa only [Nat.cast_ofNat] using Real.rpow_natCast x 2

private lemma rpow_four_real (x : ℝ) : x ^ (4 : ℝ) = x ^ 4 := by
  simpa only [Nat.cast_ofNat] using Real.rpow_natCast x 4

private lemma scale_power_one {k y : ℝ} (hk : 0 < k) (hy : 0 < y) :
    (k * y) ^ ((4 : ℝ) / 3 - 1) * y ^ ((5 : ℝ) / 3) =
      k ^ ((1 : ℝ) / 3) * y ^ 2 := by
  rw [show (4 : ℝ) / 3 - 1 = 1 / 3 by norm_num,
    Real.mul_rpow hk.le hy.le, mul_assoc,
    ← Real.rpow_add hy, show (1 : ℝ) / 3 + 5 / 3 = 2 by norm_num,
    rpow_two_real]

private lemma scale_power_two {k y : ℝ} (hk : 0 < k) (hy : 0 < y) :
    (k * y) ^ ((10 : ℝ) / 3 - 1) * y ^ ((2 : ℝ) / 3) =
      k ^ ((1 : ℝ) / 3) * y * (k * y) ^ 2 := by
  have hky := mul_pos hk hy
  rw [show (10 : ℝ) / 3 - 1 = 1 / 3 + 2 by norm_num,
    Real.rpow_add hky, rpow_two_real, Real.mul_rpow hk.le hy.le]
  have he : y ^ ((1 : ℝ) / 3) * y ^ ((2 : ℝ) / 3) = y := by
    rw [← Real.rpow_add hy, show (1 : ℝ) / 3 + 2 / 3 = 1 by norm_num,
      Real.rpow_one]
  calc
    _ = k ^ ((1 : ℝ) / 3) *
        (y ^ ((1 : ℝ) / 3) * y ^ ((2 : ℝ) / 3)) * (k * y) ^ 2 := by ring
    _ = _ := by rw [he]

private lemma scaledIntegrand_change {χ y : ℝ} (hχ : 0 < χ) (hy : 0 < y) :
    scaledIntegrand χ (3 * χ * y) =
      (3 * χ) ^ ((1 : ℝ) / 3) * original χ y := by
  have hk : 0 < 3 * χ := by positivity
  have h₁ := scale_power_one hk hy
  have h₂ := scale_power_two hk hy
  unfold scaledIntegrand betaWeight scaledK original
  rw [mul_div_cancel_left₀ y hk.ne', rpow_two_real, rpow_four_real]
  calc
    _ = 2 * ((3 * χ * y) ^ ((4 : ℝ) / 3 - 1) * y ^ ((5 : ℝ) / 3)) *
          besselK (5 / 3) y / (2 + 3 * χ * y) ^ 2 +
        4 * ((3 * χ * y) ^ ((10 : ℝ) / 3 - 1) * y ^ ((2 : ℝ) / 3)) *
          besselK (2 / 3) y / (2 + 3 * χ * y) ^ 4 := by ring
    _ = _ := by
      rw [h₁, h₂]
      ring

private lemma scaled_integral_change {χ : ℝ} (hχ : 0 < χ) :
    (∫ t, scaledIntegrand χ t ∂μ₊) =
      (3 * χ) ^ ((4 : ℝ) / 3) * ∫ y, original χ y ∂μ₊ := by
  have hk : 0 < 3 * χ := by positivity
  have hs : (∫ y in Set.Ioi (0 : ℝ), scaledIntegrand χ (3 * χ * y)) =
      (3 * χ)⁻¹ * ∫ t, scaledIntegrand χ t ∂μ₊ := by
    rw [integral_comp_mul_left_Ioi]
    · simp [smul_eq_mul]
    · exact hk
  have he : (∫ y, scaledIntegrand χ (3 * χ * y) ∂μ₊) =
      (3 * χ) ^ ((1 : ℝ) / 3) * ∫ y, original χ y ∂μ₊ := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [positive_ae] with y hy
    exact scaledIntegrand_change hχ hy
  rw [hs] at he
  calc
    _ = (3 * χ) * ((3 * χ)⁻¹ * ∫ t, scaledIntegrand χ t ∂μ₊) := by
      rw [mul_inv_cancel_left₀ hk.ne']
    _ = _ := by
      rw [he, show (4 : ℝ) / 3 = 1 + 1 / 3 by norm_num,
        Real.rpow_add hk, Real.rpow_one]
      ring

private lemma gauntPsi_rep {χ : ℝ} (hχ : 0 < χ) :
    gauntPsi χ = scaledPref * ∫ t, scaledIntegrand χ t ∂μ₊ := by
  rw [scaled_integral_change hχ]
  change χ ^ ((4 : ℝ) / 3) * (pref * ∫ y, original χ y ∂μ₊) = _
  unfold scaledPref
  rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 3) hχ.le]
  have hn : (3 : ℝ) ^ ((4 : ℝ) / 3) ≠ 0 := by positivity
  field_simp

private lemma scaledIntegrand_strict {a b t : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hab : a < b) (ht : 0 < t) :
    scaledIntegrand a t < scaledIntegrand b t := by
  have hxa : 0 < t / (3 * a) := by positivity
  have hxb : 0 < t / (3 * b) := by positivity
  have hlt : t / (3 * b) < t / (3 * a) :=
    div_lt_div_of_pos_left ht (by positivity) (by linarith)
  have hk₁ : scaledK (5 / 3) (t / (3 * a)) < scaledK (5 / 3) (t / (3 * b)) :=
    besselK_mul_rpow_strictAnti (5 / 3) hxb hxa hlt
  have hk₂ : scaledK (2 / 3) (t / (3 * a)) < scaledK (2 / 3) (t / (3 * b)) :=
    besselK_mul_rpow_strictAnti (2 / 3) hxb hxa hlt
  have hw₁ := betaWeight_pos (4 / 3) 2 ht
  have hw₂ := betaWeight_pos (10 / 3) 4 ht
  exact add_lt_add
    (mul_lt_mul_of_pos_left hk₁ (by positivity))
    (mul_lt_mul_of_pos_left hk₂ (by positivity))

private lemma gauntPsi_strictMono : StrictMonoOn gauntPsi (Set.Ioi 0) := by
  intro a ha b hb hab
  rw [gauntPsi_rep ha, gauntPsi_rep hb]
  apply mul_lt_mul_of_pos_left _ scaledPref_pos
  apply integral_strict (scaledIntegrand_integrable ha) (scaledIntegrand_integrable hb)
  filter_upwards [positive_ae] with t ht
  exact scaledIntegrand_strict ha hb hab ht

private lemma scaled_argument_tendsto {t : ℝ} (ht : 0 < t) :
    Tendsto (fun χ : ℝ => t / (3 * χ)) atTop (𝓝[>] 0) := by
  have hk : Tendsto (fun χ : ℝ => 3 * χ) atTop atTop := by
    refine tendsto_atTop.2 ?_
    intro b
    filter_upwards [eventually_ge_atTop (b / 3)] with χ hχ
    linarith
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · exact tendsto_const_nhds.div_atTop hk
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with χ hχ
    show 0 < t / (3 * χ)
    positivity

private lemma scaledK_tendsto {ν t : ℝ} (hν : 0 < ν) (ht : 0 < t) :
    Tendsto (fun χ : ℝ => scaledK ν (t / (3 * χ))) atTop (𝓝 (gammaBound ν)) :=
  (besselK_mul_rpow_tendsto_zero hν).comp (scaled_argument_tendsto ht)

private lemma scaledIntegrand_tendsto {t : ℝ} (ht : 0 < t) :
    Tendsto (fun χ : ℝ => scaledIntegrand χ t) atTop (𝓝 (limitIntegrand t)) := by
  have h₁ := scaledK_tendsto (ν := 5 / 3) (by norm_num) ht
  have h₂ := scaledK_tendsto (ν := 2 / 3) (by norm_num) ht
  exact (h₁.const_mul (2 * betaWeight (4 / 3) 2 t)).add
    (h₂.const_mul (4 * betaWeight (10 / 3) 4 t))

private lemma scaled_integral_tendsto :
    Tendsto (fun χ : ℝ => ∫ t, scaledIntegrand χ t ∂μ₊)
      atTop (𝓝 (∫ t, limitIntegrand t ∂μ₊)) := by
  refine tendsto_integral_filter_of_dominated_convergence
    (bound := limitIntegrand) ?_ ?_ limitIntegrand_integrable ?_
  · exact Eventually.of_forall fun χ =>
      (scaledIntegrand_measurable χ).aestronglyMeasurable
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with χ hχ
    filter_upwards [positive_ae] with t ht
    exact scaledIntegrand_bound hχ ht
  · filter_upwards [positive_ae] with t ht
    exact scaledIntegrand_tendsto ht

private lemma beta_gamma_product (n a b ν : ℝ) :
    n * betaValue a b * gammaBound ν =
      n * (2 : ℝ) ^ (a - b + (ν - 1)) *
        (Real.Gamma a * Real.Gamma (b - a) / Real.Gamma b) * Real.Gamma ν := by
  unfold betaValue gammaBound
  rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
  ring

private lemma gamma_two : Real.Gamma 2 = 1 := by
  have h := Real.Gamma_add_one (show (1 : ℝ) ≠ 0 by norm_num)
  rw [show (1 : ℝ) + 1 = 2 by norm_num, Real.Gamma_one, one_mul] at h
  exact h

private lemma gamma_four : Real.Gamma 4 = 6 := by
  have h₃ := Real.Gamma_add_one (show (2 : ℝ) ≠ 0 by norm_num)
  have h₄ := Real.Gamma_add_one (show (3 : ℝ) ≠ 0 by norm_num)
  rw [show (2 : ℝ) + 1 = 3 by norm_num, gamma_two, mul_one] at h₃
  rw [show (3 : ℝ) + 1 = 4 by norm_num, h₃] at h₄
  rw [h₄]
  norm_num

private lemma gamma_five_thirds :
    Real.Gamma (5 / 3) = (2 / 3 : ℝ) * Real.Gamma (2 / 3) := by
  have h := Real.Gamma_add_one (show (2 / 3 : ℝ) ≠ 0 by norm_num)
  rw [show (2 / 3 : ℝ) + 1 = 5 / 3 by norm_num] at h
  exact h

private lemma gamma_four_thirds :
    Real.Gamma (4 / 3) = (1 / 3 : ℝ) * Real.Gamma (1 / 3) := by
  have h := Real.Gamma_add_one (show (1 / 3 : ℝ) ≠ 0 by norm_num)
  rw [show (1 / 3 : ℝ) + 1 = 4 / 3 by norm_num] at h
  exact h

private lemma gamma_ten_thirds :
    Real.Gamma (10 / 3) =
      (7 / 3 : ℝ) * ((4 / 3 : ℝ) * ((1 / 3 : ℝ) * Real.Gamma (1 / 3))) := by
  have h₇ := Real.Gamma_add_one (show (4 / 3 : ℝ) ≠ 0 by norm_num)
  have h₁₀ := Real.Gamma_add_one (show (7 / 3 : ℝ) ≠ 0 by norm_num)
  rw [show (4 / 3 : ℝ) + 1 = 7 / 3 by norm_num, gamma_four_thirds] at h₇
  rw [show (7 / 3 : ℝ) + 1 = 10 / 3 by norm_num, h₇] at h₁₀
  exact h₁₀

private lemma gamma_thirds_reflection :
    Real.Gamma (1 / 3) * Real.Gamma (2 / 3) =
      2 * Real.pi / Real.sqrt 3 := by
  have h := Real.Gamma_mul_Gamma_one_sub (1 / 3 : ℝ)
  rw [show (1 : ℝ) - 1 / 3 = 2 / 3 by norm_num,
    show Real.pi * (1 / 3) = Real.pi / 3 by ring,
    Real.sin_pi_div_three] at h
  rw [h]
  ring

private lemma limit_integral_value :
    (∫ t, limitIntegrand t ∂μ₊) =
      (64 / 81 : ℝ) * (Real.Gamma (1 / 3) * Real.Gamma (2 / 3)) *
        Real.Gamma (2 / 3) := by
  have hi₁ :=
    (betaWeight_one_integrable.const_mul 2).mul_const (gammaBound (5 / 3))
  have hi₂ :=
    (betaWeight_two_integrable.const_mul 4).mul_const (gammaBound (2 / 3))
  unfold limitIntegrand
  rw [integral_add hi₁ hi₂, integral_mul_const, integral_mul_const,
    integral_const_mul, integral_const_mul,
    betaWeight_integral (a := 4 / 3) (b := 2) (by norm_num) (by norm_num),
    betaWeight_integral (a := 10 / 3) (b := 4) (by norm_num) (by norm_num),
    beta_gamma_product, beta_gamma_product]
  rw [show (4 / 3 : ℝ) - 2 + (5 / 3 - 1) = 0 by norm_num,
    show (10 / 3 : ℝ) - 4 + (2 / 3 - 1) = -1 by norm_num,
    show (2 : ℝ) - 4 / 3 = 2 / 3 by norm_num,
    show (4 : ℝ) - 10 / 3 = 2 / 3 by norm_num,
    Real.rpow_zero, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_one,
    gamma_two, gamma_four, gamma_five_thirds, gamma_four_thirds, gamma_ten_thirds]
  ring

private lemma scaled_limit_value :
    scaledPref * (∫ t, limitIntegrand t ∂μ₊) = c_Q := by
  rw [limit_integral_value, gamma_thirds_reflection]
  unfold scaledPref pref c_Q
  rw [show (4 : ℝ) / 3 = 1 + 1 / 3 by norm_num,
    Real.rpow_add (by norm_num : (0 : ℝ) < 3), Real.rpow_one]
  have hs : 0 < Real.sqrt 3 := by positivity
  have hp := Real.pi_pos
  have hq : 0 < (3 : ℝ) ^ ((1 : ℝ) / 3) := by positivity
  field_simp
  ring

private lemma gauntPsi_tendsto : Tendsto gauntPsi atTop (𝓝 c_Q) := by
  have h := scaled_integral_tendsto.const_mul scaledPref
  rw [scaled_limit_value] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with χ hχ
  exact (gauntPsi_rep hχ).symm

private lemma gauntPsi_lt (χ : ℝ) (hχ : 0 < χ) : gauntPsi χ < c_Q := by
  have hx : 0 < χ + 1 := by linarith
  have hlt : gauntPsi χ < gauntPsi (χ + 1) :=
    gauntPsi_strictMono hχ hx (by linarith)
  apply lt_of_lt_of_le hlt
  apply ge_of_tendsto gauntPsi_tendsto
  filter_upwards [eventually_gt_atTop (χ + 1)] with x hx'
  have hx₀ : 0 < x := lt_trans hx hx'
  exact (gauntPsi_strictMono hx hx₀ hx').le

theorem theorem_5a_gaunt_monotonicity_proof :
    (∀ χ : ℝ, 0 ≤ χ → gaunt χ = gauntAlt χ) ∧
    gaunt 0 = 1 ∧
    (∀ χ : ℝ, 0 < χ → DifferentiableAt ℝ gaunt χ ∧ deriv gaunt χ < 0) ∧
    StrictAntiOn gaunt (Set.Ici 0) ∧
    StrictMonoOn gauntPsi (Set.Ioi 0) ∧
    Tendsto gauntPsi atTop (𝓝 c_Q) ∧
    (∀ χ : ℝ, 0 < χ → gauntPsi χ < c_Q) := by
  exact ⟨gaunt_eq_alt, gaunt_zero, gaunt_deriv, gaunt_strictAnti,
    gauntPsi_strictMono, gauntPsi_tendsto, gauntPsi_lt⟩

end RadiationReaction
