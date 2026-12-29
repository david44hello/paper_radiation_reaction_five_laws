-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import RadiationReaction.Defs
public import RadiationReaction.Witnesses
public import RadiationReaction.Proofs.LemmaBallCurv
public import RadiationReaction.Proofs.Kinematics
public import RadiationReaction.Proofs.Theorem5a

open scoped ContDiff RealInnerProductSpace
open Filter Topology MeasureTheory

@[expose] public section

namespace RadiationReaction

/-!
# Proofs of Theorem 5(b)(i--iv): QED Circular Scaling, Sharp-Corner Suppression,
Bounded-$|\mathbf{B}|$ and Bounded-Curvature 3D QED Ceilings
-/

set_option maxHeartbeats 1200000
set_option maxRecDepth 4000

private lemma g_zero : gaunt 0 = 1 :=
  theorem_5a_gaunt_monotonicity_proof.2.1

private lemma g_anti : StrictAntiOn gaunt (Set.Ici 0) :=
  theorem_5a_gaunt_monotonicity_proof.2.2.2.1

private lemma psi_mono : StrictMonoOn gauntPsi (Set.Ioi 0) :=
  theorem_5a_gaunt_monotonicity_proof.2.2.2.2.1

private lemma psi_top : Tendsto gauntPsi atTop (𝓝 c_Q) :=
  theorem_5a_gaunt_monotonicity_proof.2.2.2.2.2.1

private lemma psi_lt {x : ℝ} (hx : 0 < x) : gauntPsi x < c_Q :=
  theorem_5a_gaunt_monotonicity_proof.2.2.2.2.2.2 x hx

private noncomputable def gKernel (a y : ℝ) : ℝ :=
  2 * y ^ 2 * besselK (5 / 3) y / (2 + 3 * a * y) ^ 2 +
    4 * y * (3 * a * y) ^ 2 * besselK (2 / 3) y / (2 + 3 * a * y) ^ 4

private lemma gKernel_nonneg (a : ℝ) {y : ℝ} (hy : 0 < y) :
    0 ≤ gKernel a y := by
  have h₁ := besselK_pos (5 / 3) hy
  have h₂ := besselK_pos (2 / 3) hy
  unfold gKernel
  positivity

private lemma g_nonneg (a : ℝ) : 0 ≤ gaunt a := by
  unfold gaunt
  apply mul_nonneg (by positivity)
  apply integral_nonneg_of_ae
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with y hy
  exact gKernel_nonneg a hy

private lemma psi_pos {x : ℝ} (hx : 0 < x) : 0 < gauntPsi x := by
  have hh : 0 < x / 2 := by positivity
  have hle : 0 ≤ gauntPsi (x / 2) :=
    mul_nonneg (Real.rpow_nonneg hh.le _) (g_nonneg _)
  exact hle.trans_lt (psi_mono hh hx (by linarith))

private lemma g_pos {x : ℝ} (hx : 0 < x) : 0 < gaunt x := by
  have h := psi_pos hx
  unfold gauntPsi at h
  exact pos_of_mul_pos_right h (Real.rpow_nonneg hx.le _)

private lemma g_pos₀ {x : ℝ} (hx : 0 ≤ x) : 0 < gaunt x := by
  rcases hx.eq_or_lt with h | h
  · subst x
    rw [g_zero]
    norm_num
  · exact g_pos h

private lemma cq_pos : 0 < c_Q :=
  (psi_pos (show (0 : ℝ) < 1 by norm_num)).trans (psi_lt (by norm_num))

private lemma gKernel_integrable {a : ℝ} (ha : 0 ≤ a) :
    Integrable (gKernel a) (volume.restrict (Set.Ioi 0)) := by
  by_contra h
  have hg := g_pos₀ ha
  change 0 < (9 * Real.sqrt 3 / (8 * Real.pi)) *
    ∫ y in Set.Ioi (0 : ℝ), gKernel a y at hg
  rw [integral_undef h, mul_zero] at hg
  exact lt_irrefl _ hg

private lemma g_limit_zero :
    Tendsto gaunt (𝓝[≥] (0 : ℝ)) (𝓝 1) := by
  let μ := volume.restrict (Set.Ioi (0 : ℝ))
  let F : ℝ → ℝ → ℝ :=
    fun a y => gKernel 0 y * (4 / (2 + 3 * a * y) ^ 2)
  let C : ℝ := 9 * Real.sqrt 3 / (8 * Real.pi)
  have hC : 0 < C := by unfold C; positivity
  have hbase : Integrable (gKernel 0) μ :=
    gKernel_integrable le_rfl
  have hmeas : ∀ a : ℝ, AEStronglyMeasurable (F a) μ := by
    intro a
    have hm : Measurable (fun y : ℝ => 4 / (2 + 3 * a * y) ^ 2) := by
      fun_prop
    exact hbase.aestronglyMeasurable.mul hm.aestronglyMeasurable
  have hbound : ∀ a : ℝ, 0 ≤ a → ∀ᵐ y ∂μ, ‖F a y‖ ≤ gKernel 0 y := by
    intro a ha
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with y hy
    have hy' : 0 < y := hy
    have hk := gKernel_nonneg 0 hy'
    have hd : 4 ≤ (2 + 3 * a * y) ^ 2 := by
      nlinarith [show 0 ≤ 3 * a * y by positivity,
        sq_nonneg (3 * a * y)]
    have hr : 4 / (2 + 3 * a * y) ^ 2 ≤ 1 :=
      (div_le_one (by positivity : 0 < (2 + 3 * a * y) ^ 2)).2 hd
    have hf : 0 ≤ F a y := by unfold F; positivity
    rw [Real.norm_eq_abs, abs_of_nonneg hf]
    exact mul_le_of_le_one_right hk hr
  have hlim : Tendsto (fun a => ∫ y, F a y ∂μ)
      (𝓝[≥] (0 : ℝ)) (𝓝 (∫ y, gKernel 0 y ∂μ)) := by
    apply tendsto_integral_filter_of_dominated_convergence (gKernel 0)
    · exact Eventually.of_forall hmeas
    · filter_upwards [self_mem_nhdsWithin] with a ha
      exact hbound a ha
    · exact hbase
    · apply Eventually.of_forall
      intro y
      have hc : ContinuousAt (fun a : ℝ => F a y) 0 := by
        unfold F
        fun_prop (disch := norm_num)
      have he : F 0 y = gKernel 0 y := by
        unfold F
        norm_num
      rw [← he]
      exact hc.continuousWithinAt
  have hlow : Tendsto (fun a => C * ∫ y, F a y ∂μ)
      (𝓝[≥] (0 : ℝ)) (𝓝 1) := by
    have h := hlim.const_mul C
    have he : C * (∫ y, gKernel 0 y ∂μ) = 1 := g_zero
    rw [he] at h
    exact h
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
    hlow (tendsto_const_nhds (x := (1 : ℝ)))
  · filter_upwards [self_mem_nhdsWithin] with a ha
    have ha' : 0 ≤ a := ha
    change C * (∫ y, F a y ∂μ) ≤ C * (∫ y, gKernel a y ∂μ)
    apply mul_le_mul_of_nonneg_left _ hC.le
    have hi : Integrable (F a) μ :=
      hbase.mono' (hmeas a) (hbound a ha')
    apply integral_mono_ae hi (gKernel_integrable ha')
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with y hy
    have hy' : 0 < y := hy
    have hk := besselK_pos (2 / 3) hy'
    have hn : 0 ≤
        4 * y * (3 * a * y) ^ 2 * besselK (2 / 3) y /
          (2 + 3 * a * y) ^ 4 := by positivity
    have he : F a y =
        2 * y ^ 2 * besselK (5 / 3) y / (2 + 3 * a * y) ^ 2 := by
      unfold F gKernel
      ring
    rw [he]
    exact le_add_of_nonneg_right hn
  · filter_upwards [self_mem_nhdsWithin] with a ha
    rw [← g_zero]
    exact g_anti.antitoneOn (show (0 : ℝ) ∈ Set.Ici 0 from le_rfl) ha ha

private lemma g_cont : ContinuousOn gaunt (Set.Ici 0) := by
  intro x hx
  rcases (show 0 ≤ x from hx).eq_or_lt with h | h
  · subst x
    change Tendsto gaunt (𝓝[≥] (0 : ℝ)) (𝓝 (gaunt 0))
    rw [g_zero]
    exact g_limit_zero
  · exact (theorem_5a_gaunt_monotonicity_proof.2.2.1 x h).1.continuousAt.continuousWithinAt

private lemma g_tendsto_zero {ι : Type*} {l : Filter ι} {f : ι → ℝ}
    (hf : Tendsto f l (𝓝 0)) (hn : ∀ᶠ i in l, 0 ≤ f i) :
    Tendsto (fun i => gaunt (f i)) l (𝓝 1) := by
  exact g_limit_zero.comp (tendsto_nhdsWithin_iff.mpr ⟨hf, hn⟩)

private noncomputable def qPower (x : ℝ) : ℝ := x ^ 2 * gaunt x

private lemma qPower_eq {x : ℝ} (hx : 0 < x) :
    qPower x = x ^ ((2 : ℝ) / 3) * gauntPsi x := by
  unfold qPower gauntPsi
  rw [← mul_assoc, ← Real.rpow_add hx]
  norm_num

private lemma qPower_pos {x : ℝ} (hx : 0 < x) : 0 < qPower x :=
  mul_pos (sq_pos_of_pos hx) (g_pos hx)

private lemma qPower_strictMono : StrictMonoOn qPower (Set.Ici 0) := by
  intro x hx y hy hxy
  have hx' : 0 ≤ x := hx
  have hy' : 0 < y := hx'.trans_lt hxy
  rcases hx'.eq_or_lt with h | h
  · subst x
    simpa [qPower] using qPower_pos hy'
  rw [qPower_eq h, qPower_eq hy']
  exact mul_lt_mul_of_pos_of_nonneg'
    (Real.rpow_lt_rpow h.le hxy (by norm_num : (0 : ℝ) < 2 / 3))
    (psi_mono h hy' hxy).le (psi_pos h)
    (Real.rpow_nonneg hy'.le _)

private lemma top_mul_lower {ι : Type*} {l : Filter ι} {f g : ι → ℝ}
    {c : ℝ} (hf : Tendsto f l atTop) (hc : 0 < c)
    (hg : ∀ᶠ i in l, c ≤ g i) :
    Tendsto (fun i => f i * g i) l atTop := by
  apply tendsto_atTop.2
  intro b
  filter_upwards [hf.eventually (eventually_ge_atTop (b / c)),
    hf.eventually (eventually_ge_atTop 0), hg] with i hi hi₀ hgi
  exact ((div_le_iff₀ hc).mp hi).trans (mul_le_mul_of_nonneg_left hgi hi₀)

private lemma top_const_mul {ι : Type*} {l : Filter ι} {f : ι → ℝ}
    {c : ℝ} (hc : 0 < c) (hf : Tendsto f l atTop) :
    Tendsto (fun i => c * f i) l atTop := by
  simpa only [mul_comm] using
    (top_mul_lower (g := fun _ => c) hf hc (Eventually.of_forall fun _ => le_rfl))

private lemma top_square {ι : Type*} {l : Filter ι} {f : ι → ℝ}
    (hf : Tendsto f l atTop) : Tendsto (fun i => f i ^ 2) l atTop := by
  simpa only [sq] using
    (top_mul_lower hf zero_lt_one (hf.eventually (eventually_ge_atTop 1)))

private lemma qPower_top : Tendsto qPower atTop atTop := by
  have hp : Tendsto (fun x : ℝ => x ^ ((2 : ℝ) / 3)) atTop atTop :=
    tendsto_rpow_atTop (by norm_num)
  have hg : ∀ᶠ x : ℝ in atTop, gauntPsi 1 ≤ gauntPsi x := by
    filter_upwards [eventually_ge_atTop 1] with x hx
    exact psi_mono.monotoneOn zero_lt_one (zero_lt_one.trans_le hx) hx
  apply (top_mul_lower hp (psi_pos zero_lt_one) hg).congr'
  filter_upwards [eventually_gt_atTop 0] with x hx
  exact (qPower_eq hx).symm

private def ScalingGood (f : ℝ → ℝ) : Prop :=
  ContinuousOn f (Set.Ici 1) ∧ StrictMonoOn f (Set.Ici 1) ∧
    f 1 = 0 ∧ Tendsto f atTop atTop

private lemma scaling_inv {f : ℝ → ℝ} (hf : ScalingGood f) {y : ℝ} (hy : 0 ≤ y) :
    f (invOnIci f y) = y ∧ 1 ≤ invOnIci f y :=
  (invOnIci_spec hf.1 hf.2.1 hf.2.2.1 hf.2.2.2).2.1 y hy

private lemma scaling_bij {f : ℝ → ℝ} (hf : ScalingGood f) :
    StrictMonoOn f (Set.Ici 1) ∧ Set.BijOn f (Set.Ici 1) (Set.Ici 0) :=
  ⟨hf.2.1, (invOnIci_spec hf.1 hf.2.1 hf.2.2.1 hf.2.2.2).1⟩

private lemma scaling_inv_gt {f : ℝ → ℝ} (hf : ScalingGood f) {y : ℝ} (hy : 0 < y) :
    1 < invOnIci f y := by
  obtain ⟨he, hl⟩ := scaling_inv hf hy.le
  refine hl.lt_of_ne ?_
  intro h
  rw [← h, hf.2.2.1] at he
  exact hy.ne he

private noncomputable def speedSq (x : ℝ) : ℝ := 1 - x⁻¹ ^ 2

private lemma speedSq_one : speedSq 1 = 0 := by simp [speedSq]

private lemma speedSq_mono : StrictMonoOn speedSq (Set.Ici 1) := by
  intro x hx y hy hxy
  have hx' : 0 < x := zero_lt_one.trans_le hx
  have hy' : 0 < y := hx'.trans hxy
  have hi : y⁻¹ < x⁻¹ := (inv_lt_inv₀ hy' hx').2 hxy
  unfold speedSq
  exact sub_lt_sub_left (by nlinarith [inv_pos.mpr hy', inv_pos.mpr hx']) 1

private lemma speedSq_nonneg {x : ℝ} (hx : 1 ≤ x) : 0 ≤ speedSq x := by
  rw [← speedSq_one]
  exact speedSq_mono.monotoneOn le_rfl hx hx

private lemma speedSq_pos {x : ℝ} (hx : 1 < x) : 0 < speedSq x := by
  rw [← speedSq_one]
  exact speedSq_mono le_rfl hx.le hx

private lemma speedSq_mul {x : ℝ} (hx : 0 < x) :
    x ^ 2 * speedSq x = x ^ 2 - 1 := by
  unfold speedSq
  field_simp

private lemma speedSq_limit {ι : Type*} {l : Filter ι} {f : ι → ℝ}
    (hf : Tendsto f l atTop) :
    Tendsto (fun i => speedSq (f i)) l (𝓝 1) := by
  have hi := tendsto_inv_atTop_zero.comp hf
  simpa [speedSq, Function.comp_def] using
    (tendsto_const_nhds (x := (1 : ℝ))).sub (hi.pow 2)

private lemma rp_sq {x : ℝ} (hx : 0 ≤ x) (p : ℝ) :
    (x ^ 2) ^ p = x ^ (2 * p) := by
  rw [Real.rpow_mul hx]
  norm_num

private lemma phi_speed {x : ℝ} (hx : 1 ≤ x) :
    PhiHat x = x ^ 4 * speedSq x ^ ((5 : ℝ) / 2) := by
  have hp : 0 < x := zero_lt_one.trans_le hx
  unfold PhiHat
  rw [← speedSq_mul hp, Real.mul_rpow (sq_nonneg x) (speedSq_nonneg hx),
    rp_sq hp.le]
  norm_num
  field_simp

private lemma product_good {f u v : ℝ → ℝ}
    (hc : ContinuousOn f (Set.Ici 1))
    (h1 : f 1 = 0)
    (he : ∀ x : ℝ, 1 < x → f x = u x * v x)
    (hu : StrictMonoOn u (Set.Ici 1))
    (hu1 : u 1 = 0)
    (hv : MonotoneOn v (Set.Ioi 1))
    (hp : ∀ x : ℝ, 1 < x → 0 < v x)
    (ht : Tendsto v atTop atTop) :
    ScalingGood f := by
  have hupos : ∀ x : ℝ, 1 < x → 0 < u x := by
    intro x hx
    rw [← hu1]
    exact hu le_rfl hx.le hx
  refine ⟨hc, ?_, h1, ?_⟩
  · intro x hx y hy hxy
    have hx' : 1 ≤ x := hx
    have hy' : 1 < y := hx'.trans_lt hxy
    rw [he y hy']
    rcases hx'.eq_or_lt with h | h
    · subst x
      rw [h1]
      exact mul_pos (hupos y hy') (hp y hy')
    rw [he x h]
    calc
      u x * v x < u y * v x := mul_lt_mul_of_pos_right (hu hx hy hxy) (hp x h)
      _ ≤ u y * v y := mul_le_mul_of_nonneg_left (hv h hy' hxy.le) (hupos y hy').le
  · have hu₂ := hupos 2 (by norm_num)
    have hb : ∀ᶠ x : ℝ in atTop, u 2 ≤ u x := by
      filter_upwards [eventually_ge_atTop 2] with x hx
      exact hu.monotoneOn (show (1 : ℝ) ≤ 2 by norm_num)
        (show 1 ≤ x by linarith) hx
    apply (top_mul_lower ht hu₂ hb).congr'
    filter_upwards [eventually_gt_atTop 1] with x hx
    rw [he x hx, mul_comm]

private lemma shape_good {f z : ℝ → ℝ} {p q d : ℝ}
    (hp : 0 < p) (hq : 0 < q) (hd : 0 < d)
    (hc : ContinuousOn f (Set.Ici 1)) (h1 : f 1 = 0)
    (hz : StrictMonoOn z (Set.Ioi 1))
    (hzp : ∀ x : ℝ, 1 < x → 0 < z x)
    (he : ∀ x : ℝ, 1 < x →
      f x = speedSq x ^ q * (x ^ p * gauntPsi (z x) / d)) :
    ScalingGood f := by
  have hu : StrictMonoOn (fun x : ℝ => speedSq x ^ q) (Set.Ici 1) := by
    intro x hx y hy hxy
    exact Real.rpow_lt_rpow (speedSq_nonneg hx) (speedSq_mono hx hy hxy) hq
  have hu1 : speedSq 1 ^ q = 0 := by
    rw [speedSq_one, Real.zero_rpow hq.ne']
  refine product_good hc h1 he hu hu1 ?_ ?_ ?_
  · intro x hx y hy hxy
    have hx' : 1 < x := hx
    have hy' : 1 < y := hy
    have hxp : 0 < x := zero_lt_one.trans hx'
    have hyp : 0 < y := zero_lt_one.trans hy'
    apply div_le_div_of_nonneg_right _ hd.le
    exact mul_le_mul (Real.rpow_le_rpow hxp.le hxy hp.le)
      (psi_mono.monotoneOn (hzp x hx') (hzp y hy') (hz.monotoneOn hx hy hxy))
      (psi_pos (hzp x hx')).le (Real.rpow_nonneg hyp.le _)
  · intro x hx
    exact div_pos (mul_pos (Real.rpow_pos_of_pos (zero_lt_one.trans hx) _)
      (psi_pos (hzp x hx))) hd
  · have hpw : Tendsto (fun x : ℝ => x ^ p) atTop atTop :=
      tendsto_rpow_atTop hp
    have h₂ : 1 < (2 : ℝ) := by norm_num
    have hlow : ∀ᶠ x : ℝ in atTop, gauntPsi (z 2) / d ≤ gauntPsi (z x) / d := by
      filter_upwards [eventually_ge_atTop 2] with x hx
      have hx' := h₂.trans_le hx
      exact div_le_div_of_nonneg_right
        (psi_mono.monotoneOn (hzp 2 h₂) (hzp x hx')
          (hz.monotoneOn h₂ hx' hx)) hd.le
    have ht := top_mul_lower hpw (div_pos (psi_pos (hzp 2 h₂)) hd) hlow
    simpa only [← mul_div_assoc] using ht

private lemma phi_gaunt_cont {z : ℝ → ℝ}
    (hz : ContinuousOn z (Set.Ici 1))
    (hn : ∀ x ∈ Set.Ici (1 : ℝ), 0 ≤ z x) :
    ContinuousOn (fun x => PhiHat x * gaunt (z x)) (Set.Ici 1) := by
  exact theorem_1_phiHat_bijection_proof.2.2.1.continuousOn.mul
    (g_cont.comp hz hn)

private lemma phiB_shape {a x : ℝ} (ha : 0 < a) (hx : 1 < x) :
    PhiHat_QED a x =
      speedSq x ^ ((5 : ℝ) / 2) *
        (x ^ ((8 : ℝ) / 3) * gauntPsi (a * x) / a ^ ((4 : ℝ) / 3)) := by
  have hp : 0 < x := zero_lt_one.trans hx
  have ha' : 0 < a ^ ((4 : ℝ) / 3) := by positivity
  have he : x ^ ((8 : ℝ) / 3) * x ^ ((4 : ℝ) / 3) = x ^ 4 := by
    rw [← Real.rpow_add hp]
    norm_num
  unfold PhiHat_QED gauntPsi
  rw [phi_speed hx.le, Real.mul_rpow ha.le hp.le]
  field_simp
  rw [← he]
  ring

private lemma phiB_good {a : ℝ} (ha : 0 < a) :
    ScalingGood (PhiHat_QED a) := by
  apply shape_good (z := fun x => a * x)
    (p := (8 : ℝ) / 3) (q := (5 : ℝ) / 2) (d := a ^ ((4 : ℝ) / 3))
    (by norm_num) (by norm_num) (by positivity)
  · apply phi_gaunt_cont (z := fun x => a * x) (by fun_prop)
    intro x hx
    exact mul_nonneg ha.le (zero_le_one.trans hx)
  · simp [PhiHat_QED, PhiHat_one]
  · intro x hx y hy hxy
    exact mul_lt_mul_of_pos_left hxy ha
  · intro x hx
    exact mul_pos ha (zero_lt_one.trans hx)
  · exact fun x hx => phiB_shape ha hx

private lemma phiK_zero (l x : ℝ) :
    PhiHat_kappa l 0 x = PhiHat x := by
  simp [PhiHat_kappa, g_zero]

private lemma phiK_shape {l k x : ℝ} (hl : 0 < l) (hk : 0 < k) (hx : 1 < x) :
    PhiHat_kappa l k x =
      speedSq x ^ ((7 : ℝ) / 6) *
        (x ^ ((4 : ℝ) / 3) * gauntPsi (l * (x ^ 2 - 1) * k) /
          (l * k) ^ ((4 : ℝ) / 3)) := by
  have hp : 0 < x := zero_lt_one.trans hx
  have hw := speedSq_pos hx
  have hd : 0 < (l * k) ^ ((4 : ℝ) / 3) := by positivity
  have he : l * (x ^ 2 - 1) * k = (l * k) * (x ^ 2 * speedSq x) := by
    rw [speedSq_mul hp]
    ring
  have hxpow : x ^ ((4 : ℝ) / 3) * x ^ (2 * ((4 : ℝ) / 3)) = x ^ 4 := by
    rw [← Real.rpow_add hp]
    norm_num
  have hwpow : speedSq x ^ ((7 : ℝ) / 6) * speedSq x ^ ((4 : ℝ) / 3) =
      speedSq x ^ ((5 : ℝ) / 2) := by
    rw [← Real.rpow_add hw]
    norm_num
  unfold PhiHat_kappa gauntPsi
  rw [phi_speed hx.le, he, Real.mul_rpow (mul_pos hl hk).le (by positivity),
    Real.mul_rpow (sq_nonneg x) hw.le, rp_sq hp.le]
  field_simp
  rw [← hxpow, ← hwpow]
  ring

private lemma phiK_good {l k : ℝ} (hl : 0 < l) (hk : 0 ≤ k) :
    ScalingGood (PhiHat_kappa l k) := by
  rcases hk.eq_or_lt with h | hk'
  · subst k
    have he : PhiHat_kappa l 0 = PhiHat := funext (phiK_zero l)
    rw [he]
    exact ⟨theorem_1_phiHat_bijection_proof.2.2.1.continuousOn,
      PhiHat_strictMonoOn, PhiHat_one, PhiHat_tendsto_atTop⟩
  apply shape_good (z := fun x => l * (x ^ 2 - 1) * k)
    (p := (4 : ℝ) / 3) (q := (7 : ℝ) / 6) (d := (l * k) ^ ((4 : ℝ) / 3))
    (by norm_num) (by norm_num) (by positivity)
  · apply phi_gaunt_cont (z := fun x => l * (x ^ 2 - 1) * k) (by fun_prop)
    intro x hx
    have hx' : 1 ≤ x := hx
    have hsq : 0 ≤ x ^ 2 - 1 := by nlinarith
    positivity
  · simp [PhiHat_kappa, PhiHat_one]
  · intro x hx y hy hxy
    have hx' : 1 < x := hx
    have hy' : 1 < y := hy
    exact mul_lt_mul_of_pos_right
      (mul_lt_mul_of_pos_left (by nlinarith : x ^ 2 - 1 < y ^ 2 - 1) hl) hk'
  · intro x hx
    have hsq : 0 < x ^ 2 - 1 := by nlinarith
    positivity
  · exact fun x hx => phiK_shape hl hk' hx

private lemma phiB_inverse_zero {y : ℝ} (hy : 0 ≤ y) :
    Tendsto (fun a : ℝ => invOnIci (PhiHat_QED a) y)
      (𝓝[>] 0) (𝓝 (invOnIci PhiHat y)) := by
  let x := invOnIci PhiHat y
  obtain ⟨he, hx⟩ :=
    theorem_1_phiHat_bijection_proof.2.2.2.2.2.1 y hy
  change PhiHat x = y at he
  change 1 ≤ x at hx
  have hlow : ∀ᶠ a : ℝ in 𝓝[>] 0, x ≤ invOnIci (PhiHat_QED a) y := by
    filter_upwards [self_mem_nhdsWithin] with a ha
    have ha' : 0 < a := ha
    obtain ⟨hae, hai⟩ := scaling_inv (phiB_good ha') hy
    have hax : 0 ≤ a * x := mul_nonneg ha'.le (zero_le_one.trans hx)
    have hg : gaunt (a * x) ≤ 1 := by
      rw [← g_zero]
      exact g_anti.antitoneOn le_rfl hax hax
    have hle : PhiHat_QED a x ≤ y := by
      unfold PhiHat_QED
      rw [he]
      exact mul_le_of_le_one_right hy hg
    by_contra! h
    have hlt := (phiB_good ha').2.1 hai hx h
    linarith
  apply tendsto_order.2
  constructor
  · intro b hb
    filter_upwards [hlow] with a ha
    exact lt_of_lt_of_le hb ha
  · intro b hb
    have hxb : x < b := hb
    have hb₁ := hx.trans hxb.le
    have hb₀ : 0 < b := zero_lt_one.trans_le hb₁
    have hgt : y < PhiHat b := by
      rw [← he]
      exact PhiHat_strictMonoOn hx hb₁ hxb
    have ht : Tendsto (fun a : ℝ => a * b) (𝓝[>] 0) (𝓝 0) := by
      have hi : Tendsto (fun a : ℝ => a) (𝓝[>] 0) (𝓝 0) :=
        tendsto_id.mono_left nhdsWithin_le_nhds
      simpa using hi.mul_const b
    have hg : Tendsto (fun a : ℝ => gaunt (a * b)) (𝓝[>] 0) (𝓝 1) := by
      apply g_tendsto_zero ht
      filter_upwards [self_mem_nhdsWithin] with a ha
      exact (mul_pos (show 0 < a from ha) hb₀).le
    have hf : Tendsto (fun a : ℝ => PhiHat_QED a b) (𝓝[>] 0) (𝓝 (PhiHat b)) := by
      simpa [PhiHat_QED] using hg.const_mul (PhiHat b)
    filter_upwards [self_mem_nhdsWithin, hf.eventually (lt_mem_nhds hgt)] with a ha hfa
    have ha' : 0 < a := ha
    obtain ⟨hae, hai⟩ := scaling_inv (phiB_good ha') hy
    by_contra! h
    have hle := (phiB_good ha').2.1.monotoneOn hb₁ hai h
    change y < PhiHat_QED a b at hfa
    linarith

private noncomputable def circChi (a r x : ℝ) : ℝ :=
  Real.sqrt (a ^ 2 + r ^ 2 * (x ^ 2 - 1) ^ 2)

private noncomputable def circRate (A a r x : ℝ) : ℝ :=
  A * Real.sqrt (speedSq x) * circChi a r x ^ 2 * gaunt (circChi a r x)

private lemma circChi_pos {a : ℝ} (ha : 0 < a) (r x : ℝ) :
    0 < circChi a r x := by
  unfold circChi
  positivity

private lemma circChi_mono {a r : ℝ} (hr : 0 < r) :
    StrictMonoOn (circChi a r) (Set.Ici 1) := by
  intro x hx y hy hxy
  have hx' : 1 ≤ x := hx
  have hy' : 1 ≤ y := hy
  have hx₀ : 0 ≤ x ^ 2 - 1 := by nlinarith
  have hy₀ : 0 ≤ y ^ 2 - 1 := by nlinarith
  have hsq : x ^ 2 - 1 < y ^ 2 - 1 := by nlinarith
  have hsq' : (x ^ 2 - 1) ^ 2 < (y ^ 2 - 1) ^ 2 := by nlinarith
  unfold circChi
  exact Real.sqrt_lt_sqrt (by positivity)
    (add_lt_add_right (mul_lt_mul_of_pos_left hsq' (sq_pos_of_pos hr)) _)

private lemma circChi_top {a r : ℝ} (hr : 0 < r) :
    Tendsto (circChi a r) atTop atTop := by
  have hx : Tendsto (fun x : ℝ => x ^ 2) atTop atTop := top_square tendsto_id
  have hs : Tendsto (fun x : ℝ => x ^ 2 - 1) atTop atTop := by
    apply tendsto_atTop.2
    intro b
    filter_upwards [hx.eventually (eventually_ge_atTop (b + 1))] with x hx'
    change b + 1 ≤ x ^ 2 at hx'
    linarith
  have ht : Tendsto (fun x : ℝ => r * (x ^ 2 - 1)) atTop atTop :=
    top_const_mul hr hs
  refine tendsto_atTop_mono' _ ?_ ht
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx'
  change r * (x ^ 2 - 1) ≤ circChi a r x
  unfold circChi
  have hn : 0 ≤ r * (x ^ 2 - 1) :=
    mul_nonneg hr.le (by nlinarith)
  rw [← Real.sqrt_sq hn]
  apply Real.sqrt_le_sqrt
  nlinarith [sq_nonneg a, mul_pow r (x ^ 2 - 1) 2]

private lemma circRate_good {A a r : ℝ} (hA : 0 < A) (ha : 0 < a) (hr : 0 < r) :
    ScalingGood (circRate A a r) := by
  have hχ : ContinuousOn (circChi a r) (Set.Ici 1) := by
    unfold circChi
    fun_prop
  have hg : ContinuousOn (fun x => gaunt (circChi a r x)) (Set.Ici 1) :=
    g_cont.comp hχ (fun x _ => (circChi_pos ha r x).le)
  have hw : ContinuousOn speedSq (Set.Ici 1) := by
    intro x hx
    have hxp : 0 < x := zero_lt_one.trans_le hx
    unfold speedSq
    fun_prop (disch := positivity)
  have hc : ContinuousOn (circRate A a r) (Set.Ici 1) := by
    exact ((continuousOn_const.mul hw.sqrt).mul (hχ.pow 2)).mul hg
  have he : ∀ x : ℝ, 1 < x →
      circRate A a r x = Real.sqrt (speedSq x) * (A * qPower (circChi a r x)) := by
    intro x _
    unfold circRate qPower
    ring
  refine product_good hc ?_ he ?_ ?_ ?_ ?_ ?_
  · simp [circRate, speedSq_one]
  · intro x hx y hy hxy
    exact Real.sqrt_lt_sqrt (speedSq_nonneg hx) (speedSq_mono hx hy hxy)
  · simp [speedSq_one]
  · intro x hx y hy hxy
    exact mul_le_mul_of_nonneg_left
      (qPower_strictMono.monotoneOn (circChi_pos ha r x).le (circChi_pos ha r y).le
        ((circChi_mono hr).monotoneOn (show 1 ≤ x from le_of_lt hx)
          (show 1 ≤ y from le_of_lt hy) hxy)) hA.le
  · intro x _
    exact mul_pos hA (qPower_pos (circChi_pos ha r x))
  · exact top_const_mul hA (qPower_top.comp (circChi_top hr))

private lemma circ_unique (P : PhysParams) {E₀ R : ℝ} (hE : 0 < E₀) (hR : 0 < R) :
    ∃! x : ℝ, 1 < x ∧
      circRate ((2 / 3 : ℝ) * P.α_q) (E₀ / P.E_S) (P.lambda_C / R) x = E₀ / P.E_S := by
  have hA : 0 < (2 / 3 : ℝ) * P.α_q := mul_pos (by norm_num) P.α_q_pos
  have ha := div_pos hE P.E_S_pos
  have hr := div_pos P.lambda_C_pos hR
  have hf := circRate_good hA ha hr
  let f := circRate ((2 / 3 : ℝ) * P.α_q) (E₀ / P.E_S) (P.lambda_C / R)
  have he := (scaling_inv hf ha.le).1
  have hx := scaling_inv_gt hf ha
  refine ⟨invOnIci f (E₀ / P.E_S), ⟨hx, he⟩, ?_⟩
  intro y hy
  exact hf.2.1.injOn hy.1.le hx.le (hy.2.trans he.symm)

private lemma schwinger_eq (P : PhysParams) :
    P.E_S = P.m * P.c ^ 2 / (|P.q| * P.lambda_C) := by
  have hm := P.hm
  have hc := P.hc
  have hq := P.q_abs_pos
  have hh := P.hℏ
  unfold PhysParams.E_S PhysParams.lambda_C
  field_simp

private lemma classical_scale_eq (P : PhysParams) {E R : ℝ}
    (hE : 0 < E) (hR : 0 < R) :
    E / P.E_S = (2 / 3 : ℝ) * P.α_q *
      ((P.lambda_C / R) * gamma_curv P E R ^ 2) ^ 2 := by
  have hm := P.hm
  have hc := P.hc
  have hq := P.q_abs_pos
  have hl := P.lambda_C_pos
  have hA := P.α_q_pos
  rw [mul_pow, ← pow_mul, show (2 : ℕ) * 2 = 4 by norm_num,
    P.γ_curv_pow_four_eq_calE hE.le hR.le, P.r_q_eq_alpha_mul_lambda_C,
    schwinger_eq]
  field_simp

private lemma strong_scale_eq (P : PhysParams) {E R : ℝ}
    (hE : 0 < E) (hR : 0 < R) :
    E / P.E_S = (2 / 3 : ℝ) * P.α_q * c_Q *
      ((P.lambda_C / R) * gamma_curv_QED_circ P E R ^ 2) ^ ((2 : ℝ) / 3) := by
  have hm := P.hm
  have hc := P.hc
  have hq := P.q_abs_pos
  have hl := P.lambda_C_pos
  have hA := P.α_q_pos
  have hQ := cq_pos
  let b := 3 * |P.q| * E * P.lambda_C ^ ((1 : ℝ) / 3) * R ^ ((2 : ℝ) / 3) /
    (2 * c_Q * P.α_q * P.m * P.c ^ 2)
  have hb : 0 < b := by unfold b; positivity
  have hpow : (gamma_curv_QED_circ P E R ^ 2) ^ ((2 : ℝ) / 3) = b := by
    change ((b ^ ((3 : ℝ) / 4)) ^ 2) ^ ((2 : ℝ) / 3) = b
    rw [rp_sq (Real.rpow_nonneg hb.le _), ← Real.rpow_mul hb.le]
    norm_num
  have hlpow : P.lambda_C ^ ((2 : ℝ) / 3) * P.lambda_C ^ ((1 : ℝ) / 3) =
      P.lambda_C := by
    rw [← Real.rpow_add hl]
    norm_num
  rw [Real.mul_rpow (div_pos hl hR).le (sq_nonneg _), hpow,
    Real.div_rpow hl.le hR.le, schwinger_eq]
  unfold b
  have hRpow : 0 < R ^ ((2 : ℝ) / 3) := by positivity
  conv_lhs => rw [← hlpow]
  field_simp

private lemma ratio_limit {ι : Type*} {l : Filter ι}
    {f : ι → ℝ → ℝ} {b s y a : ι → ℝ} {p : ℝ}
    (hp : 0 < p)
    (hdata : ∀ᶠ i in l, 0 < s i ∧ 0 < a i ∧ 1 ≤ y i ∧ b i ≤ y i ∧
      f i (y i) = a i ∧ StrictMonoOn (f i) (Set.Ici 1))
    (htest : ∀ k : ℝ, 0 < k →
      (∀ᶠ i in l, 1 ≤ b i + k * s i) ∧
      Tendsto (fun i => f i (b i + k * s i) / a i) l (𝓝 (k ^ p))) :
    Tendsto (fun i => (y i - b i) / s i) l (𝓝 1) := by
  apply tendsto_order.2
  constructor
  · intro c hc
    obtain ⟨k, hk₁, hk₂⟩ := exists_between (max_lt hc zero_lt_one)
    have hk : 0 < k := (le_max_right c 0).trans_lt hk₁
    have hck : c < k := (le_max_left c 0).trans_lt hk₁
    have hk' : k ^ p < 1 := by
      simpa using Real.rpow_lt_rpow hk.le hk₂ hp
    obtain ⟨hdom, ht⟩ := htest k hk
    filter_upwards [hdata, hdom, ht.eventually (gt_mem_nhds hk')] with i hi hd h
    obtain ⟨hs, ha, hy, _, he, hm⟩ := hi
    have h' : f i (b i + k * s i) < a i := (div_lt_one ha).mp h
    have hlt : b i + k * s i < y i := by
      by_contra! hn
      have hh := hm.monotoneOn hy hd hn
      linarith
    exact hck.trans ((lt_div_iff₀ hs).2 (by linarith))
  · intro c hc
    have hc₀ : 0 < c := zero_lt_one.trans hc
    have hc' : 1 < c ^ p := by
      simpa using Real.rpow_lt_rpow (show (0 : ℝ) ≤ 1 by norm_num) hc hp
    obtain ⟨hdom, ht⟩ := htest c hc₀
    filter_upwards [hdata, hdom, ht.eventually (lt_mem_nhds hc')] with i hi hd h
    obtain ⟨hs, ha, hy, _, he, hm⟩ := hi
    have h' : a i < f i (b i + c * s i) := (one_lt_div ha).mp h
    have hlt : y i < b i + c * s i := by
      by_contra! hn
      have hh := hm.monotoneOn hd hy hn
      linarith
    exact (div_lt_iff₀ hs).2 (by linarith)

private lemma large_limit {f : ℝ → ℝ} (hf : ∀ n, max 1 n ≤ f n) :
    Tendsto f atTop atTop := by
  apply tendsto_atTop.2
  intro b
  filter_upwards [eventually_ge_atTop b] with n hn
  exact (hn.trans (le_max_right 1 n)).trans (hf n)

private lemma small_limit {f : ℝ → ℝ} (hn : ∀ n, 0 ≤ f n)
    (hf : ∀ n, f n ≤ (max 1 n)⁻¹) :
    Tendsto f atTop (𝓝 0) := by
  have ht : Tendsto (fun n : ℝ => max 1 n) atTop atTop :=
    large_limit (fun _ => le_rfl)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (tendsto_const_nhds (x := (0 : ℝ))) (tendsto_inv_atTop_zero.comp ht)
    (Eventually.of_forall hn) (Eventually.of_forall hf)

private lemma circ_chi_ratio {a r S k : ℝ} (hr : 0 < r) (hS : 0 < S) :
    circChi a r (k * S) / (r * S ^ 2) =
      Real.sqrt ((a / (r * S ^ 2)) ^ 2 + (k ^ 2 - S⁻¹ ^ 2) ^ 2) := by
  calc
    _ = Real.sqrt ((a ^ 2 + r ^ 2 * ((k * S) ^ 2 - 1) ^ 2) /
        (r * S ^ 2) ^ 2) := by
      unfold circChi
      rw [Real.sqrt_div (by positivity), Real.sqrt_sq (by positivity)]
    _ = _ := by
      congr 1
      field_simp

private lemma circ_large_ratio {A a r S y : ℝ → ℝ} {p : ℝ} {H : ℝ → ℝ}
    (hp : 0 < p)
    (hA : ∀ n, 0 < A n) (ha : ∀ n, 0 < a n)
    (hr : ∀ n, 0 < r n) (hS : ∀ n, 0 < S n)
    (hy : ∀ n, 1 < y n)
    (he : ∀ n, circRate (A n) (a n) (r n) (y n) = a n)
    (ht : Tendsto S atTop atTop)
    (hsmall : Tendsto (fun n => a n / (r n * S n ^ 2)) atTop (𝓝 0))
    (hshape : ∀ n x, 0 < x →
      A n * qPower x / a n = (x / (r n * S n ^ 2)) ^ p * H x)
    (hH : ∀ X : ℝ → ℝ, ∀ b : ℝ, 0 < b → (∀ n, 0 < X n) →
      Tendsto (fun n => X n / (r n * S n ^ 2)) atTop (𝓝 b) →
      Tendsto (fun n => H (X n)) atTop (𝓝 1)) :
    Tendsto (fun n => y n / S n) atTop (𝓝 1) := by
  have hdata : ∀ᶠ n in atTop, 0 < S n ∧ 0 < a n ∧ 1 ≤ y n ∧ 0 ≤ y n ∧
      circRate (A n) (a n) (r n) (y n) = a n ∧
      StrictMonoOn (circRate (A n) (a n) (r n)) (Set.Ici 1) := by
    apply Eventually.of_forall
    intro n
    exact ⟨hS n, ha n, (hy n).le, (zero_lt_one.trans (hy n)).le,
      he n, (circRate_good (hA n) (ha n) (hr n)).2.1⟩
  have htest : ∀ k : ℝ, 0 < k →
      (∀ᶠ n in atTop, 1 ≤ (0 : ℝ) + k * S n) ∧
      Tendsto (fun n => circRate (A n) (a n) (r n) (0 + k * S n) / a n)
        atTop (𝓝 (k ^ (2 * p))) := by
    intro k hk
    simp only [zero_add]
    have hkt := top_const_mul hk ht
    refine ⟨hkt.eventually (eventually_ge_atTop 1), ?_⟩
    let X := fun n => circChi (a n) (r n) (k * S n)
    have hX : ∀ n, 0 < X n := fun n => circChi_pos (ha n) _ _
    have hi : Tendsto (fun n => (S n)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp ht
    have hD : Tendsto (fun n => X n / (r n * S n ^ 2))
        atTop (𝓝 (k ^ 2)) := by
      have hd := ((hsmall.pow 2).add
        (((tendsto_const_nhds (x := k ^ 2)).sub (hi.pow 2)).pow 2)).sqrt
      have hb : Real.sqrt ((0 : ℝ) ^ 2 + (k ^ 2 - (0 : ℝ) ^ 2) ^ 2) =
          k ^ 2 := by
        rw [zero_pow (by decide : 2 ≠ 0), zero_add, sub_zero,
          Real.sqrt_sq (sq_nonneg k)]
      rw [hb] at hd
      apply hd.congr'
      exact Eventually.of_forall fun n =>
        (circ_chi_ratio (a := a n) (k := k) (hr n) (hS n)).symm
    have hpow := hD.rpow_const (p := p) (Or.inr hp.le)
    rw [rp_sq hk.le] at hpow
    have hv : Tendsto (fun n => Real.sqrt (speedSq (k * S n)))
        atTop (𝓝 1) := by
      simpa using (speedSq_limit hkt).sqrt
    have hh := hv.mul (hpow.mul (hH X (k ^ 2) (sq_pos_of_pos hk) hX hD))
    simp only [one_mul, mul_one] at hh
    apply hh.congr'
    apply Eventually.of_forall
    intro n
    change Real.sqrt (speedSq (k * S n)) *
        ((X n / (r n * S n ^ 2)) ^ p * H (X n)) =
      circRate (A n) (a n) (r n) (k * S n) / a n
    rw [← hshape n (X n) (hX n)]
    unfold X circRate qPower
    ring
  have h := ratio_limit (f := fun n => circRate (A n) (a n) (r n))
    (b := fun _ => 0) (s := S) (y := y) (a := a)
    (p := 2 * p) (by positivity) hdata htest
  simpa only [sub_zero] using h

private lemma circ_classical_uniform (ε : ℝ) (hε : 0 < ε) :
    ∃ M δ : ℝ, 0 < M ∧ 0 < δ ∧
      ∀ (P : PhysParams) (E R y : ℝ), 0 < E → 0 < R → 1 < y →
        circRate ((2 / 3 : ℝ) * P.α_q) (E / P.E_S) (P.lambda_C / R) y = E / P.E_S →
        M < gamma_curv P E R →
        max 1 ((2 / 3 : ℝ) * P.α_q) * (P.lambda_C / R) * (gamma_curv P E R) ^ 2 < δ →
        |y / gamma_curv P E R - 1| ≤ ε := by
  by_contra! h
  have hm : ∀ n : ℝ, 0 < max 1 n :=
    fun n => zero_lt_one.trans_le (le_max_left _ _)
  have hex : ∀ n : ℝ, ∃ P : PhysParams, ∃ E R y : ℝ,
      0 < E ∧ 0 < R ∧ 1 < y ∧
      circRate ((2 / 3 : ℝ) * P.α_q) (E / P.E_S) (P.lambda_C / R) y = E / P.E_S ∧
      max 1 n < gamma_curv P E R ∧
      max 1 ((2 / 3 : ℝ) * P.α_q) * (P.lambda_C / R) * gamma_curv P E R ^ 2 <
        (max 1 n)⁻¹ ∧
      ε < |y / gamma_curv P E R - 1| := by
    intro n
    exact h (max 1 n) (max 1 n)⁻¹ (hm n) (inv_pos.mpr (hm n))
  choose P E R y H using hex
  let A := fun n => (2 / 3 : ℝ) * (P n).α_q
  let a := fun n => E n / (P n).E_S
  let r := fun n => (P n).lambda_C / R n
  let S := fun n => gamma_curv (P n) (E n) (R n)
  let z := fun n => r n * S n ^ 2
  have hA : ∀ n, 0 < A n :=
    fun n => mul_pos (by norm_num) (P n).α_q_pos
  have ha : ∀ n, 0 < a n :=
    fun n => div_pos (H n).1 (P n).E_S_pos
  have hr : ∀ n, 0 < r n :=
    fun n => div_pos (P n).lambda_C_pos (H n).2.1
  have hS : ∀ n, 0 < S n :=
    fun n => (P n).gamma_curv_pos (H n).1 (H n).2.1
  have hz : ∀ n, 0 < z n :=
    fun n => mul_pos (hr n) (sq_pos_of_pos (hS n))
  have hy : ∀ n, 1 < y n := fun n => (H n).2.2.1
  have he : ∀ n, circRate (A n) (a n) (r n) (y n) = a n :=
    fun n => (H n).2.2.2.1
  have hs : ∀ n, a n = A n * z n ^ 2 :=
    fun n => classical_scale_eq (P n) (H n).1 (H n).2.1
  have ht : Tendsto S atTop atTop :=
    large_limit fun n => (H n).2.2.2.2.1.le
  have hb : ∀ n, max 1 (A n) * z n ≤ (max 1 n)⁻¹ := by
    intro n
    unfold z
    rw [← mul_assoc]
    exact (H n).2.2.2.2.2.1.le
  have hzt : Tendsto z atTop (𝓝 0) := by
    apply small_limit (fun n => (hz n).le)
    intro n
    exact (le_mul_of_one_le_left (hz n).le (le_max_left _ _)).trans (hb n)
  have hat : Tendsto (fun n => a n / z n) atTop (𝓝 0) := by
    apply small_limit (fun n => (div_pos (ha n) (hz n)).le)
    intro n
    calc
      a n / z n = A n * z n := by
        rw [hs n]
        have hp := hz n
        field_simp
      _ ≤ max 1 (A n) * z n :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) (hz n).le
      _ ≤ _ := hb n
  have hlim : Tendsto (fun n => y n / S n) atTop (𝓝 1) := by
    refine circ_large_ratio (p := 2) (H := gaunt) (by norm_num)
      hA ha hr hS hy he ht hat ?_ ?_
    · intro n x hx
      change A n * qPower x / a n = (x / z n) ^ (2 : ℝ) * gaunt x
      rw [hs n]
      unfold qPower
      have hp := hz n
      have hp' := hA n
      norm_num
      field_simp
    · intro X b hb' hX hXt
      apply g_tendsto_zero _ (Eventually.of_forall fun n => (hX n).le)
      have hh := hXt.mul hzt
      rw [mul_zero] at hh
      apply hh.congr'
      exact Eventually.of_forall fun n => div_mul_cancel₀ (X n) (hz n).ne'
  obtain ⟨n, hn⟩ := (hlim.eventually (Metric.ball_mem_nhds _ hε)).exists
  rw [Real.dist_eq] at hn
  exact (H n).2.2.2.2.2.2.not_ge hn.le

private lemma circ_rest_identity {A a r u k : ℝ}
    (hA : 0 < A) (hr : 0 < r) (hu : 0 < u) (hk : 0 < k)
    (he : a = A * r ^ 2 * u ^ 5) :
    let x := 1 + k * ((1 / 2 : ℝ) * u ^ 2)
    let d := k + k ^ 2 / 4 * u ^ 2
    circRate A a r x / a =
      Real.sqrt d / x * ((A * r * u ^ 3) ^ 2 + d ^ 2) * gaunt (circChi a r x) := by
  intro x d
  have hx : 0 < x := by unfold x; positivity
  have hd : 0 < d := by unfold d; positivity
  have hxd : x ^ 2 - 1 = u ^ 2 * d := by
    unfold x d
    ring
  have hw : Real.sqrt (speedSq x) = u * Real.sqrt d / x := by
    have hw' : speedSq x = u ^ 2 * d / x ^ 2 := by
      rw [← hxd]
      exact (eq_div_iff (by positivity : x ^ 2 ≠ 0)).2
        ((mul_comm _ _).trans (speedSq_mul hx))
    rw [hw', Real.sqrt_div (by positivity), Real.sqrt_mul (sq_nonneg u),
      Real.sqrt_sq hu.le, Real.sqrt_sq hx.le]
  have hχ : circChi a r x ^ 2 = a ^ 2 + r ^ 2 * (u ^ 2 * d) ^ 2 := by
    unfold circChi
    rw [Real.sq_sqrt (by positivity), hxd]
  unfold circRate
  rw [hw, hχ, he]
  field_simp

private lemma circ_rest_test {A r k : ℝ} {u a : ℝ → ℝ}
    (hA : 0 < A) (hr : 0 < r) (hk : 0 < k)
    (hu : ∀ n, 0 < u n) (ht : Tendsto u atTop (𝓝 0))
    (he : ∀ n, a n = A * r ^ 2 * u n ^ 5) :
    Tendsto (fun n =>
      circRate A (a n) r (1 + k * ((1 / 2 : ℝ) * u n ^ 2)) / a n)
      atTop (𝓝 (k ^ ((5 : ℝ) / 2))) := by
  let X := fun t : ℝ => 1 + k * ((1 / 2 : ℝ) * t ^ 2)
  let d := fun t : ℝ => k + k ^ 2 / 4 * t ^ 2
  let F := fun t : ℝ =>
    Real.sqrt (d t) / X t * ((A * r * t ^ 3) ^ 2 + d t ^ 2)
  let Z := fun t : ℝ => circChi (A * r ^ 2 * t ^ 5) r (X t)
  have hF : ContinuousAt F 0 := by
    unfold F d X
    fun_prop (disch := norm_num)
  have hZ : ContinuousAt Z 0 := by
    unfold Z X circChi
    fun_prop
  have hZ₀ : Z 0 = 0 := by
    simp [Z, X, circChi]
  have hkpow : Real.sqrt k * k ^ 2 = k ^ ((5 : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_add hk]
    norm_num
  have hF₀ : F 0 = k ^ ((5 : ℝ) / 2) := by
    simpa [F, d, X] using hkpow
  have hFt : Tendsto (fun n => F (u n)) atTop (𝓝 (k ^ ((5 : ℝ) / 2))) := by
    rw [← hF₀]
    exact hF.tendsto.comp ht
  have hZt : Tendsto (fun n => Z (u n)) atTop (𝓝 0) := by
    have hh : Tendsto (fun n => Z (u n)) atTop (𝓝 (Z 0)) :=
      hZ.tendsto.comp ht
    rw [hZ₀] at hh
    exact hh
  have hg := g_tendsto_zero hZt (Eventually.of_forall fun n =>
    show 0 ≤ Z (u n) from Real.sqrt_nonneg _)
  have hh := hFt.mul hg
  rw [mul_one] at hh
  apply hh.congr'
  apply Eventually.of_forall
  intro n
  change F (u n) * gaunt (Z (u n)) =
    circRate A (a n) r (X (u n)) / a n
  calc
    _ = F (u n) * gaunt (circChi (a n) r (X (u n))) := by
      simp only [Z, he n]
    _ = _ := (circ_rest_identity hA hr (hu n) hk (he n)).symm

private lemma circ_rest_uniform (P : PhysParams) {R : ℝ}
    (hR : 0 < R) (ε : ℝ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ E y : ℝ, 0 < E → E < δ → 1 < y →
        circRate ((2 / 3 : ℝ) * P.α_q) (E / P.E_S) (P.lambda_C / R) y = E / P.E_S →
        |(y - 1) / ((1 / 2 : ℝ) * (gamma_curv P E R) ^ ((8 : ℝ) / 5)) - 1| ≤ ε := by
  by_contra! h
  have hex : ∀ n : ℝ, ∃ E y : ℝ,
      0 < E ∧ E < (max 1 n)⁻¹ ∧ 1 < y ∧
      circRate ((2 / 3 : ℝ) * P.α_q) (E / P.E_S) (P.lambda_C / R) y = E / P.E_S ∧
      ε < |(y - 1) / ((1 / 2 : ℝ) * gamma_curv P E R ^ ((8 : ℝ) / 5)) - 1| := by
    intro n
    exact h (max 1 n)⁻¹ (inv_pos.mpr (zero_lt_one.trans_le (le_max_left _ _)))
  choose E y H using hex
  let A := (2 / 3 : ℝ) * P.α_q
  let r := P.lambda_C / R
  let a := fun n => E n / P.E_S
  let G := fun n => gamma_curv P (E n) R
  let u := fun n => G n ^ ((4 : ℝ) / 5)
  have hA : 0 < A := mul_pos (by norm_num) P.α_q_pos
  have hr : 0 < r := div_pos P.lambda_C_pos hR
  have ha : ∀ n, 0 < a n := fun n => div_pos (H n).1 P.E_S_pos
  have hG : ∀ n, 0 < G n := fun n => P.gamma_curv_pos (H n).1 hR
  have hu : ∀ n, 0 < u n :=
    fun n => Real.rpow_pos_of_pos (hG n) _
  have hEt : Tendsto E atTop (𝓝 0) :=
    small_limit (fun n => (H n).1.le) (fun n => (H n).2.1.le)
  have hGt : Tendsto G atTop (𝓝 0) := by
    have hb := ((hEt.const_mul (3 * (4 * Real.pi * P.ε₀))).mul_const
      (R ^ 2)).div_const (2 * |P.q|)
    have hp := hb.rpow_const (p := (1 : ℝ) / 4) (Or.inr (by norm_num))
    simpa [G, gamma_curv, Real.zero_rpow (by norm_num : (1 : ℝ) / 4 ≠ 0)] using hp
  have hut : Tendsto u atTop (𝓝 0) := by
    have hp := hGt.rpow_const (p := (4 : ℝ) / 5) (Or.inr (by norm_num))
    simpa [u, Real.zero_rpow (by norm_num : (4 : ℝ) / 5 ≠ 0)] using hp
  have hu₂ : ∀ n, u n ^ 2 = G n ^ ((8 : ℝ) / 5) := by
    intro n
    unfold u
    rw [sq, ← Real.rpow_add (hG n)]
    norm_num
  have hu₅ : ∀ n, u n ^ 5 = G n ^ 4 := by
    intro n
    unfold u
    rw [← Real.rpow_natCast, ← Real.rpow_mul (hG n).le]
    norm_num
  have he : ∀ n, a n = A * r ^ 2 * u n ^ 5 := by
    intro n
    rw [hu₅ n]
    have hs : a n = A * (r * G n ^ 2) ^ 2 :=
      classical_scale_eq P (H n).1 hR
    rw [hs]
    ring
  have hdata : ∀ᶠ n in atTop, 0 < (1 / 2 : ℝ) * u n ^ 2 ∧ 0 < a n ∧
      1 ≤ y n ∧ 1 ≤ y n ∧ circRate A (a n) r (y n) = a n ∧
      StrictMonoOn (circRate A (a n) r) (Set.Ici 1) := by
    apply Eventually.of_forall
    intro n
    have hy := (H n).2.2.1
    exact ⟨mul_pos (by norm_num) (sq_pos_of_pos (hu n)), ha n, hy.le, hy.le,
      (H n).2.2.2.1, (circRate_good hA (ha n) hr).2.1⟩
  have htest : ∀ k : ℝ, 0 < k →
      (∀ᶠ n in atTop, 1 ≤ 1 + k * ((1 / 2 : ℝ) * u n ^ 2)) ∧
      Tendsto (fun n =>
        circRate A (a n) r (1 + k * ((1 / 2 : ℝ) * u n ^ 2)) / a n)
        atTop (𝓝 (k ^ ((5 : ℝ) / 2))) := by
    intro k hk
    refine ⟨?_, circ_rest_test hA hr hk hu hut he⟩
    apply Eventually.of_forall
    intro n
    exact le_add_of_nonneg_right (by positivity)
  have hlim := ratio_limit (f := fun n => circRate A (a n) r)
    (b := fun _ => 1) (s := fun n => (1 / 2 : ℝ) * u n ^ 2) (y := y) (a := a)
    (p := (5 : ℝ) / 2) (by norm_num) hdata htest
  obtain ⟨n, hn⟩ := (hlim.eventually (Metric.ball_mem_nhds _ hε)).exists
  rw [Real.dist_eq, hu₂ n] at hn
  exact (H n).2.2.2.2.not_ge hn.le

private lemma circ_strong_uniform (ε : ℝ) (hε : 0 < ε) :
    ∃ M : ℝ, 0 < M ∧
      ∀ (P : PhysParams) (E R y : ℝ), 0 < E → 0 < R → 1 < y →
        circRate ((2 / 3 : ℝ) * P.α_q) (E / P.E_S) (P.lambda_C / R) y = E / P.E_S →
        let γ_star := gamma_curv_QED_circ P E R
        M < γ_star →
        M * max 1 (E / P.E_S) < (P.lambda_C / R) * γ_star ^ 2 →
        |y / γ_star - 1| ≤ ε := by
  dsimp only
  by_contra! h
  have hm : ∀ n : ℝ, 0 < max 1 n :=
    fun n => zero_lt_one.trans_le (le_max_left _ _)
  have hex : ∀ n : ℝ, ∃ P : PhysParams, ∃ E R y : ℝ,
      0 < E ∧ 0 < R ∧ 1 < y ∧
      circRate ((2 / 3 : ℝ) * P.α_q) (E / P.E_S) (P.lambda_C / R) y = E / P.E_S ∧
      max 1 n < gamma_curv_QED_circ P E R ∧
      max 1 n * max 1 (E / P.E_S) <
        P.lambda_C / R * gamma_curv_QED_circ P E R ^ 2 ∧
      ε < |y / gamma_curv_QED_circ P E R - 1| := by
    intro n
    exact h (max 1 n) (hm n)
  choose P E R y H using hex
  let A := fun n => (2 / 3 : ℝ) * (P n).α_q
  let a := fun n => E n / (P n).E_S
  let r := fun n => (P n).lambda_C / R n
  let S := fun n => gamma_curv_QED_circ (P n) (E n) (R n)
  let z := fun n => r n * S n ^ 2
  have hA : ∀ n, 0 < A n :=
    fun n => mul_pos (by norm_num) (P n).α_q_pos
  have ha : ∀ n, 0 < a n :=
    fun n => div_pos (H n).1 (P n).E_S_pos
  have hr : ∀ n, 0 < r n :=
    fun n => div_pos (P n).lambda_C_pos (H n).2.1
  have hS : ∀ n, 0 < S n :=
    fun n => (hm n).trans (H n).2.2.2.2.1
  have hz : ∀ n, 0 < z n :=
    fun n => mul_pos (hr n) (sq_pos_of_pos (hS n))
  have hy : ∀ n, 1 < y n := fun n => (H n).2.2.1
  have he : ∀ n, circRate (A n) (a n) (r n) (y n) = a n :=
    fun n => (H n).2.2.2.1
  have hs : ∀ n, a n = A n * c_Q * z n ^ ((2 : ℝ) / 3) :=
    fun n => strong_scale_eq (P n) (H n).1 (H n).2.1
  have ht : Tendsto S atTop atTop :=
    large_limit fun n => (H n).2.2.2.2.1.le
  have hb : ∀ n, max 1 n * max 1 (a n) ≤ z n :=
    fun n => (H n).2.2.2.2.2.1.le
  have hzt : Tendsto z atTop atTop := by
    apply large_limit
    intro n
    exact (le_mul_of_one_le_right (hm n).le (le_max_left _ _)).trans (hb n)
  have hat : Tendsto (fun n => a n / z n) atTop (𝓝 0) := by
    apply small_limit (fun n => (div_pos (ha n) (hz n)).le)
    intro n
    rw [← one_div, div_le_div_iff₀ (hz n) (hm n), one_mul, mul_comm]
    exact (mul_le_mul_of_nonneg_left (le_max_right _ _) (hm n).le).trans (hb n)
  have hlim : Tendsto (fun n => y n / S n) atTop (𝓝 1) := by
    refine circ_large_ratio (p := (2 : ℝ) / 3)
      (H := fun x => gauntPsi x / c_Q) (by norm_num)
      hA ha hr hS hy he ht hat ?_ ?_
    · intro n x hx
      change A n * qPower x / a n =
        (x / z n) ^ ((2 : ℝ) / 3) * (gauntPsi x / c_Q)
      rw [hs n, qPower_eq hx, Real.div_rpow hx.le (hz n).le]
      have hp := hA n
      have hQ := cq_pos
      have hzp : 0 < z n ^ ((2 : ℝ) / 3) := Real.rpow_pos_of_pos (hz n) _
      field_simp
    · intro X b hb' hX hXt
      have hlow : ∀ᶠ n in atTop, b / 2 ≤ X n / z n := by
        filter_upwards [hXt.eventually (lt_mem_nhds (half_lt_self hb'))] with n hn
        exact le_of_lt hn
      have htop : Tendsto X atTop atTop := by
        apply (top_mul_lower hzt (half_pos hb') hlow).congr'
        apply Eventually.of_forall
        intro n
        exact (mul_comm (z n) (X n / z n)).trans
          (div_mul_cancel₀ (X n) (hz n).ne')
      have hh := (psi_top.comp htop).div_const c_Q
      simpa [Function.comp_def, cq_pos.ne'] using hh
  obtain ⟨n, hn⟩ := (hlim.eventually (Metric.ball_mem_nhds _ hε)).exists
  rw [Real.dist_eq] at hn
  exact (H n).2.2.2.2.2.2.not_ge hn.le

theorem theorem_5b_i_circular_scaling_proof :
    let eqRate : PhysParams → ℝ → ℝ → ℝ → ℝ := fun P E₀ R γ =>
      let a := E₀ / P.E_S
      let r := P.lambda_C / R
      let χ := Real.sqrt (a ^ 2 + r ^ 2 * (γ ^ 2 - 1) ^ 2)
      (2 / 3 : ℝ) * P.α_q * Real.sqrt (1 - γ⁻¹ ^ 2) * χ ^ 2 * gaunt χ
    (∀ (P : PhysParams) {E₀ R : ℝ}, 0 < E₀ → 0 < R →
      ∃! γ_eq : ℝ, 1 < γ_eq ∧ eqRate P E₀ R γ_eq = E₀ / P.E_S) ∧
    (∀ ε : ℝ, 0 < ε → ∃ M δ : ℝ, 0 < M ∧ 0 < δ ∧
      ∀ (P : PhysParams) (E₀ R γ_eq : ℝ), 0 < E₀ → 0 < R → 1 < γ_eq →
        eqRate P E₀ R γ_eq = E₀ / P.E_S →
        M < gamma_curv P E₀ R →
        max 1 ((2 / 3 : ℝ) * P.α_q) * (P.lambda_C / R) * (gamma_curv P E₀ R) ^ 2 < δ →
        |γ_eq / gamma_curv P E₀ R - 1| ≤ ε) ∧
    (∀ (P : PhysParams) {R : ℝ}, 0 < R → ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ (E₀ γ_eq : ℝ), 0 < E₀ → E₀ < δ → 1 < γ_eq →
        eqRate P E₀ R γ_eq = E₀ / P.E_S →
        |(γ_eq - 1) / ((1 / 2 : ℝ) * (gamma_curv P E₀ R) ^ ((8 : ℝ) / 5)) - 1| ≤ ε) ∧
    (∀ ε : ℝ, 0 < ε → ∃ M : ℝ, 0 < M ∧
      ∀ (P : PhysParams) (E₀ R γ_eq : ℝ), 0 < E₀ → 0 < R → 1 < γ_eq →
        eqRate P E₀ R γ_eq = E₀ / P.E_S →
        let γ_star := gamma_curv_QED_circ P E₀ R
        M < γ_star →
        M * max 1 (E₀ / P.E_S) < (P.lambda_C / R) * γ_star ^ 2 →
        |γ_eq / γ_star - 1| ≤ ε) := by
  exact ⟨fun P _ _ hE hR => circ_unique P hE hR,
    circ_classical_uniform, fun P _ hR => circ_rest_uniform P hR,
    circ_strong_uniform⟩

private noncomputable def transverseNorm (P : PhysParams) (E B p : Vec3) : ℝ :=
  let u := (betaMag P p)⁻¹ • betaVec P p
  ‖E - (inner ℝ E u) • u + cross3 (betaVec P p) (P.c • B)‖

private noncomputable def geomCurv (P : PhysParams) (E B p : Vec3) : ℝ :=
  |P.q| * transverseNorm P E B p /
    (lorentzGamma P p * P.m * P.c ^ 2 * (betaMag P p) ^ 2)

private noncomputable def qedLoss (P : PhysParams) (E B p : Vec3) : ℝ :=
  (betaMag P p) ^ 2 * gaunt (chiParam P E B p) * P_rad P E B p / (P.m * P.c ^ 2)

private noncomputable def qedDrive (P : PhysParams) (E p : Vec3) : ℝ :=
  (P.q / (P.m * P.c)) * inner ℝ E (betaVec P p)

private noncomputable def qedForce (P : PhysParams) (E B p : Vec3) : Vec3 :=
  P.q • (E + cross3 (vVec P p) B) -
    (gaunt (chiParam P E B p) * P_rad P E B p / P.c ^ 2) • vVec P p

private noncomputable def tangentDeriv (p p' : Vec3) : Vec3 :=
  let u := ‖p‖⁻¹ • p
  ‖p‖⁻¹ • (p' - (inner ℝ p' u) • u)

private lemma geomCurv_nonneg (P : PhysParams) (E B p : Vec3) :
    0 ≤ geomCurv P E B p := by
  have hg := lorentzGamma_pos P p
  have hm := P.hm
  have hc := P.hc
  unfold geomCurv transverseNorm
  dsimp only
  positivity

private lemma transverse_le (P : PhysParams) (E B p : Vec3) (hβ : 0 < betaMag P p) :
    transverseNorm P E B p ≤ wEff P E B p := by
  have hsq : transverseNorm P E B p ^ 2 ≤ wEffSq P E B p :=
    wEffSq_ge_wPerp_sq P E B p hβ
  rw [← wEff_sq] at hsq
  have hw := wEff_nonneg P E B p
  nlinarith

private lemma tangent_velocity_eq (P : PhysParams) (p : Vec3) :
    ‖vVec P p‖⁻¹ • vVec P p = ‖p‖⁻¹ • p := by
  have hm := P.hm
  have hg := lorentzGamma_pos P p
  have hs : 0 < 1 / (lorentzGamma P p * P.m) := by positivity
  unfold vVec
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos hs, smul_smul,
    mul_inv_rev, mul_assoc, inv_mul_cancel₀ hs.ne', mul_one]

private lemma geomCurv_eq_tangent (P : PhysParams) (E B p : Vec3)
    (hβ : 0 < betaMag P p) :
    ‖tangentDeriv p (qedForce P E B p)‖ / ‖vVec P p‖ = geomCurv P E B p := by
  unfold tangentDeriv
  dsimp only
  rw [unit_p_eq_unit_beta P p ((p_ne_zero_iff P p).2 hβ)]
  exact curvature_eq_wPerp_collinear_drag P E B p
    (gaunt (chiParam P E B p) * P_rad P E B p / P.c ^ 2) hβ

private lemma geomCurv_witness (P : PhysParams)
    {E B : Vec3 → ℝ → Vec3} {x p : ℝ → Vec3} {t₀ t₁ t : ℝ}
    (hsol : IsModel3Solution P E B t₀ t₁ x p)
    (ht : t ∈ Set.Icc t₀ t₁) (hβ : 0 < betaMag P (p t)) :
    ∃ a : Vec3, 0 < ‖vVec P (p t)‖ ∧
      HasDerivWithinAt (fun s => ‖vVec P (p s)‖⁻¹ • vVec P (p s))
        a (Set.Icc t₀ t₁) t ∧
      ‖a‖ / ‖vVec P (p t)‖ = geomCurv P (E (x t) t) (B (x t) t) (p t) := by
  refine ⟨tangentDeriv (p t) (qedForce P (E (x t) t) (B (x t) t) (p t)),
    ?_, ?_, geomCurv_eq_tangent P _ _ _ hβ⟩
  · rw [norm_vVec_eq]
    exact mul_pos P.hc hβ
  · simp_rw [tangent_velocity_eq]
    exact hasDerivWithinAt_unit_tangent (hsol.hp_deriv t ht)
      ((p_ne_zero_iff P (p t)).2 hβ)

private lemma gamma_beta_sq (P : PhysParams) (p : Vec3) :
    lorentzGamma P p ^ 2 * betaMag P p ^ 2 = lorentzGamma P p ^ 2 - 1 := by
  rw [betaMag_sq]
  exact speedSq_mul (lorentzGamma_pos P p)

private lemma transverse_chi (P : PhysParams) (E B p : Vec3)
    (hβ : 0 < betaMag P p) :
    lorentzGamma P p * transverseNorm P E B p / P.E_S =
      P.lambda_C * (lorentzGamma P p ^ 2 - 1) * geomCurv P E B p := by
  have hm := P.hm
  have hc := P.hc
  have hq := P.q_abs_pos
  have hl := P.lambda_C_pos
  have hg := lorentzGamma_pos P p
  rw [← gamma_beta_sq, schwinger_eq]
  unfold geomCurv
  field_simp

private lemma loss_nonneg (P : PhysParams) (E B p : Vec3) :
    0 ≤ qedLoss P E B p := by
  have hm := P.hm
  have hc := P.hc
  exact div_nonneg
    (mul_nonneg (mul_nonneg (sq_nonneg _) (g_nonneg _)) (P_rad_nonneg P E B p))
    (by positivity)

private lemma loss_qPower (P : PhysParams) (E B p : Vec3) :
    qedLoss P E B p =
      (2 / 3 : ℝ) * P.α_q / P.lambda_C * betaMag P p *
        qPower (chiParam P E B p) * ‖vVec P p‖ := by
  have hm := P.hm
  have hc := P.hc
  have hq := P.q_abs_pos
  have hl := P.lambda_C_pos
  unfold qedLoss qPower P_rad
  rw [norm_vVec_eq, P.τ₀_eq_two_thirds_r_q_div_c, P.r_q_eq_alpha_mul_lambda_C,
    ← wEff_sq, ← sq_abs P.q]
  unfold chiParam
  rw [schwinger_eq]
  field_simp

private lemma loss_lower (P : PhysParams) (E B p : Vec3) (hβ : 0 < betaMag P p)
    {g : ℝ}
    (hcomp : transverseNorm P E B p ^ 2 * g ≤
      wEff P E B p ^ 2 * gaunt (chiParam P E B p)) :
    (2 / 3 : ℝ) * P.r_q * (PhiHat (lorentzGamma P p) * g) *
      geomCurv P E B p ^ 2 * ‖vVec P p‖ ≤ qedLoss P E B p := by
  have hm := P.hm
  have hc := P.hc
  have hg := lorentzGamma_pos P p
  have hr := P.r_q_pos
  let D := betaMag P p ^ 2 *
    (P.τ₀ * (P.q ^ 2 / P.m) * lorentzGamma P p ^ 2) / (P.m * P.c ^ 2)
  have hD : 0 ≤ D := by
    have ht := P.τ₀_pos
    unfold D
    positivity
  calc
    _ = D * (transverseNorm P E B p ^ 2 * g) := by
      unfold D geomCurv
      rw [PhiHat_eq_gamma_pow_four_mul_beta_pow_five, norm_vVec_eq,
        P.τ₀_eq_two_thirds_r_q_div_c, ← sq_abs P.q]
      field_simp
    _ ≤ D * (wEff P E B p ^ 2 * gaunt (chiParam P E B p)) :=
      mul_le_mul_of_nonneg_left hcomp hD
    _ = qedLoss P E B p := by
      unfold D qedLoss P_rad
      rw [wEff_sq]
      ring

private lemma drive_upper (P : PhysParams) (E p : Vec3) {E₀ : ℝ} (hE : ‖E‖ ≤ E₀) :
    qedDrive P E p ≤ |P.q| * E₀ / (P.m * P.c ^ 2) * ‖vVec P p‖ := by
  have hm := P.hm
  have hc := P.hc
  have hβ : 0 ≤ betaMag P p := norm_nonneg _
  calc
    _ ≤ |qedDrive P E p| := le_abs_self _
    _ = |P.q| / (P.m * P.c) * |inner ℝ E (betaVec P p)| := by
      unfold qedDrive
      rw [abs_mul, abs_div, abs_of_pos (mul_pos hm hc)]
    _ ≤ |P.q| / (P.m * P.c) * (E₀ * betaMag P p) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact (abs_real_inner_le_norm E (betaVec P p)).trans
        (mul_le_mul_of_nonneg_right hE hβ)
    _ = _ := by
      rw [norm_vVec_eq]
      field_simp

private lemma bounded_field_comp (P : PhysParams) (E B p : Vec3)
    {E₀ B₀ : ℝ} (hE : ‖E‖ ≤ E₀) (hB : ‖B‖ ≤ B₀)
    (hβ : 0 < betaMag P p) :
    transverseNorm P E B p ^ 2 *
        gaunt ((E₀ + P.c * B₀) / P.E_S * lorentzGamma P p) ≤
      wEff P E B p ^ 2 * gaunt (chiParam P E B p) := by
  have hc := P.hc
  have hs := P.E_S_pos
  have hg := lorentzGamma_pos P p
  have hw := wEff_nonneg P E B p
  have ht := transverse_le P E B p hβ
  have ht₀ : 0 ≤ transverseNorm P E B p := norm_nonneg _
  have hf : ‖lorentzField P E B p‖ ≤ E₀ + P.c * B₀ := by
    unfold lorentzField
    apply (norm_add_le _ _).trans
    apply add_le_add hE
    apply (norm_cross3_le _ _).trans
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hc]
    calc
      _ ≤ 1 * (P.c * ‖B‖) :=
        mul_le_mul_of_nonneg_right (betaMag_lt_one P p).le (by positivity)
      _ ≤ _ := by
        rw [one_mul]
        exact mul_le_mul_of_nonneg_left hB hc.le
  have hwf : wEff P E B p ≤ ‖lorentzField P E B p‖ := by
    have hsq := wEff_sq P E B p
    unfold wEffSq at hsq
    nlinarith [sq_nonneg (inner ℝ E (betaVec P p)), norm_nonneg (lorentzField P E B p)]
  have hχ₀ : 0 ≤ chiParam P E B p := by
    unfold chiParam
    positivity
  have hχ : chiParam P E B p ≤ (E₀ + P.c * B₀) / P.E_S * lorentzGamma P p := by
    unfold chiParam
    calc
      _ ≤ lorentzGamma P p * (E₀ + P.c * B₀) / P.E_S :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hwf.trans hf) hg.le) hs.le
      _ = _ := by ring
  exact mul_le_mul (by nlinarith)
    (g_anti.antitoneOn hχ₀ (hχ₀.trans hχ) hχ)
    (g_nonneg _) (sq_nonneg _)

private lemma bounded_curv_comp (P : PhysParams) (E B p : Vec3)
    {k : ℝ} (hβ : 0 < betaMag P p) (hk : geomCurv P E B p ≤ k) :
    transverseNorm P E B p ^ 2 *
        gaunt (P.lambda_C * (lorentzGamma P p ^ 2 - 1) * k) ≤
      wEff P E B p ^ 2 * gaunt (chiParam P E B p) := by
  let z := lorentzGamma P p * transverseNorm P E B p / P.E_S
  have hg := lorentzGamma_pos P p
  have hs := P.E_S_pos
  have hl := P.lambda_C_pos
  have ht₀ : 0 ≤ transverseNorm P E B p := norm_nonneg _
  have hz : 0 ≤ z := by unfold z; positivity
  have hχ : z ≤ chiParam P E B p :=
    div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (transverse_le P E B p hβ) hg.le) hs.le
  have hz' : z ≤ P.lambda_C * (lorentzGamma P p ^ 2 - 1) * k := by
    unfold z
    rw [transverse_chi P E B p hβ]
    have hsq : 0 ≤ lorentzGamma P p ^ 2 - 1 := by
      rw [← norm_uVec_sq]
      positivity
    exact mul_le_mul_of_nonneg_left hk (mul_nonneg hl.le hsq)
  have hh := qPower_strictMono.monotoneOn hz (hz.trans hχ) hχ
  calc
    _ ≤ transverseNorm P E B p ^ 2 * gaunt z :=
      mul_le_mul_of_nonneg_left (g_anti.antitoneOn hz (hz.trans hz') hz') (sq_nonneg _)
    _ = (P.E_S / lorentzGamma P p) ^ 2 * qPower z := by
      unfold qPower z
      field_simp
    _ ≤ (P.E_S / lorentzGamma P p) ^ 2 * qPower (chiParam P E B p) :=
      mul_le_mul_of_nonneg_left hh (sq_nonneg _)
    _ = _ := by
      unfold qPower chiParam
      field_simp

private lemma zero_field_chi (P : PhysParams) (B p : Vec3)
    {δ : ℝ} (hβ : 0 < betaMag P p) (hk : geomCurv P 0 B p = 1 / δ) :
    chiParam P 0 B p = P.lambda_C * (lorentzGamma P p ^ 2 - 1) / δ := by
  have ht : transverseNorm P 0 B p = wEff P 0 B p := by
    have hsq := wEffSq_decomp P 0 B p hβ
    have he : wEffSq P 0 B p = transverseNorm P 0 B p ^ 2 := by
      simpa [transverseNorm] using hsq
    unfold wEff
    rw [he, Real.sqrt_sq (show 0 ≤ transverseNorm P 0 B p from norm_nonneg _)]
  unfold chiParam
  rw [← ht, transverse_chi P 0 B p hβ, hk]
  ring

private lemma corner_loss_bound (P : PhysParams) (B p : Vec3) {Γ δ : ℝ}
    (hδ : 0 < δ) (hΓ : 1 < Γ) (hg : lorentzGamma P p ≤ Γ)
    (hk : 0 < betaMag P p → geomCurv P 0 B p = 1 / δ) :
    qedLoss P 0 B p ≤
      ((2 / 3 : ℝ) * P.α_q / P.lambda_C *
        ((P.lambda_C * Γ ^ 2 / δ) ^ ((2 : ℝ) / 3) * c_Q)) * ‖vVec P p‖ := by
  have hΓ₀ := zero_lt_one.trans hΓ
  have hA := P.α_q_pos
  have hl := P.lambda_C_pos
  have hQ := cq_pos
  have hβ₀ : 0 ≤ betaMag P p := norm_nonneg _
  rcases hβ₀.eq_or_lt with hβ | hβ
  · unfold qedLoss
    rw [← hβ]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      zero_mul, zero_div]
    positivity
  have hχ := zero_field_chi P B p hβ (hk hβ)
  have hχ₀ : 0 ≤ chiParam P 0 B p := by
    have hw := wEff_nonneg P 0 B p
    have hp := lorentzGamma_pos P p
    have hs := P.E_S_pos
    unfold chiParam
    positivity
  have htop : 0 < P.lambda_C * Γ ^ 2 / δ := by positivity
  have hle : chiParam P 0 B p ≤ P.lambda_C * Γ ^ 2 / δ := by
    rw [hχ]
    apply div_le_div_of_nonneg_right _ hδ.le
    apply mul_le_mul_of_nonneg_left _ hl.le
    nlinarith [lorentzGamma_pos P p]
  have hq : qPower (chiParam P 0 B p) ≤
      (P.lambda_C * Γ ^ 2 / δ) ^ ((2 : ℝ) / 3) * c_Q := by
    apply (qPower_strictMono.monotoneOn hχ₀ htop.le hle).trans
    rw [qPower_eq htop]
    exact mul_le_mul_of_nonneg_left (psi_lt htop).le (Real.rpow_nonneg htop.le _)
  have hqn : 0 ≤ qPower (chiParam P 0 B p) :=
    mul_nonneg (sq_nonneg _) (g_nonneg _)
  rw [loss_qPower]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact (mul_le_of_le_one_left hqn (betaMag_lt_one P p).le).trans hq

private lemma corner_constant (P : PhysParams) {Γ δ θ : ℝ}
    (hΓ : 0 < Γ) (hδ : 0 < δ) :
    ((2 / 3 : ℝ) * P.α_q / P.lambda_C *
        ((P.lambda_C * Γ ^ 2 / δ) ^ ((2 : ℝ) / 3) * c_Q)) * (θ * δ) =
      (2 * c_Q / 3) * P.α_q * P.lambda_C ^ (-(1 : ℝ) / 3) *
        θ * Γ ^ ((4 : ℝ) / 3) * δ ^ ((1 : ℝ) / 3) := by
  have hl := P.lambda_C_pos
  have hd : 0 < δ ^ ((2 : ℝ) / 3) := by positivity
  have hel : P.lambda_C ^ (-(1 : ℝ) / 3) * P.lambda_C =
      P.lambda_C ^ ((2 : ℝ) / 3) := by
    calc
      _ = P.lambda_C ^ (-(1 : ℝ) / 3) * P.lambda_C ^ (1 : ℝ) := by
        rw [Real.rpow_one]
      _ = _ := by
        rw [← Real.rpow_add hl]
        norm_num
  have hed : δ ^ ((1 : ℝ) / 3) * δ ^ ((2 : ℝ) / 3) = δ := by
    rw [← Real.rpow_add hδ]
    norm_num
  rw [Real.div_rpow (by positivity) hδ.le, Real.mul_rpow hl.le (sq_nonneg Γ),
    rp_sq hΓ.le, show (2 : ℝ) * (2 / 3) = 4 / 3 by norm_num]
  rw [← hel]
  conv_lhs =>
    arg 2
    rw [← hed]
  field_simp

private lemma gamma_balance_integral (P : PhysParams)
    {E B : Vec3 → ℝ → Vec3} {x p : ℝ → Vec3} {t₀ t₁ : ℝ}
    (hsol : IsModel3Solution P E B t₀ t₁ x p)
    {a b : ℝ} (hab : a < b) (ha : t₀ ≤ a) (hb : b ≤ t₁) :
    let D : ℝ → ℝ := fun t =>
      qedDrive P (E (x t) t) (p t) - qedLoss P (E (x t) t) (B (x t) t) (p t)
    ContinuousOn D (Set.Icc a b) ∧
      (∫ t in a..b, D t) = lorentzGamma P (p b) - lorentzGamma P (p a) := by
  let D : ℝ → ℝ := fun t =>
    qedDrive P (E (x t) t) (p t) - qedLoss P (E (x t) t) (B (x t) t) (p t)
  let γ := fun t => lorentzGamma P (p t)
  let F := fun t => qedForce P (E (x t) t) (B (x t) t) (p t)
  have hs : Set.Icc a b ⊆ Set.Icc t₀ t₁ :=
    Set.Icc_subset_Icc ha hb
  have hu := uniqueDiffOn_Icc hab
  have hp : ∀ t ∈ Set.Icc a b, HasDerivWithinAt p (F t) (Set.Icc a b) t := by
    intro t ht
    exact (hsol.hp_deriv t (hs ht)).mono hs
  have hF : ContinuousOn F (Set.Icc a b) := by
    have hc : ContDiffOn ℝ 1 p (Set.Icc a b) := hsol.hp_c1.mono hs
    have hd : ContinuousOn (derivWithin p (Set.Icc a b)) (Set.Icc a b) := by
      apply hc.continuousOn_derivWithin
      all_goals first | exact hu | norm_num
    apply hd.congr
    intro t ht
    exact ((hp t ht).derivWithin (hu t ht)).symm
  have hγ : ∀ t ∈ Set.Icc a b, HasDerivWithinAt γ (D t) (Set.Icc a b) t := by
    intro t ht
    exact (model3_gamma_deriv P hsol (hs ht)).mono hs
  have hcγ : ContinuousOn γ (Set.Icc a b) :=
    fun t ht => (hγ t ht).continuousWithinAt
  have hcp := hsol.hp_c1.continuousOn.mono hs
  have hcv : ContinuousOn (fun t => vVec P (p t)) (Set.Icc a b) := by
    have hsc : ContinuousOn (fun t => 1 / (γ t * P.m)) (Set.Icc a b) :=
      continuousOn_const.div (hcγ.mul continuousOn_const)
        (fun t _ => (mul_pos (lorentzGamma_pos P (p t)) P.hm).ne')
    exact hsc.smul hcp
  have hcb : ContinuousOn (fun t => betaVec P (p t)) (Set.Icc a b) := by
    have hsc : ContinuousOn (fun _ : ℝ => 1 / P.c) (Set.Icc a b) :=
      continuousOn_const
    exact hsc.smul hcv
  have hcD : ContinuousOn D (Set.Icc a b) := by
    have hh : ContinuousOn
        (fun t => inner ℝ (betaVec P (p t)) (F t) / (P.m * P.c)) (Set.Icc a b) :=
      (hcb.inner hF).div_const _
    apply hh.congr
    intro t ht
    exact ((hγ t ht).derivWithin (hu t ht)).symm.trans
      ((hasDerivWithinAt_lorentzGamma P (hp t ht)).derivWithin (hu t ht))
  refine ⟨hcD, ?_⟩
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab.le hcγ
  · intro t ht
    exact (hγ t (Set.Ioo_subset_Icc_self ht)).hasDerivAt
      (Icc_mem_nhds ht.1 ht.2)
  · exact hcD.intervalIntegrable_of_Icc hab.le

private lemma speed_continuous (P : PhysParams)
    {E B : Vec3 → ℝ → Vec3} {x p : ℝ → Vec3} {t₀ t₁ : ℝ}
    (hsol : IsModel3Solution P E B t₀ t₁ x p) :
    ContinuousOn (fun t => ‖vVec P (p t)‖) (Set.Icc t₀ t₁) := by
  have hp := hsol.hp_c1.continuousOn
  have hg : ContinuousOn (fun t => lorentzGamma P (p t)) (Set.Icc t₀ t₁) :=
    fun t ht => (model3_gamma_deriv P hsol ht).continuousWithinAt
  have hsc : ContinuousOn (fun t => 1 / (lorentzGamma P (p t) * P.m))
      (Set.Icc t₀ t₁) :=
    continuousOn_const.div (hg.mul continuousOn_const)
      (fun t _ => (mul_pos (lorentzGamma_pos P (p t)) P.hm).ne')
  have hv : ContinuousOn (fun t => vVec P (p t)) (Set.Icc t₀ t₁) :=
    hsc.smul hp
  exact hv.norm

private lemma magnetic_gamma_le (P : PhysParams)
    {B : Vec3 → ℝ → Vec3} {x p : ℝ → Vec3} {t₀ t₁ : ℝ}
    (hsol : IsModel3Solution P (fun _ _ => 0) B t₀ t₁ x p)
    {t : ℝ} (ht : t ∈ Set.Icc t₀ t₁) :
    lorentzGamma P (p t) ≤ lorentzGamma P (p t₀) := by
  rcases ht.1.eq_or_lt with h | h
  · subst t
    exact le_rfl
  obtain ⟨hc, he⟩ := gamma_balance_integral P hsol h le_rfl ht.2
  have hn : (∫ s in t₀..t,
      qedDrive P 0 (p s) - qedLoss P 0 (B (x s) s) (p s)) ≤ 0 := by
    calc
      _ ≤ ∫ _s in t₀..t, (0 : ℝ) := by
        apply intervalIntegral.integral_mono_on h.le
        · exact hc.intervalIntegrable_of_Icc h.le
        · exact continuousOn_const.intervalIntegrable_of_Icc h.le
        · intro s _
          simpa [qedDrive] using loss_nonneg P 0 (B (x s) s) (p s)
      _ = 0 := by simp
  rw [he] at hn
  exact sub_nonpos.mp hn

theorem theorem_5b_ii_sharp_corner_proof
    (P : PhysParams) {δ θ t₀ t₁ : ℝ} (hδ : 0 < δ) (hθ : 0 < θ)
    {B : Vec3 → ℝ → Vec3} {x p : ℝ → Vec3}
    (hsol : IsModel3Solution P (fun _ _ => 0) B t₀ t₁ x p)
    (hΓ : 1 < lorentzGamma P (p t₀))
    (harc : (∫ t in t₀..t₁, ‖vVec P (p t)‖) = θ * δ)
    (hcurv : ∀ t ∈ Set.Icc t₀ t₁, ∀ a : Vec3, 0 < ‖vVec P (p t)‖ →
      HasDerivWithinAt (fun s => ‖vVec P (p s)‖⁻¹ • vVec P (p s)) a (Set.Icc t₀ t₁) t →
      ‖a‖ / ‖vVec P (p t)‖ = 1 / δ) :
    let Γ := lorentzGamma P (p t₀)
    Γ - lorentzGamma P (p t₁) ≤
      (2 * c_Q / 3) * P.α_q * P.lambda_C ^ (-(1 : ℝ) / 3) * θ * Γ ^ ((4 : ℝ) / 3) * δ ^ ((1 : ℝ) / 3) := by
  let Γ := lorentzGamma P (p t₀)
  let C := (2 / 3 : ℝ) * P.α_q / P.lambda_C *
    ((P.lambda_C * Γ ^ 2 / δ) ^ ((2 : ℝ) / 3) * c_Q)
  have ht : t₀ < t₁ := by
    refine hsol.ht.lt_of_ne ?_
    intro h
    subst t₁
    rw [intervalIntegral.integral_same] at harc
    exact (mul_pos hθ hδ).ne harc
  obtain ⟨hc, he⟩ := gamma_balance_integral P hsol ht le_rfl le_rfl
  have hv := speed_continuous P hsol
  have hm : (∫ t in t₀..t₁,
      -(qedDrive P 0 (p t) - qedLoss P 0 (B (x t) t) (p t))) ≤
      ∫ t in t₀..t₁, C * ‖vVec P (p t)‖ := by
    apply intervalIntegral.integral_mono_on ht.le
    · exact hc.neg.intervalIntegrable_of_Icc ht.le
    · exact (continuousOn_const.mul hv).intervalIntegrable_of_Icc ht.le
    · intro t hmem
      have hk : 0 < betaMag P (p t) →
          geomCurv P 0 (B (x t) t) (p t) = 1 / δ := by
        intro hβ
        obtain ⟨a, ha, hd, heq⟩ := geomCurv_witness P hsol hmem hβ
        exact heq.symm.trans (hcurv t hmem a ha hd)
      have hb := corner_loss_bound P (B (x t) t) (p t) hδ hΓ
        (magnetic_gamma_le P hsol hmem) hk
      simpa [qedDrive, C, Γ] using hb
  rw [intervalIntegral.integral_neg, he, intervalIntegral.integral_const_mul, harc] at hm
  have hconst : C * (θ * δ) =
      (2 * c_Q / 3) * P.α_q * P.lambda_C ^ (-(1 : ℝ) / 3) *
        θ * Γ ^ ((4 : ℝ) / 3) * δ ^ ((1 : ℝ) / 3) :=
    corner_constant P (zero_lt_one.trans hΓ) hδ
  rw [hconst, neg_sub] at hm
  exact hm

private lemma last_crossing {f : ℝ → ℝ} {a b u : ℝ}
    (hab : a ≤ b) (hc : ContinuousOn f (Set.Icc a b))
    (ha : f a ≤ u) (hb : u < f b) :
    ∃ s : ℝ, a ≤ s ∧ s < b ∧ f s = u ∧ ∀ t ∈ Set.Icc s b, u ≤ f t := by
  let F : ℝ → ℝ := fun t => f (max a (min b t))
  have hF : Continuous F := by
    apply hc.comp_continuous (by fun_prop : Continuous (fun t : ℝ => max a (min b t)))
    intro t
    exact ⟨le_max_left _ _, max_le hab (min_le_left _ _)⟩
  have he : ∀ t ∈ Set.Icc a b, F t = f t := by
    intro t ht
    unfold F
    rw [min_eq_right ht.2, max_eq_right ht.1]
  let S := Set.Icc a b ∩ F ⁻¹' Set.Iic u
  have hs : IsCompact S :=
    isCompact_Icc.inter_right (isClosed_Iic.preimage hF)
  have hne : S.Nonempty := by
    refine ⟨a, ⟨le_rfl, hab⟩, ?_⟩
    change F a ≤ u
    rw [he a ⟨le_rfl, hab⟩]
    exact ha
  obtain ⟨s, hsm, hmax⟩ := hs.exists_isMaxOn hne continuousOn_id
  have hsab : s ∈ Set.Icc a b := hsm.1
  have hsu : f s ≤ u := by
    rw [← he s hsab]
    exact hsm.2
  have hsb : s < b := by
    refine hsab.2.lt_of_ne ?_
    intro h
    subst s
    exact hb.not_ge hsu
  have hafter : ∀ t ∈ Set.Icc s b, s < t → u < f t := by
    intro t ht hst
    by_contra! hn
    have htab : t ∈ Set.Icc a b := ⟨hsab.1.trans ht.1, ht.2⟩
    have htm : t ∈ S := by
      refine ⟨htab, ?_⟩
      change F t ≤ u
      rw [he t htab]
      exact hn
    exact hst.not_ge (hmax htm)
  have hse : f s = u := by
    refine hsu.eq_of_not_lt ?_
    intro hlt
    obtain ⟨v, hv, hv'⟩ := exists_between hlt
    have hvb := hv'.trans hb
    have hsub : Set.Icc s b ⊆ Set.Icc a b := Set.Icc_subset_Icc hsab.1 le_rfl
    obtain ⟨t, ht, hvt⟩ := intermediate_value_Icc hsb.le (hc.mono hsub)
      (show v ∈ Set.Icc (f s) (f b) from ⟨hv.le, hvb.le⟩)
    have hst : s < t := by
      refine ht.1.lt_of_ne ?_
      intro h
      subst t
      linarith
    have := hafter t ht hst
    linarith
  refine ⟨s, hsab.1, hsb, hse, ?_⟩
  intro t ht
  rcases ht.1.eq_or_lt with h | h
  · subst t
    exact hse.ge
  · exact (hafter t ht h).le

private lemma curvature_integral (P : PhysParams)
    {R t₀ t₁ a b : ℝ} {E B : Vec3 → ℝ → Vec3} {x p : ℝ → Vec3}
    (hsol : IsModel3Solution P E B t₀ t₁ x p)
    (hR : 0 < R) (hab : a < b) (ha : t₀ ≤ a) (hb : b ≤ t₁)
    (hball : ∀ t ∈ Set.Icc t₀ t₁, ‖x t‖ ≤ R)
    (hβ : ∀ t ∈ Set.Icc a b, 0 < betaMag P (p t)) :
    let L := ∫ t in a..b, ‖vVec P (p t)‖
    let K := fun t => geomCurv P (E (x t) t) (B (x t) t) (p t)
    0 < L ∧ ContinuousOn K (Set.Icc a b) ∧
      (max (L - 2 * R) 0) ^ 2 / (L * R ^ 2) ≤
        ∫ t in a..b, K t ^ 2 * ‖vVec P (p t)‖ := by
  let F := fun t => qedForce P (E (x t) t) (B (x t) t) (p t)
  let K := fun t => geomCurv P (E (x t) t) (B (x t) t) (p t)
  let T := fun t => tangentDeriv (p t) (F t)
  let v := fun t => ‖vVec P (p t)‖
  have hsub := Set.Icc_subset_Icc ha hb
  have hp : ∀ t ∈ Set.Icc a b, HasDerivWithinAt p (F t) (Set.Icc a b) t := by
    intro t ht
    exact (hsol.hp_deriv t (hsub ht)).mono hsub
  have hx : ∀ t ∈ Set.Icc a b,
      HasDerivWithinAt x (vVec P (p t)) (Set.Icc a b) t := by
    intro t ht
    exact (hsol.hx_deriv t (hsub ht)).mono hsub
  have hu := uniqueDiffOn_Icc hab
  have hcp := hsol.hp_c1.mono hsub
  have hF : ContinuousOn F (Set.Icc a b) := by
    have hd : ContinuousOn (derivWithin p (Set.Icc a b)) (Set.Icc a b) := by
      apply hcp.continuousOn_derivWithin
      all_goals first | exact hu | norm_num
    exact hd.congr fun t ht => ((hp t ht).derivWithin (hu t ht)).symm
  have hpn : ∀ t ∈ Set.Icc a b, ‖p t‖ ≠ 0 := by
    intro t ht
    exact norm_ne_zero_iff.mpr ((p_ne_zero_iff P (p t)).2 (hβ t ht))
  have hn : ContinuousOn (fun t => ‖p t‖⁻¹) (Set.Icc a b) :=
    hcp.continuousOn.norm.inv₀ hpn
  have hU : ContinuousOn (fun t => ‖p t‖⁻¹ • p t) (Set.Icc a b) :=
    hn.smul hcp.continuousOn
  have hinner : ContinuousOn
      (fun t => inner ℝ (F t) (‖p t‖⁻¹ • p t)) (Set.Icc a b) :=
    hF.inner hU
  have hproj : ContinuousOn
      (fun t => inner ℝ (F t) (‖p t‖⁻¹ • p t) • (‖p t‖⁻¹ • p t))
      (Set.Icc a b) :=
    hinner.smul hU
  have hT : ContinuousOn T (Set.Icc a b) :=
    hn.smul (hF.sub hproj)
  have hv : ContinuousOn v (Set.Icc a b) := (speed_continuous P hsol).mono hsub
  have hvp : ∀ t ∈ Set.Icc a b, v t ≠ 0 := by
    intro t ht
    unfold v
    rw [norm_vVec_eq]
    exact (mul_pos P.hc (hβ t ht)).ne'
  have he : ∀ t ∈ Set.Icc a b, ‖T t‖ / v t = K t := by
    intro t ht
    exact geomCurv_eq_tangent P _ _ _ (hβ t ht)
  have hcK : ContinuousOn K (Set.Icc a b) :=
    (hT.norm.div hv hvp).congr fun t ht => (he t ht).symm
  obtain ⟨hL, hcur⟩ := arclength_reparam_ball_curv_shifted P hR hab
    (fun t ht => hball t (hsub ht)) hx hp hF hβ
  refine ⟨hL, hcK, ?_⟩
  have hcur₀ := hcur 0 le_rfl (by norm_num)
  have heq : (∫ t in a..b, (max (‖T t‖ / v t - 0) 0) ^ 2 * v t) =
      ∫ t in a..b, K t ^ 2 * v t := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [Set.uIcc_of_le hab.le] at ht
    change (max (‖T t‖ / v t - 0) 0) ^ 2 * v t = K t ^ 2 * v t
    rw [he t ht, sub_zero,
      max_eq_left (show 0 ≤ K t from geomCurv_nonneg P _ _ _)]
  rw [← heq]
  simpa only [zero_mul, sub_zero, one_mul, T, tangentDeriv, v] using hcur₀

private lemma hillas_algebra (P : PhysParams) {E R L Λ : ℝ}
    (hE : 0 < E) (hR : 0 < R) (hL : 0 < L) (hΛ : 1 < Λ) :
    |P.q| * E / (P.m * P.c ^ 2) * L -
      (2 / 3 : ℝ) * P.r_q * (Λ * gamma_curv P E R ^ 4) *
        ((max (L - 2 * R) 0) ^ 2 / (L * R ^ 2)) ≤
      Delta_lin P E R * hillasFactor Λ := by
  have hm := P.hm
  have hc := P.hc
  have hr := P.r_q_pos
  have hq := P.q_abs_pos
  let A := |P.q| * E / (P.m * P.c ^ 2)
  have hA : 0 < A := by unfold A; positivity
  calc
    _ = A * (L - Λ * (max (L - 2 * R) 0) ^ 2 / L) := by
      rw [P.γ_curv_pow_four_eq_calE hE.le hR.le]
      unfold A
      field_simp
    _ ≤ A * (2 * R * hillasFactor Λ) :=
      mul_le_mul_of_nonneg_left (hillas_length_opt hΛ hR hL.le) hA.le
    _ = _ := by
      unfold A Delta_lin
      ring

private lemma model3_ceiling (P : PhysParams)
    {R E₀ t₀ t₁ : ℝ} (hR : 0 < R) (hE₀ : 0 < E₀)
    {E B : Vec3 → ℝ → Vec3} {x p : ℝ → Vec3}
    (hsol : IsModel3Solution P E B t₀ t₁ x p)
    (hball : ∀ t ∈ Set.Icc t₀ t₁, ‖x t‖ ≤ R)
    (hE : ∀ t ∈ Set.Icc t₀ t₁, ‖E (x t) t‖ ≤ E₀)
    {f : ℝ → ℝ} (hf : ScalingGood f)
    (hloss : ∀ t ∈ Set.Icc t₀ t₁, 0 < betaMag P (p t) →
      (2 / 3 : ℝ) * P.r_q * f (lorentzGamma P (p t)) *
        geomCurv P (E (x t) t) (B (x t) t) (p t) ^ 2 * ‖vVec P (p t)‖ ≤
          qedLoss P (E (x t) t) (B (x t) t) (p t)) :
    ∀ t ∈ Set.Icc t₀ t₁, lorentzGamma P (p t) ≤
      hillasCeiling f (lorentzGamma P (p t₀)) (gamma_curv P E₀ R) (Delta_lin P E₀ R) := by
  intro t ht
  let γ := fun s => lorentzGamma P (p s)
  let G := gamma_curv P E₀ R
  let A := |P.q| * E₀ / (P.m * P.c ^ 2)
  let K := fun s => geomCurv P (E (x s) s) (B (x s) s) (p s)
  let v := fun s => ‖vVec P (p s)‖
  have hG : 0 < G := P.gamma_curv_pos hE₀ hR
  have hD := P.Delta_lin_pos hE₀ hR
  have hr := P.r_q_pos
  have hcγ : ContinuousOn γ (Set.Icc t₀ t₁) :=
    fun s hs => (model3_gamma_deriv P hsol hs).continuousWithinAt
  unfold hillasCeiling
  apply le_csInf
  · exact Set.Nonempty.image _ ⟨2, by norm_num⟩
  · rintro _ ⟨Λ, hΛ, rfl⟩
    have hΛ' : 1 < Λ := hΛ
    have hΛ₀ := zero_lt_one.trans hΛ'
    let Y := Λ * G ^ 4
    let u := max (γ t₀) (invOnIci f Y)
    let C := (2 / 3 : ℝ) * P.r_q * Y
    have hY : 0 < Y := by unfold Y; positivity
    have hC : 0 < C := by unfold C; positivity
    have hu : 1 < u :=
      lt_of_lt_of_le (scaling_inv_gt hf hY) (le_max_right _ _)
    change γ t ≤ u + Delta_lin P E₀ R * hillasFactor Λ
    by_cases htu : γ t ≤ u
    · exact htu.trans (le_add_of_nonneg_right (mul_pos hD (hillasFactor_pos hΛ')).le)
    have hut : u < γ t := lt_of_not_ge htu
    obtain ⟨s, hs, hst, hsu, hγu⟩ := last_crossing ht.1
      (hcγ.mono (Set.Icc_subset_Icc le_rfl ht.2))
      (show γ t₀ ≤ u from le_max_left _ _) hut
    have hsub : Set.Icc s t ⊆ Set.Icc t₀ t₁ := Set.Icc_subset_Icc hs ht.2
    have hβ : ∀ r ∈ Set.Icc s t, 0 < betaMag P (p r) := by
      intro r hr'
      exact (betaMag_pos_iff P (p r)).2 (hu.trans_le (hγu r hr'))
    obtain ⟨hL, hcK, hK⟩ := curvature_integral P hsol hR hst hs ht.2 hball hβ
    let L := ∫ r in s..t, v r
    let J := ∫ r in s..t, K r ^ 2 * v r
    have hv : ContinuousOn v (Set.Icc s t) := (speed_continuous P hsol).mono hsub
    obtain ⟨hcD, heD⟩ := gamma_balance_integral P hsol hst hs ht.2
    have hInt₁ : IntervalIntegrable (fun r => A * v r) volume s t :=
      (continuousOn_const.mul hv).intervalIntegrable_of_Icc hst.le
    have hInt₂ : IntervalIntegrable (fun r => C * (K r ^ 2 * v r)) volume s t :=
      (continuousOn_const.mul ((hcK.pow 2).mul hv)).intervalIntegrable_of_Icc hst.le
    have hdiff : γ t - γ s ≤ A * L - C * J := by
      change lorentzGamma P (p t) - lorentzGamma P (p s) ≤ _
      rw [← heD]
      have hh : (∫ r in s..t, A * v r - C * (K r ^ 2 * v r)) = A * L - C * J := by
        rw [intervalIntegral.integral_sub hInt₁ hInt₂,
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
      rw [← hh]
      apply intervalIntegral.integral_mono_on hst.le
        (hcD.intervalIntegrable_of_Icc hst.le) (hInt₁.sub hInt₂)
      intro r hr'
      apply sub_le_sub (drive_upper P _ _ (hE r (hsub hr')))
      have hiy := scaling_inv hf hY.le
      have hfy : Y ≤ f (γ r) := by
        rw [← hiy.1]
        exact hf.2.1.monotoneOn hiy.2 (one_le_lorentzGamma P (p r))
          ((le_max_right _ _).trans (hγu r hr'))
      calc
        C * (K r ^ 2 * v r) =
            (2 / 3 : ℝ) * P.r_q * Y * K r ^ 2 * v r := by unfold C; ring
        _ ≤ (2 / 3 : ℝ) * P.r_q * f (γ r) * K r ^ 2 * v r := by
          apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
          apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
          exact mul_le_mul_of_nonneg_left hfy (by positivity)
        _ ≤ _ := hloss r (hsub hr') (hβ r hr')
    have hfinal : γ t - γ s ≤ Delta_lin P E₀ R * hillasFactor Λ := by
      calc
        _ ≤ A * L - C * J := hdiff
        _ ≤ A * L - C * ((max (L - 2 * R) 0) ^ 2 / (L * R ^ 2)) :=
          sub_le_sub_left (mul_le_mul_of_nonneg_left hK hC.le) _
        _ ≤ _ := hillas_algebra P hE₀ hR hL hΛ'
    rw [hsu] at hfinal
    linarith

private lemma phiB_star_identity {a G : ℝ} (ha : 0 < a) (hG : 0 < G) :
    let S := (G ^ 4 * a ^ ((4 : ℝ) / 3) / c_Q) ^ ((3 : ℝ) / 8)
    0 < S ∧ S ^ ((8 : ℝ) / 3) = G ^ 4 * a ^ ((4 : ℝ) / 3) / c_Q := by
  have hQ := cq_pos
  have hb : 0 < G ^ 4 * a ^ ((4 : ℝ) / 3) / c_Q := by positivity
  dsimp only
  constructor
  · positivity
  · rw [← Real.rpow_mul hb.le]
    norm_num

private lemma phiB_test_identity {a G S k : ℝ}
    (ha : 0 < a) (hG : 0 < G) (hS : 0 < S) (hk : 0 < k)
    (hks : 1 < k * S)
    (he : S ^ ((8 : ℝ) / 3) = G ^ 4 * a ^ ((4 : ℝ) / 3) / c_Q) :
    PhiHat_QED a (k * S) / G ^ 4 =
      speedSq (k * S) ^ ((5 : ℝ) / 2) *
        (k ^ ((8 : ℝ) / 3) * (gauntPsi (k * (a * S)) / c_Q)) := by
  have hQ := cq_pos
  have hap : 0 < a ^ ((4 : ℝ) / 3) := by positivity
  rw [phiB_shape ha hks, Real.mul_rpow hk.le hS.le, he,
    show a * (k * S) = k * (a * S) by ring]
  field_simp

private lemma phiB_star_limit {ι : Type*} {l : Filter ι}
    {a G S : ι → ℝ}
    (ha : ∀ i, 0 < a i) (hG : ∀ i, 0 < G i) (hS : ∀ i, 0 < S i)
    (he : ∀ i, S i ^ ((8 : ℝ) / 3) =
      G i ^ 4 * a i ^ ((4 : ℝ) / 3) / c_Q)
    (ht : Tendsto S l atTop) (hat : Tendsto (fun i => a i * S i) l atTop) :
    Tendsto (fun i => invOnIci (PhiHat_QED (a i)) (G i ^ 4) / S i) l (𝓝 1) := by
  let y := fun i => invOnIci (PhiHat_QED (a i)) (G i ^ 4)
  have hdata : ∀ᶠ i in l, 0 < S i ∧ 0 < G i ^ 4 ∧ 1 ≤ y i ∧ 0 ≤ y i ∧
      PhiHat_QED (a i) (y i) = G i ^ 4 ∧
      StrictMonoOn (PhiHat_QED (a i)) (Set.Ici 1) := by
    apply Eventually.of_forall
    intro i
    have hG' := pow_pos (hG i) 4
    have hf := phiB_good (ha i)
    obtain ⟨h₁, h₂⟩ := scaling_inv hf hG'.le
    exact ⟨hS i, hG', h₂, zero_le_one.trans h₂, h₁, hf.2.1⟩
  have htst : ∀ k : ℝ, 0 < k →
      (∀ᶠ i in l, 1 ≤ (0 : ℝ) + k * S i) ∧
      Tendsto (fun i => PhiHat_QED (a i) (0 + k * S i) / G i ^ 4)
        l (𝓝 (k ^ ((8 : ℝ) / 3))) := by
    intro k hk
    have hkt := top_const_mul hk ht
    have hkat := top_const_mul hk hat
    have hevent := hkt.eventually (eventually_gt_atTop 1)
    constructor
    · filter_upwards [hevent] with i hi
      simpa using hi.le
    · have hw := speedSq_limit hkt
      have hw' : Tendsto (fun i => speedSq (k * S i) ^ ((5 : ℝ) / 2)) l (𝓝 1) := by
        simpa using hw.rpow_const (p := (5 : ℝ) / 2) (Or.inl one_ne_zero)
      have hp : Tendsto (fun i => gauntPsi (k * (a i * S i)) / c_Q) l (𝓝 1) := by
        have h := (psi_top.comp hkat).div_const c_Q
        simpa [Function.comp_def, cq_pos.ne'] using h
      have hh := hw'.mul (hp.const_mul (k ^ ((8 : ℝ) / 3)))
      simp only [one_mul, mul_one] at hh
      apply hh.congr'
      filter_upwards [hevent] with i hi
      rw [zero_add]
      exact (phiB_test_identity (ha i) (hG i) (hS i) hk hi (he i)).symm
  have h := ratio_limit (f := fun i => PhiHat_QED (a i))
    (b := fun _ => 0) (s := S) (y := y) (a := fun i => G i ^ 4)
    (p := (8 : ℝ) / 3) (by norm_num) hdata htst
  simpa [y] using h

private lemma phiB_high_uniform (ε : ℝ) (hε : 0 < ε) :
    ∃ M : ℝ, 0 < M ∧
      ∀ (P : PhysParams) (E₀ B₀ R : ℝ), 0 < E₀ → 0 ≤ B₀ → 0 < R →
        let a_B := (E₀ + P.c * B₀) / P.E_S
        let γ_B := gamma_B_star P E₀ B₀ R
        M < γ_B → M < a_B * γ_B →
        |invOnIci (PhiHat_QED a_B) ((gamma_curv P E₀ R) ^ 4) / γ_B - 1| ≤ ε := by
  dsimp only
  by_contra! h
  have hex : ∀ n : ℝ, ∃ P : PhysParams, ∃ E B R : ℝ,
      0 < E ∧ 0 ≤ B ∧ 0 < R ∧
      max 1 n < gamma_B_star P E B R ∧
      max 1 n < (E + P.c * B) / P.E_S * gamma_B_star P E B R ∧
      ε < |invOnIci (PhiHat_QED ((E + P.c * B) / P.E_S))
        (gamma_curv P E R ^ 4) / gamma_B_star P E B R - 1| := by
    intro n
    exact h (max 1 n) (zero_lt_one.trans_le (le_max_left _ _))
  choose P E B R H using hex
  let a := fun n => (E n + (P n).c * B n) / (P n).E_S
  let G := fun n => gamma_curv (P n) (E n) (R n)
  let S := fun n => gamma_B_star (P n) (E n) (B n) (R n)
  have ha : ∀ n, 0 < a n := by
    intro n
    have hc := (P n).hc
    have hs := (P n).E_S_pos
    have hE := (H n).1
    have hB := (H n).2.1
    unfold a
    positivity
  have hG : ∀ n, 0 < G n :=
    fun n => (P n).gamma_curv_pos (H n).1 (H n).2.2.1
  have hS : ∀ n, 0 < S n :=
    fun n => (phiB_star_identity (ha n) (hG n)).1
  have he : ∀ n, S n ^ ((8 : ℝ) / 3) =
      G n ^ 4 * a n ^ ((4 : ℝ) / 3) / c_Q :=
    fun n => (phiB_star_identity (ha n) (hG n)).2
  have ht : Tendsto S atTop atTop := by
    apply tendsto_atTop.2
    intro b
    filter_upwards [eventually_ge_atTop b] with n hn
    exact (hn.trans (le_max_right _ _)).trans (H n).2.2.2.1.le
  have hat : Tendsto (fun n => a n * S n) atTop atTop := by
    apply tendsto_atTop.2
    intro b
    filter_upwards [eventually_ge_atTop b] with n hn
    exact (hn.trans (le_max_right _ _)).trans (H n).2.2.2.2.1.le
  have hlim := phiB_star_limit ha hG hS he ht hat
  obtain ⟨n, hn⟩ := (hlim.eventually (Metric.ball_mem_nhds _ hε)).exists
  rw [Real.dist_eq] at hn
  exact (H n).2.2.2.2.2.not_ge hn.le

theorem theorem_5b_iii_qed_bounded_B_proof :
    (∀ {a_B : ℝ}, 0 < a_B →
      StrictMonoOn (PhiHat_QED a_B) (Set.Ici 1) ∧
      Set.BijOn (PhiHat_QED a_B) (Set.Ici 1) (Set.Ici 0)) ∧
    (∀ (P : PhysParams) {R E₀ B₀ t₀ t₁ : ℝ}, 0 < R → 0 < E₀ → 0 ≤ B₀ →
      ∀ {E B : Vec3 → ℝ → Vec3} {x p : ℝ → Vec3},
      IsModel3Solution P E B t₀ t₁ x p →
      (∀ t ∈ Set.Icc t₀ t₁, ‖x t‖ ≤ R) →
      (∀ t ∈ Set.Icc t₀ t₁, ‖E (x t) t‖ ≤ E₀) →
      (∀ t ∈ Set.Icc t₀ t₁, ‖B (x t) t‖ ≤ B₀) →
      let a_B := (E₀ + P.c * B₀) / P.E_S
      ∀ t ∈ Set.Icc t₀ t₁,
        lorentzGamma P (p t) ≤
          hillasCeiling (PhiHat_QED a_B) (lorentzGamma P (p t₀)) (gamma_curv P E₀ R) (Delta_lin P E₀ R)) ∧
    (∀ ε : ℝ, 0 < ε → ∃ M : ℝ, 0 < M ∧
      ∀ (P : PhysParams) (E₀ B₀ R : ℝ), 0 < E₀ → 0 ≤ B₀ → 0 < R →
        let a_B := (E₀ + P.c * B₀) / P.E_S
        let γ_B := gamma_B_star P E₀ B₀ R
        M < γ_B → M < a_B * γ_B →
        |invOnIci (PhiHat_QED a_B) ((gamma_curv P E₀ R) ^ 4) / γ_B - 1| ≤ ε) ∧
    (∀ y : ℝ, 0 ≤ y →
      Tendsto (fun a_B : ℝ => invOnIci (PhiHat_QED a_B) y) (𝓝[>] 0) (𝓝 (invOnIci PhiHat y))) := by
  refine ⟨fun {a} ha => scaling_bij (phiB_good ha), ?_, phiB_high_uniform,
    fun _ hy => phiB_inverse_zero hy⟩
  intro P R E₀ B₀ t₀ t₁ hR hE₀ hB₀ E B x p hsol hball hE hB
  have ha : 0 < (E₀ + P.c * B₀) / P.E_S :=
    div_pos (add_pos_of_pos_of_nonneg hE₀ (mul_nonneg P.hc.le hB₀)) P.E_S_pos
  apply model3_ceiling P hR hE₀ hsol hball hE (phiB_good ha)
  intro t ht hβ
  exact loss_lower P _ _ _ hβ
    (bounded_field_comp P _ _ _ (hE t ht) (hB t ht) hβ)

theorem theorem_5b_iv_qed_bounded_curvature_proof :
    (∀ {lambda_C κ_max : ℝ}, 0 < lambda_C → 0 ≤ κ_max →
      StrictMonoOn (PhiHat_kappa lambda_C κ_max) (Set.Ici 1) ∧
      Set.BijOn (PhiHat_kappa lambda_C κ_max) (Set.Ici 1) (Set.Ici 0)) ∧
    (∀ (lambda_C γ : ℝ), 0 < lambda_C → 1 ≤ γ → PhiHat_kappa lambda_C 0 γ = PhiHat γ) ∧
    (∀ (P : PhysParams) {R E₀ κ_max t₀ t₁ : ℝ}, 0 < R → 0 < E₀ → 0 ≤ κ_max →
      ∀ {E B : Vec3 → ℝ → Vec3} {x p : ℝ → Vec3},
      IsModel3Solution P E B t₀ t₁ x p →
      (∀ t ∈ Set.Icc t₀ t₁, ‖x t‖ ≤ R) →
      (∀ t ∈ Set.Icc t₀ t₁, ‖E (x t) t‖ ≤ E₀) →
      (∀ t ∈ Set.Icc t₀ t₁, ∀ a : Vec3, 0 < ‖vVec P (p t)‖ →
        HasDerivWithinAt (fun s => ‖vVec P (p s)‖⁻¹ • vVec P (p s)) a (Set.Icc t₀ t₁) t →
        ‖a‖ / ‖vVec P (p t)‖ ≤ κ_max) →
      ∀ t ∈ Set.Icc t₀ t₁,
        lorentzGamma P (p t) ≤
          hillasCeiling (PhiHat_kappa P.lambda_C κ_max)
            (lorentzGamma P (p t₀)) (gamma_curv P E₀ R) (Delta_lin P E₀ R)) := by
  refine ⟨fun {l k} hl hk => scaling_bij (phiK_good hl hk),
    fun l γ _ _ => phiK_zero l γ, ?_⟩
  intro P R E₀ κ_max t₀ t₁ hR hE₀ hκ E B x p hsol hball hE hcurv
  apply model3_ceiling P hR hE₀ hsol hball hE (phiK_good P.lambda_C_pos hκ)
  intro t ht hβ
  obtain ⟨a, hv, hd, he⟩ := geomCurv_witness P hsol ht hβ
  have hk : geomCurv P (E (x t) t) (B (x t) t) (p t) ≤ κ_max :=
    he.ge.trans (hcurv t ht a hv hd)
  exact loss_lower P _ _ _ hβ (bounded_curv_comp P _ _ _ hβ hk)

end RadiationReaction
