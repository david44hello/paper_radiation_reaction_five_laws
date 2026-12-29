-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import RadiationReaction.Defs

open scoped ContDiff RealInnerProductSpace
open Filter Topology MeasureTheory

@[expose] public section

namespace RadiationReaction

/-!
# Analytic Properties of Modified Bessel Function $K_\nu$ and Shifted Beta Integrals

All properties are proved directly from the Watson integral representation
`besselK ν x = ∫ t in Set.Ioi 0, Real.exp (-x * Real.cosh t) * Real.cosh (ν * t)`
and Mathlib's Gamma/Beta integral (`Complex.Gamma_mul_Gamma_eq_betaIntegral`),
with zero custom axioms.
-/

/-! ### Elementary Hyperbolic and Exponential Helper Lemmas -/

private lemma one_le_cosh_real (t : ℝ) : 1 ≤ Real.cosh t := by
  rw [Real.cosh_eq]
  linarith [Real.add_one_le_exp t, Real.add_one_le_exp (-t)]

private lemma exp_div_two_le_cosh (t : ℝ) : Real.exp t / 2 ≤ Real.cosh t := by
  rw [Real.cosh_eq]
  linarith [Real.exp_pos (-t)]

private lemma cosh_mul_le_exp_abs (ν t : ℝ) (ht : 0 ≤ t) :
    Real.cosh (ν * t) ≤ Real.exp (|ν| * t) := by
  rw [Real.cosh_eq]
  have h1 : Real.exp (ν * t) ≤ Real.exp (|ν| * t) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_abs_self ν) ht)
  have h2 : Real.exp (-(ν * t)) ≤ Real.exp (|ν| * t) := by
    have : -(ν * t) = (-ν) * t := by ring
    rw [this]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_abs ν) ht)
  linarith

private lemma abs_sinh_mul_le_exp_abs (ν t : ℝ) (ht : 0 ≤ t) :
    |Real.sinh (ν * t)| ≤ Real.exp (|ν| * t) := by
  rw [Real.sinh_eq, abs_le]
  have h1 : Real.exp (ν * t) ≤ Real.exp (|ν| * t) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_abs_self ν) ht)
  have h2 : Real.exp (-(ν * t)) ≤ Real.exp (|ν| * t) := by
    have : -(ν * t) = (-ν) * t := by ring
    rw [this]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_abs ν) ht)
  have h3 := Real.exp_pos (ν * t)
  have h4 := Real.exp_pos (-(ν * t))
  constructor <;> linarith

private lemma cosh_mul_cosh (ν t : ℝ) :
    Real.cosh t * Real.cosh (ν * t) =
      (Real.cosh ((ν + 1) * t) + Real.cosh ((ν - 1) * t)) / 2 := by
  rw [Real.cosh_eq, Real.cosh_eq, Real.cosh_eq, Real.cosh_eq]
  have h1 : Real.exp ((ν + 1) * t) = Real.exp (ν * t) * Real.exp t := by
    rw [← Real.exp_add]; congr 1; ring
  have h2 : Real.exp (-((ν + 1) * t)) = Real.exp (-(ν * t)) * Real.exp (-t) := by
    rw [← Real.exp_add]; congr 1; ring
  have h3 : Real.exp ((ν - 1) * t) = Real.exp (ν * t) * Real.exp (-t) := by
    rw [← Real.exp_add]; congr 1; ring
  have h4 : Real.exp (-((ν - 1) * t)) = Real.exp (-(ν * t)) * Real.exp t := by
    rw [← Real.exp_add]; congr 1; ring
  rw [h1, h2, h3, h4]
  ring

private lemma cosh_sub_cosh (ν t : ℝ) :
    Real.cosh ((ν + 1) * t) - Real.cosh ((ν - 1) * t) =
      2 * Real.sinh t * Real.sinh (ν * t) := by
  rw [Real.cosh_eq, Real.cosh_eq, Real.sinh_eq, Real.sinh_eq]
  have h1 : Real.exp ((ν + 1) * t) = Real.exp (ν * t) * Real.exp t := by
    rw [← Real.exp_add]; congr 1; ring
  have h2 : Real.exp (-((ν + 1) * t)) = Real.exp (-(ν * t)) * Real.exp (-t) := by
    rw [← Real.exp_add]; congr 1; ring
  have h3 : Real.exp ((ν - 1) * t) = Real.exp (ν * t) * Real.exp (-t) := by
    rw [← Real.exp_add]; congr 1; ring
  have h4 : Real.exp (-((ν - 1) * t)) = Real.exp (-(ν * t)) * Real.exp t := by
    rw [← Real.exp_add]; congr 1; ring
  rw [h1, h2, h3, h4]
  ring

private lemma exp_neg_mul_cosh_mul_exp_bound {x M : ℝ} (hx : 0 < x) (hM : 0 ≤ M) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, Real.exp (-x * Real.cosh t) * Real.exp (M * t) ≤ C * Real.exp (-t) := by
  set a : ℝ := x / 2
  set b : ℝ := M + 1
  have ha : 0 < a := by positivity
  have hb : 0 < b := by positivity
  refine ⟨Real.exp (b * (Real.log (b / a) - 1)), Real.exp_pos _, fun t => ?_⟩
  rw [← Real.exp_add, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hcosh : a * Real.exp t ≤ x * Real.cosh t := by
    have := mul_le_mul_of_nonneg_left (exp_div_two_le_cosh t) hx.le
    have heq : x * (Real.exp t / 2) = a * Real.exp t := by dsimp [a]; ring
    linarith
  have hexp : b * (t - Real.log (b / a) + 1) ≤ a * Real.exp t := by
    have h1 := Real.add_one_le_exp (t - Real.log (b / a))
    have h2 : b * Real.exp (t - Real.log (b / a)) = a * Real.exp t := by
      rw [Real.exp_sub, Real.exp_log (div_pos hb ha)]
      field_simp [ha.ne', hb.ne']
    calc b * (t - Real.log (b / a) + 1)
        ≤ b * Real.exp (t - Real.log (b / a)) := mul_le_mul_of_nonneg_left h1 hb.le
      _ = a * Real.exp t := h2
  have hexpand : b * (t - Real.log (b / a) + 1) = (M + 1) * t - b * (Real.log (b / a) - 1) := by
    dsimp [b]; ring
  linarith

private lemma tendsto_exp_neg_const_mul_atTop {c : ℝ} (hc : 0 < c) :
    Tendsto (fun t : ℝ => Real.exp (-(c * t))) atTop (𝓝 0) :=
  Real.tendsto_exp_atBot.comp (Filter.tendsto_neg_atTop_atBot.comp (tendsto_id.const_mul_atTop hc))

private lemma gamma_integrand_integrable {ν : ℝ} (hν : 0 < ν) :
    IntegrableOn (fun u : ℝ => Real.exp (-u) * u ^ (ν - 1)) (Set.Ioi 0) := by
  have hmeas : ContinuousOn (fun u : ℝ => Real.exp (-u) * u ^ (ν - 1)) (Set.Ioi 0) :=
    (Real.continuous_exp.comp continuous_neg).continuousOn.mul
      (continuousOn_id.rpow_const fun u hu => Or.inl hu.ne')
  have hIoc : IntegrableOn (fun u : ℝ => Real.exp (-u) * u ^ (ν - 1)) (Set.Ioc 0 1) := by
    have hrpow : IntegrableOn (fun u : ℝ => u ^ (ν - 1)) (Set.Ioc 0 1) :=
      (intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < ν - 1)).1
    have hsub : Set.Ioc (0 : ℝ) 1 ⊆ Set.Ioi 0 := fun _ h => h.1
    refine hrpow.mono' ((hmeas.mono hsub).aestronglyMeasurable measurableSet_Ioc) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    have hu0 : 0 < u := hu.1
    have hnonneg : 0 ≤ Real.exp (-u) * u ^ (ν - 1) :=
      mul_nonneg (Real.exp_pos _).le (Real.rpow_pos_of_pos hu0 _).le
    rw [Real.norm_of_nonneg hnonneg]
    have hexp1 : Real.exp (-u) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    calc Real.exp (-u) * u ^ (ν - 1)
        ≤ 1 * u ^ (ν - 1) := mul_le_mul_of_nonneg_right hexp1 (Real.rpow_pos_of_pos hu0 _).le
      _ = u ^ (ν - 1) := one_mul _
  have hIoi : IntegrableOn (fun u : ℝ => Real.exp (-u) * u ^ (ν - 1)) (Set.Ioi 1) := by
    set k : ℝ := max (ν - 1) 0
    have hk0 : 0 ≤ k := le_max_right _ _
    have hk1 : ν - 1 ≤ k := le_max_left _ _
    set m : ℝ := 2 * (k + 1)
    have hm : 0 < m := by positivity
    set C : ℝ := Real.exp (k * Real.log m)
    have hdom : IntegrableOn (fun u : ℝ => C * Real.exp (-(1 / 2 : ℝ) * u)) (Set.Ioi 1) :=
      (integrableOn_exp_mul_Ioi (by norm_num : (-(1 / 2 : ℝ)) < 0) 1).const_mul C
    refine hdom.mono' (hmeas.mono (fun u hu => lt_trans zero_lt_one hu) |>.aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have hu1 : 1 ≤ u := le_of_lt hu
    have hu0 : 0 < u := lt_trans zero_lt_one hu
    have hnonneg : 0 ≤ Real.exp (-u) * u ^ (ν - 1) :=
      mul_nonneg (Real.exp_pos _).le (Real.rpow_pos_of_pos hu0 _).le
    rw [Real.norm_of_nonneg hnonneg]
    have hpow : u ^ (ν - 1) ≤ u ^ k := Real.rpow_le_rpow_of_exponent_le hu1 hk1
    have hlog : Real.log u ≤ u / m + Real.log m := by
      have h1 := Real.log_le_sub_one_of_pos (div_pos hu0 hm)
      rw [Real.log_div hu0.ne' hm.ne'] at h1
      linarith
    have hklog : k * Real.log u ≤ (1 / 2 : ℝ) * u + k * Real.log m := by
      have h1 := mul_le_mul_of_nonneg_left hlog hk0
      have hkm : k / m ≤ 1 / 2 := by
        dsimp [m]
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        linarith
      have h2 : k * (u / m) = (k / m) * u := by ring
      have h3 : (k / m) * u ≤ (1 / 2) * u := mul_le_mul_of_nonneg_right hkm hu0.le
      linarith
    calc Real.exp (-u) * u ^ (ν - 1)
        ≤ Real.exp (-u) * u ^ k := mul_le_mul_of_nonneg_left hpow (Real.exp_pos _).le
      _ = Real.exp (-u + k * Real.log u) := by
            rw [Real.rpow_def_of_pos hu0, mul_comm (Real.log u) k, ← Real.exp_add]
      _ ≤ Real.exp (k * Real.log m + -(1 / 2 : ℝ) * u) := by
            apply Real.exp_le_exp.mpr; linarith
      _ = C * Real.exp (-(1 / 2 : ℝ) * u) := by rw [Real.exp_add]
  rw [← Set.Ioc_union_Ioi_eq_Ioi (zero_le_one : (0 : ℝ) ≤ 1)]
  exact hIoc.union hIoi

/-- The defining integrand of `besselK ν x` is integrable on `(0, ∞)` for every `x > 0`. -/
theorem besselK_integrable (ν : ℝ) {x : ℝ} (hx : 0 < x) :
    IntegrableOn (fun t : ℝ => Real.exp (-x * Real.cosh t) * Real.cosh (ν * t)) (Set.Ioi 0) := by
  obtain ⟨C, _, hC⟩ := exp_neg_mul_cosh_mul_exp_bound hx (abs_nonneg ν)
  have hdom : IntegrableOn (fun t : ℝ => C * Real.exp ((-1 : ℝ) * t)) (Set.Ioi 0) :=
    (integrableOn_exp_mul_Ioi (by norm_num : (-1 : ℝ) < 0) 0).const_mul C
  have hcont : Continuous (fun t : ℝ => Real.exp (-x * Real.cosh t) * Real.cosh (ν * t)) :=
    (Real.continuous_exp.comp (continuous_const.mul Real.continuous_cosh)).mul
      (Real.continuous_cosh.comp (continuous_const.mul continuous_id))
  refine hdom.mono' hcont.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have hnonneg : 0 ≤ Real.exp (-x * Real.cosh t) * Real.cosh (ν * t) :=
    mul_nonneg (Real.exp_pos _).le (Real.cosh_pos _).le
  rw [Real.norm_of_nonneg hnonneg, neg_one_mul]
  calc Real.exp (-x * Real.cosh t) * Real.cosh (ν * t)
      ≤ Real.exp (-x * Real.cosh t) * Real.exp (|ν| * t) :=
        mul_le_mul_of_nonneg_left (cosh_mul_le_exp_abs ν t ht.le) (Real.exp_pos _).le
    _ ≤ C * Real.exp (-t) := hC t

/-- Strict positivity: `besselK ν x > 0` for all `ν : ℝ` and `x > 0`. -/
theorem besselK_pos (ν : ℝ) {x : ℝ} (hx : 0 < x) : 0 < besselK ν x := by
  unfold besselK
  set f : ℝ → ℝ := fun t => Real.exp (-x * Real.cosh t) * Real.cosh (ν * t)
  set c : ℝ := Real.exp (-x * Real.exp 1)
  have hc : 0 < c := Real.exp_pos _
  have h1 : c = ∫ _ in Set.Ioc (0 : ℝ) 1, c := by
    rw [← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),
      intervalIntegral.integral_const]
    simp
  have h2 : (∫ _ in Set.Ioc (0 : ℝ) 1, c) ≤ ∫ t in Set.Ioc (0 : ℝ) 1, f t := by
    refine setIntegral_mono_on (continuousOn_const.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)
      ((besselK_integrable ν hx).mono_set fun _ h => h.1) measurableSet_Ioc fun t ht => ?_
    have hcosh_le : Real.cosh t ≤ Real.exp 1 := by
      rw [Real.cosh_eq]
      have ha : Real.exp t ≤ Real.exp 1 := Real.exp_le_exp.mpr ht.2
      have hb : Real.exp (-t) ≤ Real.exp 1 := Real.exp_le_exp.mpr (by linarith [ht.1])
      linarith
    have hexp : Real.exp (-x * Real.exp 1) ≤ Real.exp (-x * Real.cosh t) := by
      apply Real.exp_le_exp.mpr
      nlinarith
    calc c = Real.exp (-x * Real.exp 1) * 1 := (mul_one _).symm
      _ ≤ Real.exp (-x * Real.cosh t) * Real.cosh (ν * t) :=
          mul_le_mul hexp (one_le_cosh_real (ν * t)) zero_le_one (Real.exp_pos _).le
  have h3 : (∫ t in Set.Ioc (0 : ℝ) 1, f t) ≤ ∫ t in Set.Ioi (0 : ℝ), f t := by
    refine setIntegral_mono_set (besselK_integrable ν hx) ?_
      (Filter.Eventually.of_forall fun _ h => h.1)
    exact Filter.Eventually.of_forall fun t => mul_nonneg (Real.exp_pos _).le (Real.cosh_pos _).le
  linarith

/-- Symmetry in order: `besselK (-ν) x = besselK ν x`. -/
theorem besselK_neg_order (ν x : ℝ) : besselK (-ν) x = besselK ν x := by
  unfold besselK
  congr 1
  ext t
  simp [Real.cosh_neg]

/-- Derivative formula (DLMF 10.29.1): `K'_ν(x) = -(K_{ν+1}(x) + K_{ν-1}(x)) / 2` for `x > 0`. -/
theorem besselK_hasDerivAt (ν : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (besselK ν) (-(besselK (ν + 1) x + besselK (ν - 1) x) / 2) x := by
  let F : ℝ → ℝ → ℝ := fun y t => Real.exp (-y * Real.cosh t) * Real.cosh (ν * t)
  let F' : ℝ → ℝ → ℝ := fun y t => -Real.cosh t * Real.exp (-y * Real.cosh t) * Real.cosh (ν * t)
  let bound : ℝ → ℝ := fun t =>
    (1 / 2 : ℝ) * (Real.exp (-(x / 2) * Real.cosh t) * Real.cosh ((ν + 1) * t) +
      Real.exp (-(x / 2) * Real.cosh t) * Real.cosh ((ν - 1) * t))
  have h_main :
      Integrable (F' x) (volume.restrict (Set.Ioi (0 : ℝ))) ∧
        HasDerivAt (fun y => ∫ t in Set.Ioi (0 : ℝ), F y t)
          (∫ t in Set.Ioi (0 : ℝ), F' x t) x := by
    refine hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := F) (F' := F') (s := Metric.ball x (x / 2)) (bound := bound)
      (Metric.ball_mem_nhds x (by positivity)) ?_ ?_ ?_ ?_ ?_ ?_
    · refine Filter.Eventually.of_forall fun y => ?_
      exact ((Real.continuous_exp.comp (continuous_const.mul Real.continuous_cosh)).mul
        (Real.continuous_cosh.comp (continuous_const.mul continuous_id))).aestronglyMeasurable
    · exact besselK_integrable ν hx
    · exact (((Real.continuous_cosh.neg).mul
        (Real.continuous_exp.comp (continuous_const.mul Real.continuous_cosh))).mul
        (Real.continuous_cosh.comp (continuous_const.mul continuous_id))).aestronglyMeasurable
    · refine Filter.Eventually.of_forall fun t y hy => ?_
      have hy_gt : x / 2 < y := by
        rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hy
        linarith
      have hnorm : ‖F' y t‖ = Real.exp (-y * Real.cosh t) * (Real.cosh t * Real.cosh (ν * t)) := by
        rw [Real.norm_eq_abs]
        dsimp [F']
        have hpos : 0 ≤ Real.cosh t * Real.exp (-y * Real.cosh t) * Real.cosh (ν * t) :=
          mul_nonneg (mul_nonneg (Real.cosh_pos t).le (Real.exp_pos _).le) (Real.cosh_pos _).le
        rw [show -Real.cosh t * Real.exp (-y * Real.cosh t) * Real.cosh (ν * t) =
            -(Real.cosh t * Real.exp (-y * Real.cosh t) * Real.cosh (ν * t)) by ring,
          abs_neg, abs_of_nonneg hpos]
        ring
      rw [hnorm, cosh_mul_cosh ν t]
      have hexp : Real.exp (-y * Real.cosh t) ≤ Real.exp (-(x / 2) * Real.cosh t) := by
        apply Real.exp_le_exp.mpr
        nlinarith [Real.cosh_pos t]
      have hsum_nonneg : 0 ≤ (Real.cosh ((ν + 1) * t) + Real.cosh ((ν - 1) * t)) / 2 := by
        linarith [Real.cosh_pos ((ν + 1) * t), Real.cosh_pos ((ν - 1) * t)]
      calc Real.exp (-y * Real.cosh t) * ((Real.cosh ((ν + 1) * t) + Real.cosh ((ν - 1) * t)) / 2)
          ≤ Real.exp (-(x / 2) * Real.cosh t) *
              ((Real.cosh ((ν + 1) * t) + Real.cosh ((ν - 1) * t)) / 2) :=
            mul_le_mul_of_nonneg_right hexp hsum_nonneg
        _ = bound t := by dsimp [bound]; ring
    · exact ((besselK_integrable (ν + 1) (by positivity)).add
        (besselK_integrable (ν - 1) (by positivity))).const_mul (1 / 2)
    · refine Filter.Eventually.of_forall fun t y _ => ?_
      have hd1 : HasDerivAt (fun y : ℝ => -y * Real.cosh t) (-1 * Real.cosh t) y :=
        (hasDerivAt_id y).neg.mul_const (Real.cosh t)
      have hd2 : HasDerivAt (fun y : ℝ => Real.exp (-y * Real.cosh t) * Real.cosh (ν * t))
          (Real.exp (-y * Real.cosh t) * (-1 * Real.cosh t) * Real.cosh (ν * t)) y :=
        hd1.exp.mul_const (Real.cosh (ν * t))
      exact hd2.congr_deriv (by dsimp [F']; ring)
  refine h_main.2.congr_deriv ?_
  have hF'eq : F' x = fun t =>
      (-1 / 2 : ℝ) * (Real.exp (-x * Real.cosh t) * Real.cosh ((ν + 1) * t) +
        Real.exp (-x * Real.cosh t) * Real.cosh ((ν - 1) * t)) := by
    ext t
    dsimp [F']
    have h := cosh_mul_cosh ν t
    calc -Real.cosh t * Real.exp (-x * Real.cosh t) * Real.cosh (ν * t)
        = -Real.exp (-x * Real.cosh t) * (Real.cosh t * Real.cosh (ν * t)) := by ring
      _ = -Real.exp (-x * Real.cosh t) *
            ((Real.cosh ((ν + 1) * t) + Real.cosh ((ν - 1) * t)) / 2) := by rw [h]
      _ = (-1 / 2 : ℝ) * (Real.exp (-x * Real.cosh t) * Real.cosh ((ν + 1) * t) +
            Real.exp (-x * Real.cosh t) * Real.cosh ((ν - 1) * t)) := by ring
  rw [hF'eq, integral_const_mul,
    integral_add (besselK_integrable (ν + 1) hx) (besselK_integrable (ν - 1) hx)]
  unfold besselK
  ring

/-- Three-term recurrence (DLMF 10.29.1): `K_{ν+1}(x) - K_{ν-1}(x) = (2ν / x) K_ν(x)` for `x > 0`. -/
theorem besselK_recurrence (ν : ℝ) {x : ℝ} (hx : 0 < x) :
    besselK (ν + 1) x - besselK (ν - 1) x = (2 * ν / x) * besselK ν x := by
  let F : ℝ → ℝ := fun t => -(Real.exp (-x * Real.cosh t) / x) * Real.sinh (ν * t)
  let f1 : ℝ → ℝ := fun t => Real.exp (-x * Real.cosh t) * Real.cosh ((ν + 1) * t)
  let f2 : ℝ → ℝ := fun t => Real.exp (-x * Real.cosh t) * Real.cosh ((ν - 1) * t)
  let f0 : ℝ → ℝ := fun t => Real.exp (-x * Real.cosh t) * Real.cosh (ν * t)
  let F' : ℝ → ℝ := fun t => (1 / 2 : ℝ) * (f1 t - f2 t) - (ν / x) * f0 t
  have hF_deriv : ∀ t : ℝ, HasDerivAt F (F' t) t := fun t => by
    have hd1 : HasDerivAt (fun t : ℝ => -(Real.exp (-x * Real.cosh t) / x))
        (-(Real.exp (-x * Real.cosh t) * (-x * Real.sinh t) / x)) t :=
      (((Real.hasDerivAt_cosh t).const_mul (-x)).exp.div_const x).neg
    have hd2 : HasDerivAt (fun t : ℝ => Real.sinh (ν * t))
        (Real.cosh (ν * t) * (ν * 1)) t :=
      (Real.hasDerivAt_sinh (ν * t)).comp t ((hasDerivAt_id t).const_mul ν)
    refine (hd1.mul hd2).congr_deriv ?_
    dsimp [F', f1, f2, f0]
    have hsub : Real.cosh ((ν + 1) * t) - Real.cosh ((ν - 1) * t) =
        2 * Real.sinh t * Real.sinh (ν * t) := cosh_sub_cosh ν t
    have hdiff : Real.exp (-x * Real.cosh t) * Real.cosh ((ν + 1) * t) -
        Real.exp (-x * Real.cosh t) * Real.cosh ((ν - 1) * t) =
        Real.exp (-x * Real.cosh t) * (2 * Real.sinh t * Real.sinh (ν * t)) := by
      rw [← mul_sub, hsub]
    rw [hdiff]
    field_simp [hx.ne']
    ring
  have h1_int : IntegrableOn f1 (Set.Ioi 0) := besselK_integrable (ν + 1) hx
  have h2_int : IntegrableOn f2 (Set.Ioi 0) := besselK_integrable (ν - 1) hx
  have h0_int : IntegrableOn f0 (Set.Ioi 0) := besselK_integrable ν hx
  have h12_int : IntegrableOn (fun t => (1 / 2 : ℝ) * (f1 t - f2 t)) (Set.Ioi 0) :=
    (h1_int.sub h2_int).const_mul (1 / 2)
  have h0m_int : IntegrableOn (fun t => (ν / x) * f0 t) (Set.Ioi 0) :=
    h0_int.const_mul (ν / x)
  have hF'_int : IntegrableOn F' (Set.Ioi 0) := h12_int.sub h0m_int
  have hF_tendsto : Tendsto F atTop (𝓝 0) := by
    obtain ⟨C, _, hC⟩ := exp_neg_mul_cosh_mul_exp_bound hx (abs_nonneg ν)
    refine squeeze_zero_norm' (a := fun t => (C / x) * Real.exp (-(1 * t))) ?_ ?_
    · filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with t ht
      rw [Real.norm_eq_abs]
      dsimp [F]
      rw [abs_mul, abs_neg, abs_of_nonneg (div_nonneg (Real.exp_pos _).le hx.le), one_mul]
      calc (Real.exp (-x * Real.cosh t) / x) * |Real.sinh (ν * t)|
          ≤ (Real.exp (-x * Real.cosh t) / x) * Real.exp (|ν| * t) :=
            mul_le_mul_of_nonneg_left (abs_sinh_mul_le_exp_abs ν t ht)
              (div_nonneg (Real.exp_pos _).le hx.le)
        _ = (Real.exp (-x * Real.cosh t) * Real.exp (|ν| * t)) / x := by ring
        _ ≤ (C * Real.exp (-t)) / x := div_le_div_of_nonneg_right (hC t) hx.le
        _ = (C / x) * Real.exp (-t) := by ring
    · simpa using (tendsto_exp_neg_const_mul_atTop zero_lt_one).const_mul (C / x)
  have hFTC : ∫ t in Set.Ioi (0 : ℝ), F' t = 0 - F 0 :=
    MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto
      (hF_deriv 0).continuousAt.continuousWithinAt
      (fun t _ => hF_deriv t) hF'_int hF_tendsto
  have hF0 : F 0 = 0 := by simp [F]
  rw [hF0, sub_zero] at hFTC
  have hsplit : ∫ t in Set.Ioi (0 : ℝ), F' t =
      (1 / 2 : ℝ) * (besselK (ν + 1) x - besselK (ν - 1) x) - (ν / x) * besselK ν x := by
    dsimp [F']
    rw [integral_sub h12_int h0m_int, integral_const_mul, integral_const_mul,
      integral_sub h1_int h2_int]
    rfl
  rw [hsplit] at hFTC
  have hmul : (2 * ν / x) * besselK ν x = 2 * ((ν / x) * besselK ν x) := by ring
  linarith

/-- Exact derivative of `x^ν K_ν(x)` (DLMF 10.29.4): `d/dx (x^ν K_ν(x)) = -x^ν K_{ν-1}(x)`. -/
theorem besselK_mul_rpow_hasDerivAt (ν : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun y : ℝ => y ^ ν * besselK ν y) (-(x ^ ν * besselK (ν - 1) x)) x := by
  have h1 : HasDerivAt (fun y : ℝ => y ^ ν) (ν * x ^ (ν - 1)) x :=
    Real.hasDerivAt_rpow_const (Or.inl hx.ne')
  have h2 : HasDerivAt (besselK ν) (-(besselK (ν + 1) x + besselK (ν - 1) x) / 2) x :=
    besselK_hasDerivAt ν hx
  have hprod := h1.mul h2
  have hrec := besselK_recurrence ν hx
  refine hprod.congr_deriv ?_
  have hpow : x ^ (ν - 1) = x ^ ν / x := by
    rw [Real.rpow_sub hx, Real.rpow_one]
  rw [hpow]
  have hxne : x ≠ 0 := hx.ne'
  have hmul : ν * (x ^ ν / x) * besselK ν x = x ^ ν * ((2 * ν / x) * besselK ν x) / 2 := by
    field_simp [hxne]
  rw [hmul, ← hrec]
  ring

/-- `x ↦ x^ν K_ν(x)` is strictly decreasing on `(0, ∞)`. -/
theorem besselK_mul_rpow_strictAnti (ν : ℝ) :
    StrictAntiOn (fun x : ℝ => x ^ ν * besselK ν x) (Set.Ioi 0) := by
  refine strictAntiOn_of_deriv_neg (convex_Ioi 0) ?_ ?_
  · intro x hx
    exact (besselK_mul_rpow_hasDerivAt ν hx).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Ioi] at hx
    rw [(besselK_mul_rpow_hasDerivAt ν hx).deriv]
    exact neg_neg_of_pos (mul_pos (Real.rpow_pos_of_pos hx ν) (besselK_pos (ν - 1) hx))

/-- Exponential decay of `K_ν(x)` for `x ≥ 1`. -/
theorem besselK_exp_decay (ν : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 1 ≤ x → besselK ν x ≤ C * Real.exp (-x / 2) := by
  refine ⟨besselK ν (1 / 2), besselK_pos ν (by norm_num), fun x hx => ?_⟩
  rw [mul_comm]
  unfold besselK
  rw [← integral_const_mul]
  refine integral_mono (besselK_integrable ν (by linarith))
    ((besselK_integrable ν (by norm_num)).const_mul _) fun t => ?_
  have hcosh1 : 1 ≤ Real.cosh t := one_le_cosh_real t
  have hexp : Real.exp (-x * Real.cosh t) ≤
      Real.exp (-x / 2) * Real.exp (-(1 / 2 : ℝ) * Real.cosh t) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    nlinarith
  calc Real.exp (-x * Real.cosh t) * Real.cosh (ν * t)
      ≤ (Real.exp (-x / 2) * Real.exp (-(1 / 2 : ℝ) * Real.cosh t)) * Real.cosh (ν * t) :=
        mul_le_mul_of_nonneg_right hexp (Real.cosh_pos _).le
    _ = Real.exp (-x / 2) * (Real.exp (-(1 / 2 : ℝ) * Real.cosh t) * Real.cosh (ν * t)) := by ring

private lemma besselK_mul_rpow_eq_integral {ν x : ℝ} (hν : 0 < ν) (hx : 0 < x) :
    x ^ ν * besselK ν x =
      2 ^ (ν - 1) * ∫ u in Set.Ioi (0 : ℝ), Real.exp (-u - x ^ 2 / (4 * u)) * u ^ (ν - 1) := by
  let h : ℝ → ℝ := fun u => Real.exp (-u - x ^ 2 / (4 * u)) * u ^ (ν - 1)
  have hh_cont : ContinuousOn h (Set.Ioi 0) := by
    have h1 : ContinuousOn (fun u : ℝ => -u - x ^ 2 / (4 * u)) (Set.Ioi 0) :=
      continuousOn_id.neg.sub
        (continuousOn_const.div (continuousOn_const.mul continuousOn_id) fun u hu => by
          have hu0 : 0 < u := hu
          change 4 * u ≠ 0
          positivity)
    exact (Real.continuous_exp.comp_continuousOn h1).mul
      (continuousOn_id.rpow_const fun u hu => Or.inl hu.ne')
  have hh_int : IntegrableOn h (Set.Ioi 0) := by
    refine (gamma_integrand_integrable hν).mono'
      (hh_cont.aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have hu0 : 0 < u := hu
    have hnonneg : 0 ≤ h u := mul_nonneg (Real.exp_pos _).le (Real.rpow_pos_of_pos hu0 _).le
    rw [Real.norm_of_nonneg hnonneg]
    have hsub : -u - x ^ 2 / (4 * u) ≤ -u := by
      have : 0 ≤ x ^ 2 / (4 * u) := by positivity
      linarith
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hsub) (Real.rpow_pos_of_pos hu0 _).le
  have hsplit : (∫ u in Set.Ioi (0 : ℝ), h u) =
      (∫ u in Set.Ioo (0 : ℝ) (x / 2), h u) + (∫ u in Set.Ioi (x / 2), h u) := by
    have hc : (0 : ℝ) ≤ x / 2 := by positivity
    have hdisj : Disjoint (Set.Ioc (0 : ℝ) (x / 2)) (Set.Ioi (x / 2)) :=
      Set.disjoint_left.2 fun _ h1 h2 => not_lt_of_ge h1.2 h2
    have hsub1 : Set.Ioc (0 : ℝ) (x / 2) ⊆ Set.Ioi (0 : ℝ) := fun _ h => h.1
    have hsub2 : Set.Ioi (x / 2) ⊆ Set.Ioi (0 : ℝ) := fun _ h => lt_of_le_of_lt hc h
    rw [← Set.Ioc_union_Ioi_eq_Ioi hc,
      setIntegral_union hdisj measurableSet_Ioi (hh_int.mono_set hsub1) (hh_int.mono_set hsub2),
      MeasureTheory.integral_Ioc_eq_integral_Ioo]
  have h2ne : (2 : ℝ) ^ ν ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) ν).ne'
  -- Right piece: u = (x / 2) * exp(t) maps Ioi 0 onto Ioi (x / 2)
  have hright : 2 ^ (ν - 1) * (∫ u in Set.Ioi (x / 2), h u) =
      ∫ t in Set.Ioi (0 : ℝ), (1 / 2 : ℝ) * x ^ ν * Real.exp (-x * Real.cosh t) * Real.exp (ν * t) := by
    let g₁ : ℝ → ℝ := fun t => (x / 2) * Real.exp t
    have hg₁_img : g₁ '' Set.Ioi (0 : ℝ) = Set.Ioi (x / 2) := by
      ext u
      simp only [Set.mem_image, Set.mem_Ioi, g₁]
      constructor
      · rintro ⟨t, ht, rfl⟩
        have h1 : 1 < Real.exp t := Real.one_lt_exp_iff.mpr ht
        nlinarith
      · intro hu
        have hq : 1 < 2 * u / x := by
          rw [one_lt_div hx]; linarith
        refine ⟨Real.log (2 * u / x), Real.log_pos hq, ?_⟩
        rw [Real.exp_log (lt_trans zero_lt_one hq)]
        field_simp [hx.ne']
    have hg₁_inj : Set.InjOn g₁ (Set.Ioi 0) := fun t₁ _ t₂ _ heq =>
      Real.exp_injective (mul_left_cancel₀ (by positivity : x / 2 ≠ 0) heq)
    have hg₁' : ∀ t ∈ Set.Ioi (0 : ℝ), HasDerivWithinAt g₁ ((x / 2) * Real.exp t) (Set.Ioi 0) t :=
      fun t _ => ((Real.hasDerivAt_exp t).const_mul (x / 2)).hasDerivWithinAt
    rw [← hg₁_img, MeasureTheory.integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hg₁' hg₁_inj h,
      ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
    simp only [smul_eq_mul]
    set u : ℝ := (x / 2) * Real.exp t
    have hu : 0 < u := by positivity
    rw [abs_of_pos hu]
    have hexp_arg : -u - x ^ 2 / (4 * u) = -x * Real.cosh t := by
      dsimp [u]
      rw [Real.cosh_eq, Real.exp_neg]
      field_simp [hx.ne', (Real.exp_pos t).ne']
      ring
    have hpow : 2 ^ (ν - 1) * (u * u ^ (ν - 1)) = (1 / 2 : ℝ) * x ^ ν * Real.exp (ν * t) := by
      have hu1 : u * u ^ (ν - 1) = u ^ ν := by
        rw [Real.rpow_sub hu, Real.rpow_one]
        field_simp [hu.ne']
      rw [hu1]
      dsimp [u]
      rw [Real.mul_rpow (by positivity) (Real.exp_pos t).le,
        Real.div_rpow hx.le (by norm_num : (0 : ℝ) ≤ 2),
        Real.rpow_def_of_pos (Real.exp_pos t), Real.log_exp, mul_comm t ν,
        Real.rpow_sub (by norm_num : (0 : ℝ) < 2), Real.rpow_one]
      field_simp [h2ne]
    dsimp [h]
    rw [hexp_arg]
    calc 2 ^ (ν - 1) * (u * (Real.exp (-x * Real.cosh t) * u ^ (ν - 1)))
        = 2 ^ (ν - 1) * (u * u ^ (ν - 1)) * Real.exp (-x * Real.cosh t) := by ring
      _ = (1 / 2 : ℝ) * x ^ ν * Real.exp (ν * t) * Real.exp (-x * Real.cosh t) := by rw [hpow]
      _ = (1 / 2 : ℝ) * x ^ ν * Real.exp (-x * Real.cosh t) * Real.exp (ν * t) := by ring
  -- Left piece: u = (x / 2) * exp(-t) maps Ioi 0 onto Ioo 0 (x / 2)
  have hleft : 2 ^ (ν - 1) * (∫ u in Set.Ioo (0 : ℝ) (x / 2), h u) =
      ∫ t in Set.Ioi (0 : ℝ), (1 / 2 : ℝ) * x ^ ν * Real.exp (-x * Real.cosh t) * Real.exp (-(ν * t)) := by
    let g₂ : ℝ → ℝ := fun t => (x / 2) * Real.exp (-t)
    have hg₂_img : g₂ '' Set.Ioi (0 : ℝ) = Set.Ioo (0 : ℝ) (x / 2) := by
      ext u
      simp only [Set.mem_image, Set.mem_Ioi, Set.mem_Ioo, g₂]
      constructor
      · rintro ⟨t, ht, rfl⟩
        have h1 : Real.exp (-t) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
        exact ⟨by positivity, by nlinarith⟩
      · rintro ⟨hu0, hu1⟩
        have hq : 1 < x / (2 * u) := by
          rw [one_lt_div (by positivity)]; linarith
        refine ⟨Real.log (x / (2 * u)), Real.log_pos hq, ?_⟩
        rw [Real.exp_neg, Real.exp_log (lt_trans zero_lt_one hq)]
        field_simp [hx.ne', hu0.ne']
    have hg₂_inj : Set.InjOn g₂ (Set.Ioi 0) := fun t₁ _ t₂ _ heq =>
      neg_injective (Real.exp_injective (mul_left_cancel₀ (by positivity : x / 2 ≠ 0) heq))
    have hg₂' : ∀ t ∈ Set.Ioi (0 : ℝ), HasDerivWithinAt g₂ (-(x / 2) * Real.exp (-t)) (Set.Ioi 0) t :=
      fun t _ => ((((hasDerivAt_id t).neg.exp).const_mul (x / 2)).congr_deriv
        (by simp only [Pi.neg_apply, id_eq]; ring)).hasDerivWithinAt
    rw [← hg₂_img, MeasureTheory.integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hg₂' hg₂_inj h,
      ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
    simp only [smul_eq_mul]
    set u : ℝ := (x / 2) * Real.exp (-t)
    have hu : 0 < u := by positivity
    rw [show -(x / 2) * Real.exp (-t) = -u by dsimp [u]; ring, abs_neg, abs_of_pos hu]
    have hexp_arg : -u - x ^ 2 / (4 * u) = -x * Real.cosh t := by
      dsimp [u]
      rw [Real.cosh_eq, Real.exp_neg]
      field_simp [hx.ne', (Real.exp_pos t).ne']
      ring
    have hpow : 2 ^ (ν - 1) * (u * u ^ (ν - 1)) = (1 / 2 : ℝ) * x ^ ν * Real.exp (-(ν * t)) := by
      have hu1 : u * u ^ (ν - 1) = u ^ ν := by
        rw [Real.rpow_sub hu, Real.rpow_one]
        field_simp [hu.ne']
      rw [hu1]
      dsimp [u]
      rw [Real.mul_rpow (by positivity) (Real.exp_pos (-t)).le,
        Real.div_rpow hx.le (by norm_num : (0 : ℝ) ≤ 2),
        Real.rpow_def_of_pos (Real.exp_pos (-t)), Real.log_exp,
        show (-t) * ν = -(ν * t) by ring,
        Real.rpow_sub (by norm_num : (0 : ℝ) < 2), Real.rpow_one]
      field_simp [h2ne]
    dsimp [h]
    rw [hexp_arg]
    calc 2 ^ (ν - 1) * (u * (Real.exp (-x * Real.cosh t) * u ^ (ν - 1)))
        = 2 ^ (ν - 1) * (u * u ^ (ν - 1)) * Real.exp (-x * Real.cosh t) := by ring
      _ = (1 / 2 : ℝ) * x ^ ν * Real.exp (-(ν * t)) * Real.exp (-x * Real.cosh t) := by rw [hpow]
      _ = (1 / 2 : ℝ) * x ^ ν * Real.exp (-x * Real.cosh t) * Real.exp (-(ν * t)) := by ring
  -- Combine both pieces
  have hint_pos : IntegrableOn
      (fun t : ℝ => (1 / 2 : ℝ) * x ^ ν * Real.exp (-x * Real.cosh t) * Real.exp (ν * t))
      (Set.Ioi 0) := by
    refine ((besselK_integrable ν hx).const_mul (x ^ ν)).mono' ?_ ?_
    · exact (((continuous_const.mul (Real.continuous_exp.comp
        (continuous_const.mul Real.continuous_cosh))).mul
        (Real.continuous_exp.comp (continuous_const.mul continuous_id)))).aestronglyMeasurable
    · refine Filter.Eventually.of_forall fun t => ?_
      have hxpow : 0 ≤ x ^ ν := (Real.rpow_pos_of_pos hx ν).le
      have hnonneg : 0 ≤ (1 / 2 : ℝ) * x ^ ν * Real.exp (-x * Real.cosh t) * Real.exp (ν * t) := by
        positivity
      rw [Real.norm_of_nonneg hnonneg, Real.cosh_eq (ν * t)]
      have hle : (1 / 2 : ℝ) * Real.exp (ν * t) ≤ (Real.exp (ν * t) + Real.exp (-(ν * t))) / 2 := by
        linarith [Real.exp_pos (-(ν * t))]
      calc (1 / 2 : ℝ) * x ^ ν * Real.exp (-x * Real.cosh t) * Real.exp (ν * t)
          = x ^ ν * Real.exp (-x * Real.cosh t) * ((1 / 2 : ℝ) * Real.exp (ν * t)) := by ring
        _ ≤ x ^ ν * Real.exp (-x * Real.cosh t) * ((Real.exp (ν * t) + Real.exp (-(ν * t))) / 2) :=
            mul_le_mul_of_nonneg_left hle (mul_nonneg hxpow (Real.exp_pos _).le)
        _ = x ^ ν * (Real.exp (-x * Real.cosh t) * ((Real.exp (ν * t) + Real.exp (-(ν * t))) / 2)) := by
            ring
  have hint_neg : IntegrableOn
      (fun t : ℝ => (1 / 2 : ℝ) * x ^ ν * Real.exp (-x * Real.cosh t) * Real.exp (-(ν * t)))
      (Set.Ioi 0) := by
    refine ((besselK_integrable ν hx).const_mul (x ^ ν)).mono' ?_ ?_
    · exact (((continuous_const.mul (Real.continuous_exp.comp
        (continuous_const.mul Real.continuous_cosh))).mul
        (Real.continuous_exp.comp (continuous_const.mul continuous_id).neg))).aestronglyMeasurable
    · refine Filter.Eventually.of_forall fun t => ?_
      have hxpow : 0 ≤ x ^ ν := (Real.rpow_pos_of_pos hx ν).le
      have hnonneg : 0 ≤ (1 / 2 : ℝ) * x ^ ν * Real.exp (-x * Real.cosh t) * Real.exp (-(ν * t)) := by
        positivity
      rw [Real.norm_of_nonneg hnonneg, Real.cosh_eq (ν * t)]
      have hle : (1 / 2 : ℝ) * Real.exp (-(ν * t)) ≤ (Real.exp (ν * t) + Real.exp (-(ν * t))) / 2 := by
        linarith [Real.exp_pos (ν * t)]
      calc (1 / 2 : ℝ) * x ^ ν * Real.exp (-x * Real.cosh t) * Real.exp (-(ν * t))
          = x ^ ν * Real.exp (-x * Real.cosh t) * ((1 / 2 : ℝ) * Real.exp (-(ν * t))) := by ring
        _ ≤ x ^ ν * Real.exp (-x * Real.cosh t) * ((Real.exp (ν * t) + Real.exp (-(ν * t))) / 2) :=
            mul_le_mul_of_nonneg_left hle (mul_nonneg hxpow (Real.exp_pos _).le)
        _ = x ^ ν * (Real.exp (-x * Real.cosh t) * ((Real.exp (ν * t) + Real.exp (-(ν * t))) / 2)) := by
            ring
  rw [hsplit, mul_add, hleft, hright, ← integral_add hint_neg hint_pos]
  unfold besselK
  rw [← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
  rw [Real.cosh_eq (ν * t)]
  ring

/-- Small-argument asymptote (DLMF 10.30.2): `x^ν K_ν(x) → 2^(ν-1) Γ(ν)` as `x → 0⁺` for `ν > 0`. -/
theorem besselK_mul_rpow_tendsto_zero {ν : ℝ} (hν : 0 < ν) :
    Tendsto (fun x : ℝ => x ^ ν * besselK ν x) (𝓝[>] 0) (𝓝 (2 ^ (ν - 1) * Real.Gamma ν)) := by
  let F : ℝ → ℝ → ℝ := fun x u => Real.exp (-u - x ^ 2 / (4 * u)) * u ^ (ν - 1)
  let bound : ℝ → ℝ := fun u => Real.exp (-u) * u ^ (ν - 1)
  have htend_int : Tendsto (fun x : ℝ => ∫ u in Set.Ioi (0 : ℝ), F x u) (𝓝[>] 0)
      (𝓝 (∫ u in Set.Ioi (0 : ℝ), bound u)) := by
    refine tendsto_integral_filter_of_dominated_convergence bound ?_ ?_ ?_ ?_
    · refine Filter.Eventually.of_forall fun x => ?_
      have hcont : ContinuousOn (F x) (Set.Ioi 0) := by
        have h1 : ContinuousOn (fun u : ℝ => -u - x ^ 2 / (4 * u)) (Set.Ioi 0) :=
          continuousOn_id.neg.sub
            (continuousOn_const.div (continuousOn_const.mul continuousOn_id) fun u hu => by
              have hu0 : 0 < u := hu
              change 4 * u ≠ 0
              positivity)
        exact (Real.continuous_exp.comp_continuousOn h1).mul
          (continuousOn_id.rpow_const fun u hu => Or.inl hu.ne')
      exact hcont.aestronglyMeasurable measurableSet_Ioi
    · refine Filter.Eventually.of_forall fun x => ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      have hu0 : 0 < u := hu
      have hnonneg : 0 ≤ F x u := mul_nonneg (Real.exp_pos _).le (Real.rpow_pos_of_pos hu0 _).le
      rw [Real.norm_of_nonneg hnonneg]
      have hsub : -u - x ^ 2 / (4 * u) ≤ -u := by
        have : 0 ≤ x ^ 2 / (4 * u) := by positivity
        linarith
      exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hsub) (Real.rpow_pos_of_pos hu0 _).le
    · exact gamma_integrand_integrable hν
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      have hcont : Continuous (fun x : ℝ => F x u) :=
        (Real.continuous_exp.comp (continuous_const.sub ((continuous_pow 2).div_const (4 * u)))).mul
          continuous_const
      have hval : F 0 u = bound u := by simp [F, bound]
      rw [← hval]
      exact (hcont.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
  rw [← Real.Gamma_eq_integral hν] at htend_int
  have hmul := htend_int.const_mul (2 ^ (ν - 1))
  refine hmul.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  exact (besselK_mul_rpow_eq_integral hν hx).symm

/-- Uniform small-argument upper bound: `x^ν K_ν(x) < 2^(ν-1) Γ(ν)` for all `ν > 0` and `x > 0`. -/
theorem besselK_mul_rpow_lt_gamma {ν x : ℝ} (hν : 0 < ν) (hx : 0 < x) :
    x ^ ν * besselK ν x < 2 ^ (ν - 1) * Real.Gamma ν := by
  have htend := besselK_mul_rpow_tendsto_zero hν
  have hanti := besselK_mul_rpow_strictAnti ν
  have hhalf : (x / 2) ^ ν * besselK ν (x / 2) > x ^ ν * besselK ν x :=
    hanti (by linarith : 0 < x / 2) hx (by linarith)
  have hle : (x / 2) ^ ν * besselK ν (x / 2) ≤ 2 ^ (ν - 1) * Real.Gamma ν := by
    refine ge_of_tendsto htend ?_
    filter_upwards [Ioo_mem_nhdsGT (by linarith : (0 : ℝ) < x / 2)] with t ht
    exact le_of_lt (hanti ht.1 (by linarith : 0 < x / 2) ht.2)
  linarith

private lemma besselK_anti_on_Ioi (ν : ℝ) {x z : ℝ} (hx : 0 < x) (hxz : x ≤ z) :
    besselK ν z ≤ besselK ν x := by
  unfold besselK
  refine integral_mono (besselK_integrable ν (lt_of_lt_of_le hx hxz)) (besselK_integrable ν hx) fun t => ?_
  have hexp : Real.exp (-z * Real.cosh t) ≤ Real.exp (-x * Real.cosh t) := by
    apply Real.exp_le_exp.mpr
    nlinarith [Real.cosh_pos t]
  exact mul_le_mul_of_nonneg_right hexp (Real.cosh_pos _).le

private lemma besselK_continuousOn_Ioi (ν : ℝ) : ContinuousOn (besselK ν) (Set.Ioi 0) :=
  fun _ hx => (besselK_hasDerivAt ν hx).continuousAt.continuousWithinAt

private lemma besselK_integrableOn_Ioi (ν : ℝ) {y : ℝ} (hy : 0 < y) :
    IntegrableOn (besselK ν) (Set.Ioi y) := by
  set M : ℝ := max y 1
  have hyM : y ≤ M := le_max_left y 1
  have h1M : 1 ≤ M := le_max_right y 1
  have hIoc : IntegrableOn (besselK ν) (Set.Ioc y M) := by
    have hcont : ContinuousOn (besselK ν) (Set.Icc y M) :=
      (besselK_continuousOn_Ioi ν).mono fun x hx => lt_of_lt_of_le hy hx.1
    exact hcont.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have hIoi : IntegrableOn (besselK ν) (Set.Ioi M) := by
    obtain ⟨C, _, hC⟩ := besselK_exp_decay ν
    have hdom : IntegrableOn (fun x : ℝ => C * Real.exp (-(1 / 2 : ℝ) * x)) (Set.Ioi M) :=
      (integrableOn_exp_mul_Ioi (by norm_num : (-(1 / 2 : ℝ)) < 0) M).const_mul C
    have hmeas : AEStronglyMeasurable (besselK ν) (volume.restrict (Set.Ioi M)) :=
      ((besselK_continuousOn_Ioi ν).mono fun x hx => lt_trans (lt_of_lt_of_le hy hyM) hx).aestronglyMeasurable
        measurableSet_Ioi
    refine hdom.mono' hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hx1 : 1 ≤ x := le_of_lt (lt_of_le_of_lt h1M hx)
    have hx0 : 0 < x := lt_of_lt_of_le zero_lt_one hx1
    rw [Real.norm_of_nonneg (besselK_pos ν hx0).le, show -(1 / 2 : ℝ) * x = -x / 2 by ring]
    exact hC x hx1
  rw [← Set.Ioc_union_Ioi_eq_Ioi hyM]
  exact hIoc.union hIoi

/-- `K_{5/3}` is integrable on `(y, ∞)` for every `y > 0`, and its tail strictly exceeds `K_{2/3}(y)`. -/
theorem besselK_tail_gt {y : ℝ} (hy : 0 < y) :
    IntegrableOn (besselK (5 / 3)) (Set.Ioi y) ∧
    besselK (2 / 3) y < ∫ x in Set.Ioi y, besselK (5 / 3) x := by
  have h53_int : IntegrableOn (besselK (5 / 3)) (Set.Ioi y) := besselK_integrableOn_Ioi (5 / 3) hy
  refine ⟨h53_int, ?_⟩
  let g : ℝ → ℝ := fun x => (2 / (3 * x)) * besselK (2 / 3) x
  have hg_cont : ContinuousOn g (Set.Ioi y) := by
    have h1 : ContinuousOn (fun x : ℝ => 2 / (3 * x)) (Set.Ioi y) :=
      continuousOn_const.div (continuousOn_const.mul continuousOn_id) fun x hx => by
        have : 0 < x := lt_trans hy hx
        positivity
    exact h1.mul ((besselK_continuousOn_Ioi (2 / 3)).mono fun x hx => lt_trans hy hx)
  have hg_int : IntegrableOn g (Set.Ioi y) := by
    have hdom : IntegrableOn (fun x : ℝ => (2 / (3 * y)) * besselK (2 / 3) x) (Set.Ioi y) :=
      (besselK_integrableOn_Ioi (2 / 3) hy).const_mul (2 / (3 * y))
    refine hdom.mono' (hg_cont.aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hx0 : 0 < x := lt_trans hy hx
    have hnonneg : 0 ≤ g x := mul_nonneg (by positivity) (besselK_pos (2 / 3) hx0).le
    rw [Real.norm_of_nonneg hnonneg]
    have hle : 2 / (3 * x) ≤ 2 / (3 * y) := by
      have hxy : y < x := hx
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    exact mul_le_mul_of_nonneg_right hle (besselK_pos (2 / 3) hx0).le
  have hderiv : ∀ x ∈ Set.Ioi y,
      HasDerivAt (fun z : ℝ => -besselK (2 / 3) z) (besselK (5 / 3) x - g x) x := by
    intro x hx
    have hx0 : 0 < x := lt_trans hy hx
    have hd := (besselK_hasDerivAt (2 / 3) hx0).neg
    have hrec := besselK_recurrence (2 / 3) hx0
    rw [show (2 / 3 : ℝ) + 1 = 5 / 3 by norm_num] at hd hrec
    refine hd.congr_deriv ?_
    dsimp [g]
    have h2 : (2 * (2 / 3 : ℝ) / x) * besselK (2 / 3) x = 2 * ((2 / (3 * x)) * besselK (2 / 3) x) := by
      field_simp [hx0.ne']
    linarith
  have htend : Tendsto (fun z : ℝ => -besselK (2 / 3) z) atTop (𝓝 0) := by
    obtain ⟨C, _, hC⟩ := besselK_exp_decay (2 / 3)
    refine squeeze_zero_norm' (a := fun z => C * Real.exp (-((1 / 2 : ℝ) * z))) ?_ ?_
    · filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with z hz
      have hz0 : 0 < z := lt_of_lt_of_le zero_lt_one hz
      rw [norm_neg, Real.norm_of_nonneg (besselK_pos (2 / 3) hz0).le,
        show -((1 / 2 : ℝ) * z) = -z / 2 by ring]
      exact hC z hz
    · simpa using (tendsto_exp_neg_const_mul_atTop (by norm_num : (0 : ℝ) < 1 / 2)).const_mul C
  have hFTC : ∫ x in Set.Ioi y, (besselK (5 / 3) x - g x) = 0 - (-besselK (2 / 3) y) :=
    MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto
      (besselK_hasDerivAt (2 / 3) hy).neg.continuousAt.continuousWithinAt
      hderiv (h53_int.sub hg_int) htend
  rw [zero_sub, neg_neg, integral_sub h53_int hg_int] at hFTC
  have hg_pos : 0 < ∫ x in Set.Ioi y, g x := by
    set c : ℝ := (2 / (3 * (y + 1))) * besselK (2 / 3) (y + 1)
    have hc : 0 < c := mul_pos (by positivity) (besselK_pos (2 / 3) (by linarith))
    have h1 : c = ∫ _ in Set.Ioc y (y + 1), c := by
      rw [← intervalIntegral.integral_of_le (by linarith : y ≤ y + 1),
        intervalIntegral.integral_const]
      simp
    have h2 : (∫ _ in Set.Ioc y (y + 1), c) ≤ ∫ x in Set.Ioc y (y + 1), g x := by
      refine setIntegral_mono_on (continuousOn_const.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)
        (hg_int.mono_set fun _ h => h.1) measurableSet_Ioc fun x hx => ?_
      have hx0 : 0 < x := lt_trans hy hx.1
      have hdiv : 2 / (3 * (y + 1)) ≤ 2 / (3 * x) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [hx.2]
      have hK : besselK (2 / 3) (y + 1) ≤ besselK (2 / 3) x :=
        besselK_anti_on_Ioi (2 / 3) hx0 hx.2
      exact mul_le_mul hdiv hK (besselK_pos (2 / 3) (by linarith)).le (by positivity)
    have h3 : (∫ x in Set.Ioc y (y + 1), g x) ≤ ∫ x in Set.Ioi y, g x := by
      refine setIntegral_mono_set hg_int ?_ (Filter.Eventually.of_forall fun _ h => h.1)
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      have hx0 : 0 < x := lt_trans hy hx
      exact mul_nonneg (by positivity) (besselK_pos (2 / 3) hx0).le
    linarith
  linarith

private lemma real_beta_integral {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    (∫ u in Set.Ioo (0 : ℝ) 1, u ^ (p - 1) * (1 - u) ^ (q - 1)) =
      Real.Gamma p * Real.Gamma q / Real.Gamma (p + q) := by
  have hbeta : Complex.betaIntegral (p : ℂ) (q : ℂ) =
      ((∫ u in Set.Ioo (0 : ℝ) 1, u ^ (p - 1) * (1 - u) ^ (q - 1) : ℝ) : ℂ) := by
    have hcoe :
        ((∫ u in Set.Ioo (0 : ℝ) 1, u ^ (p - 1) * (1 - u) ^ (q - 1) : ℝ) : ℂ) =
          ∫ u in Set.Ioo (0 : ℝ) 1, ((u ^ (p - 1) * (1 - u) ^ (q - 1) : ℝ) : ℂ) :=
      integral_ofReal.symm
    rw [Complex.betaIntegral, intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),
      MeasureTheory.integral_Ioc_eq_integral_Ioo, hcoe]
    refine setIntegral_congr_fun measurableSet_Ioo fun u hu => ?_
    have hu0 : 0 ≤ u := hu.1.le
    have hu1 : 0 ≤ 1 - u := by linarith [hu.2]
    simp only [Complex.ofReal_mul, Complex.ofReal_cpow hu0, Complex.ofReal_cpow hu1,
      Complex.ofReal_sub, Complex.ofReal_one]
  have hG := Complex.Gamma_mul_Gamma_eq_betaIntegral
    (show (0 : ℝ) < (p : ℂ).re by simpa using hp)
    (show (0 : ℝ) < (q : ℂ).re by simpa using hq)
  rw [Complex.Gamma_ofReal, Complex.Gamma_ofReal, ← Complex.ofReal_add,
    Complex.Gamma_ofReal, hbeta] at hG
  simp only [← Complex.ofReal_mul] at hG
  have hreal := Complex.ofReal_injective hG
  have hGne : Real.Gamma (p + q) ≠ 0 := (Real.Gamma_pos_of_pos (add_pos hp hq)).ne'
  rw [eq_div_iff hGne]
  linarith [hreal, mul_comm (Real.Gamma (p + q)) (∫ u in Set.Ioo (0 : ℝ) 1, u ^ (p - 1) * (1 - u) ^ (q - 1))]

/-- Shifted Euler Beta integral:
`∫_0^∞ t^(a-1) / (2 + t)^b dt = 2^(a-b) * Γ(a) * Γ(b-a) / Γ(b)` for `0 < a < b`. -/
theorem beta_shifted_integral {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    (∫ t in Set.Ioi (0 : ℝ), t ^ (a - 1) / (2 + t) ^ b) =
      2 ^ (a - b) * (Real.Gamma a * Real.Gamma (b - a) / Real.Gamma b) := by
  let g : ℝ → ℝ := fun u => 2 * u / (1 - u)
  let g' : ℝ → ℝ := fun u => 2 / (1 - u) ^ 2
  have hg_img : g '' Set.Ioo (0 : ℝ) 1 = Set.Ioi 0 := by
    ext t
    simp only [Set.mem_image, Set.mem_Ioo, Set.mem_Ioi, g]
    constructor
    · rintro ⟨u, ⟨hu0, hu1⟩, rfl⟩
      have : 0 < 1 - u := by linarith
      positivity
    · intro ht
      have hden : 0 < 2 + t := by linarith
      refine ⟨t / (2 + t), ⟨div_pos ht hden, by rw [div_lt_one hden]; linarith⟩, ?_⟩
      field_simp [hden.ne']
      ring
  have hg_inj : Set.InjOn g (Set.Ioo 0 1) := by
    intro u₁ hu₁ u₂ hu₂ heq
    have h1 : 1 - u₁ ≠ 0 := by linarith [hu₁.2]
    have h2 : 1 - u₂ ≠ 0 := by linarith [hu₂.2]
    dsimp [g] at heq
    rw [div_eq_div_iff h1 h2] at heq
    linarith
  have hg' : ∀ u ∈ Set.Ioo (0 : ℝ) 1, HasDerivWithinAt g (g' u) (Set.Ioo 0 1) u := by
    intro u hu
    have h1 : 1 - u ≠ 0 := by linarith [hu.2]
    have hd1 : HasDerivAt (fun u : ℝ => 2 * u) (2 * 1) u := (hasDerivAt_id u).const_mul 2
    have hd2 : HasDerivAt (fun u : ℝ => 1 - u) (0 - 1) u :=
      (hasDerivAt_const u (1 : ℝ)).sub (hasDerivAt_id u)
    exact ((hd1.div hd2 h1).congr_deriv (by dsimp [g']; ring)).hasDerivWithinAt
  rw [← hg_img,
    MeasureTheory.integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hg' hg_inj
      (fun t : ℝ => t ^ (a - 1) / (2 + t) ^ b)]
  have hcongr :
      (∫ u in Set.Ioo (0 : ℝ) 1, |g' u| • ((g u) ^ (a - 1) / (2 + g u) ^ b)) =
        ∫ u in Set.Ioo (0 : ℝ) 1, 2 ^ (a - b) * (u ^ (a - 1) * (1 - u) ^ (b - a - 1)) := by
    refine setIntegral_congr_fun measurableSet_Ioo fun u hu => ?_
    simp only [smul_eq_mul]
    have hu0 : 0 < u := hu.1
    have hu1 : 0 < 1 - u := by linarith [hu.2]
    dsimp [g, g']
    rw [abs_of_pos (by positivity : 0 < 2 / (1 - u) ^ 2)]
    have hsum : 2 + 2 * u / (1 - u) = 2 / (1 - u) := by
      field_simp [hu1.ne']; ring
    rw [hsum,
      Real.div_rpow (by positivity : 0 ≤ 2 * u) hu1.le,
      Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hu0.le,
      Real.div_rpow (by norm_num : (0 : ℝ) ≤ 2) hu1.le]
    have h2pow : 2 * (2 : ℝ) ^ (a - 1) / (2 : ℝ) ^ b = (2 : ℝ) ^ (a - b) := by
      rw [Real.rpow_sub (by norm_num : (0 : ℝ) < 2), Real.rpow_one,
        Real.rpow_sub (by norm_num : (0 : ℝ) < 2)]
      field_simp [(Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) b).ne']
    have h1upow : (1 - u) ^ b / ((1 - u) ^ 2 * (1 - u) ^ (a - 1)) = (1 - u) ^ (b - a - 1) := by
      have hsq : (1 - u) ^ (2 : ℕ) = (1 - u) ^ (2 : ℝ) := by
        rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      rw [hsq, ← Real.rpow_add hu1, ← Real.rpow_sub hu1]
      congr 1; ring
    have h2bne : (2 : ℝ) ^ b ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) b).ne'
    have h1une1 : (1 - u) ^ (a - 1) ≠ 0 := (Real.rpow_pos_of_pos hu1 _).ne'
    have h1une2 : (1 - u) ^ b ≠ 0 := (Real.rpow_pos_of_pos hu1 _).ne'
    calc 2 / (1 - u) ^ 2 * (2 ^ (a - 1) * u ^ (a - 1) / (1 - u) ^ (a - 1) / (2 ^ b / (1 - u) ^ b))
        = (2 * (2 : ℝ) ^ (a - 1) / (2 : ℝ) ^ b) *
            (u ^ (a - 1) * ((1 - u) ^ b / ((1 - u) ^ 2 * (1 - u) ^ (a - 1)))) := by
          field_simp [hu1.ne', h2bne, h1une1, h1une2]
      _ = 2 ^ (a - b) * (u ^ (a - 1) * (1 - u) ^ (b - a - 1)) := by rw [h2pow, h1upow]
  rw [hcongr, integral_const_mul, real_beta_integral ha (sub_pos.mpr hab),
    show a + (b - a) = b by ring]

private lemma integral_sq_mul_exp_neg_mul {c : ℝ} (hc : 0 < c) :
    IntegrableOn (fun y : ℝ => y ^ 2 * Real.exp (-y * c)) (Set.Ioi 0) ∧
    (∫ y in Set.Ioi (0 : ℝ), y ^ 2 * Real.exp (-y * c)) = 2 / c ^ 3 := by
  have hsq_le : ∀ y : ℝ, 0 ≤ y → y ^ 2 ≤ (16 / c ^ 2) * Real.exp ((c / 2) * y) := by
    intro y hy
    have h1 : c * y / 4 ≤ Real.exp (c * y / 4) := by linarith [Real.add_one_le_exp (c * y / 4)]
    have h2 : (c * y / 4) ^ 2 ≤ (Real.exp (c * y / 4)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) h1 2
    have h3 : (Real.exp (c * y / 4)) ^ 2 = Real.exp ((c / 2) * y) := by
      rw [sq, ← Real.exp_add]; congr 1; ring
    rw [h3] at h2
    have h4 : (c * y / 4) ^ 2 = (c ^ 2 / 16) * y ^ 2 := by ring
    rw [h4] at h2
    have := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ 16 / c ^ 2)
    have h5 : (16 / c ^ 2) * ((c ^ 2 / 16) * y ^ 2) = y ^ 2 := by field_simp [hc.ne']
    linarith
  have hint : IntegrableOn (fun y : ℝ => y ^ 2 * Real.exp (-y * c)) (Set.Ioi 0) := by
    have hdom : IntegrableOn (fun y : ℝ => (16 / c ^ 2) * Real.exp (-(c / 2) * y)) (Set.Ioi 0) :=
      (integrableOn_exp_mul_Ioi (by linarith : -(c / 2) < 0) 0).const_mul (16 / c ^ 2)
    have hcont : Continuous (fun y : ℝ => y ^ 2 * Real.exp (-y * c)) :=
      (continuous_pow 2).mul (Real.continuous_exp.comp (continuous_neg.mul continuous_const))
    refine hdom.mono' hcont.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    have hnonneg : 0 ≤ y ^ 2 * Real.exp (-y * c) := mul_nonneg (sq_nonneg y) (Real.exp_pos _).le
    rw [Real.norm_of_nonneg hnonneg]
    calc y ^ 2 * Real.exp (-y * c)
        ≤ ((16 / c ^ 2) * Real.exp ((c / 2) * y)) * Real.exp (-y * c) :=
          mul_le_mul_of_nonneg_right (hsq_le y hy.le) (Real.exp_pos _).le
      _ = (16 / c ^ 2) * (Real.exp ((c / 2) * y) * Real.exp (-y * c)) := by ring
      _ = (16 / c ^ 2) * Real.exp (-(c / 2) * y) := by rw [← Real.exp_add]; congr 2; ring
  refine ⟨hint, ?_⟩
  let G : ℝ → ℝ := fun y => -(y ^ 2 / c + 2 * y / c ^ 2 + 2 / c ^ 3) * Real.exp (-y * c)
  have hG_deriv : ∀ y : ℝ, HasDerivAt G (y ^ 2 * Real.exp (-y * c)) y := fun y => by
    have hd1 : HasDerivAt (fun y : ℝ => -(y ^ 2 / c + 2 * y / c ^ 2 + 2 / c ^ 3))
        (-(2 * y / c + 2 / c ^ 2)) y := by
      have ha : HasDerivAt (fun y : ℝ => y ^ 2 / c) (((2 : ℕ) * y ^ (2 - 1)) / c) y :=
        (hasDerivAt_pow 2 y).div_const c
      have hb : HasDerivAt (fun y : ℝ => 2 * y / c ^ 2) ((2 * 1) / c ^ 2) y :=
        ((hasDerivAt_id y).const_mul 2).div_const (c ^ 2)
      have hc0 : HasDerivAt (fun _ : ℝ => 2 / c ^ 3) 0 y := hasDerivAt_const y _
      exact (((ha.add hb).add hc0).neg).congr_deriv (by ring)
    have hd2 : HasDerivAt (fun y : ℝ => Real.exp (-y * c)) (-c * Real.exp (-y * c)) y :=
      (((hasDerivAt_id y).neg.mul_const c).exp).congr_deriv
        (by simp only [Pi.neg_apply, id_eq]; ring)
    refine (hd1.mul hd2).congr_deriv ?_
    field_simp [hc.ne']
    ring
  have hG_tend : Tendsto G atTop (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun y => (26 / c ^ 3) * Real.exp (-((c / 2) * y))) ?_ ?_
    · filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with y hy
      rw [Real.norm_eq_abs]
      dsimp [G]
      have hpoly_nonneg : 0 ≤ y ^ 2 / c + 2 * y / c ^ 2 + 2 / c ^ 3 := by positivity
      rw [abs_mul, abs_neg, abs_of_nonneg hpoly_nonneg,
        abs_of_nonneg (Real.exp_pos _).le]
      have hy1 : y ≤ (4 / c) * Real.exp ((c / 2) * y) := by
        have h1 : c * y / 4 ≤ Real.exp (c * y / 4) := by linarith [Real.add_one_le_exp (c * y / 4)]
        have h2 : Real.exp (c * y / 4) ≤ Real.exp ((c / 2) * y) :=
          Real.exp_le_exp.mpr (by nlinarith)
        have h3 := mul_le_mul_of_nonneg_left (le_trans h1 h2) (by positivity : 0 ≤ 4 / c)
        have h4 : (4 / c) * (c * y / 4) = y := by field_simp [hc.ne']
        linarith
      have h1e : (1 : ℝ) ≤ Real.exp ((c / 2) * y) := Real.one_le_exp (by positivity)
      have hpoly : y ^ 2 / c + 2 * y / c ^ 2 + 2 / c ^ 3 ≤
          (26 / c ^ 3) * Real.exp ((c / 2) * y) := by
        have ht1 : y ^ 2 / c ≤ (16 / c ^ 3) * Real.exp ((c / 2) * y) := by
          calc y ^ 2 / c ≤ ((16 / c ^ 2) * Real.exp ((c / 2) * y)) / c :=
                div_le_div_of_nonneg_right (hsq_le y hy) hc.le
            _ = (16 / c ^ 3) * Real.exp ((c / 2) * y) := by ring
        have ht2 : 2 * y / c ^ 2 ≤ (8 / c ^ 3) * Real.exp ((c / 2) * y) := by
          calc 2 * y / c ^ 2 ≤ 2 * ((4 / c) * Real.exp ((c / 2) * y)) / c ^ 2 := by
                apply div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hy1 (by norm_num)) (by positivity)
            _ = (8 / c ^ 3) * Real.exp ((c / 2) * y) := by ring
        have ht3 : 2 / c ^ 3 ≤ (2 / c ^ 3) * Real.exp ((c / 2) * y) := by
          calc 2 / c ^ 3 = (2 / c ^ 3) * 1 := (mul_one _).symm
            _ ≤ (2 / c ^ 3) * Real.exp ((c / 2) * y) :=
                mul_le_mul_of_nonneg_left h1e (by positivity)
        calc y ^ 2 / c + 2 * y / c ^ 2 + 2 / c ^ 3
            ≤ (16 / c ^ 3) * Real.exp ((c / 2) * y) +
              (8 / c ^ 3) * Real.exp ((c / 2) * y) +
              (2 / c ^ 3) * Real.exp ((c / 2) * y) := add_le_add (add_le_add ht1 ht2) ht3
          _ = (26 / c ^ 3) * Real.exp ((c / 2) * y) := by ring
      calc (y ^ 2 / c + 2 * y / c ^ 2 + 2 / c ^ 3) * Real.exp (-y * c)
          ≤ ((26 / c ^ 3) * Real.exp ((c / 2) * y)) * Real.exp (-y * c) :=
            mul_le_mul_of_nonneg_right hpoly (Real.exp_pos _).le
        _ = (26 / c ^ 3) * (Real.exp ((c / 2) * y) * Real.exp (-y * c)) := by ring
        _ = (26 / c ^ 3) * Real.exp (-((c / 2) * y)) := by rw [← Real.exp_add]; congr 2; ring
    · simpa using (tendsto_exp_neg_const_mul_atTop (by positivity : 0 < c / 2)).const_mul (26 / c ^ 3)
  have hFTC := MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto
    (hG_deriv 0).continuousAt.continuousWithinAt (fun y _ => hG_deriv y) hint hG_tend
  have hG0 : G 0 = -(2 / c ^ 3) := by simp [G]
  rw [hG0] at hFTC
  linarith

/-- Exact second moment of `K_{5/3}` (DLMF 10.43.19):
`∫_0^∞ y^2 K_{5/3}(y) dy = 16π / (9√3)`. -/
theorem besselK_moment_five_thirds :
    (∫ y in Set.Ioi (0 : ℝ), y ^ 2 * besselK (5 / 3) y) = 16 * Real.pi / (9 * Real.sqrt 3) := by
  let f : ℝ → ℝ → ℝ := fun y t => y ^ 2 * Real.exp (-y * Real.cosh t) * Real.cosh ((5 / 3) * t)
  let μ : Measure ℝ := volume.restrict (Set.Ioi (0 : ℝ))
  have houter_int : IntegrableOn (fun t : ℝ => (2 / (Real.cosh t) ^ 3) * Real.cosh ((5 / 3) * t)) (Set.Ioi 0) := by
    have hdom : IntegrableOn (fun t : ℝ => (16 : ℝ) * Real.exp (-(4 / 3 : ℝ) * t)) (Set.Ioi 0) :=
      (integrableOn_exp_mul_Ioi (by norm_num : -(4 / 3 : ℝ) < 0) 0).const_mul 16
    have hcont : Continuous (fun t : ℝ => (2 / (Real.cosh t) ^ 3) * Real.cosh ((5 / 3) * t)) :=
      (continuous_const.div (Real.continuous_cosh.pow 3) fun t => (pow_pos (Real.cosh_pos t) 3).ne').mul
        (Real.continuous_cosh.comp (continuous_const.mul continuous_id))
    refine hdom.mono' hcont.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have hnonneg : 0 ≤ (2 / (Real.cosh t) ^ 3) * Real.cosh ((5 / 3) * t) :=
      mul_nonneg (div_nonneg (by norm_num) (pow_nonneg (Real.cosh_pos t).le 3)) (Real.cosh_pos _).le
    rw [Real.norm_of_nonneg hnonneg]
    have hcosh3 : Real.exp (3 * t) / 8 ≤ (Real.cosh t) ^ 3 := by
      have h1 : (Real.exp t / 2) ^ 3 ≤ (Real.cosh t) ^ 3 :=
        pow_le_pow_left₀ (by positivity) (exp_div_two_le_cosh t) 3
      have h2 : (Real.exp t / 2) ^ 3 = Real.exp (3 * t) / 8 := by
        rw [div_pow, show Real.exp (3 * t) = Real.exp t ^ 3 by
          rw [pow_three, ← Real.exp_add, ← Real.exp_add]; congr 1; ring]
        norm_num
      linarith
    have hinv : 2 / (Real.cosh t) ^ 3 ≤ 16 * Real.exp (-3 * t) := by
      rw [div_le_iff₀ (pow_pos (Real.cosh_pos t) 3)]
      have h1 : 16 * Real.exp (-3 * t) * (Real.exp (3 * t) / 8) = 2 := by
        have : Real.exp (-3 * t) * Real.exp (3 * t) = 1 := by
          rw [← Real.exp_add, show -3 * t + 3 * t = 0 by ring, Real.exp_zero]
        linarith
      calc (2 : ℝ) = 16 * Real.exp (-3 * t) * (Real.exp (3 * t) / 8) := h1.symm
        _ ≤ 16 * Real.exp (-3 * t) * (Real.cosh t) ^ 3 :=
            mul_le_mul_of_nonneg_left hcosh3 (by positivity)
    have hnum : Real.cosh ((5 / 3) * t) ≤ Real.exp ((5 / 3) * t) := by
      have h := cosh_mul_le_exp_abs (5 / 3) t ht.le
      rwa [abs_of_pos (by norm_num : (0 : ℝ) < 5 / 3)] at h
    calc (2 / (Real.cosh t) ^ 3) * Real.cosh ((5 / 3) * t)
        ≤ (16 * Real.exp (-3 * t)) * Real.exp ((5 / 3) * t) :=
          mul_le_mul hinv hnum (Real.cosh_pos _).le (by positivity)
      _ = 16 * (Real.exp (-3 * t) * Real.exp ((5 / 3) * t)) := by ring
      _ = 16 * Real.exp (-(4 / 3 : ℝ) * t) := by rw [← Real.exp_add]; congr 2; ring
  have hprod_int : Integrable (Function.uncurry f) (μ.prod μ) := by
    have hcont : Continuous (Function.uncurry f) := by
      unfold Function.uncurry
      dsimp [f]
      exact ((continuous_fst.pow 2).mul
        (Real.continuous_exp.comp (continuous_fst.neg.mul (Real.continuous_cosh.comp continuous_snd)))).mul
        (Real.continuous_cosh.comp (continuous_const.mul continuous_snd))
    rw [integrable_prod_iff' hcont.aestronglyMeasurable]
    refine ⟨Filter.Eventually.of_forall fun t => ?_, ?_⟩
    · exact ((integral_sq_mul_exp_neg_mul (Real.cosh_pos t)).1).mul_const (Real.cosh ((5 / 3) * t))
    · have heq : (fun t : ℝ => ∫ y, ‖Function.uncurry f (y, t)‖ ∂μ) =
          fun t : ℝ => (2 / (Real.cosh t) ^ 3) * Real.cosh ((5 / 3) * t) := by
        ext t
        have hnorm : (fun y : ℝ => ‖Function.uncurry f (y, t)‖) =
            fun y : ℝ => (y ^ 2 * Real.exp (-y * Real.cosh t)) * Real.cosh ((5 / 3) * t) := by
          ext y
          exact Real.norm_of_nonneg
            (mul_nonneg (mul_nonneg (sq_nonneg y) (Real.exp_pos _).le) (Real.cosh_pos _).le)
        rw [hnorm, integral_mul_const, (integral_sq_mul_exp_neg_mul (Real.cosh_pos t)).2]
      rw [heq]
      exact houter_int
  have hswap : (∫ y in Set.Ioi (0 : ℝ), y ^ 2 * besselK (5 / 3) y) =
      ∫ t in Set.Ioi (0 : ℝ), (2 / (Real.cosh t) ^ 3) * Real.cosh ((5 / 3) * t) := by
    have h1 : (∫ y in Set.Ioi (0 : ℝ), y ^ 2 * besselK (5 / 3) y) =
        ∫ y, ∫ t, f y t ∂μ ∂μ := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
      dsimp only
      unfold besselK
      rw [← integral_const_mul]
      refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
      dsimp [f]; ring
    rw [h1, MeasureTheory.integral_integral_swap hprod_int]
    refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
    dsimp [f]
    rw [integral_mul_const, (integral_sq_mul_exp_neg_mul (Real.cosh_pos t)).2]
  rw [hswap]
  -- Evaluate ∫_0^∞ (2 / cosh(t)^3) * cosh(5t/3) dt via K(u) = 2^(8/3) * u^(7/3 - 1) / (2 + u)^3
  let K : ℝ → ℝ := fun u => 2 ^ ((8 : ℝ) / 3) * (u ^ ((7 : ℝ) / 3 - 1) / (2 + u) ^ (3 : ℝ))
  have hK_cont : ContinuousOn K (Set.Ioi 0) := by
    have hnum : ContinuousOn (fun u : ℝ => u ^ ((7 : ℝ) / 3 - 1)) (Set.Ioi 0) :=
      continuousOn_id.rpow_const fun u hu => Or.inl hu.ne'
    have hden : ContinuousOn (fun u : ℝ => (2 + u) ^ (3 : ℝ)) (Set.Ioi 0) :=
      (continuousOn_const.add continuousOn_id).rpow_const fun u hu => Or.inl (by
        have hu0 : 0 < u := hu
        change 2 + u ≠ 0
        linarith)
    exact continuousOn_const.mul (hnum.div hden fun u hu => by
      have hu0 : 0 < u := hu
      exact (Real.rpow_pos_of_pos (by linarith : 0 < 2 + u) _).ne')
  have hK_int : IntegrableOn K (Set.Ioi 0) := by
    have hIoc : IntegrableOn K (Set.Ioc 0 1) := by
      have hdom : IntegrableOn (fun _ : ℝ => (2 : ℝ) ^ ((8 : ℝ) / 3)) (Set.Ioc 0 1) :=
        continuousOn_const.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
      have hsub : Set.Ioc (0 : ℝ) 1 ⊆ Set.Ioi 0 := fun _ h => h.1
      refine hdom.mono' ((hK_cont.mono hsub).aestronglyMeasurable measurableSet_Ioc) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
      have hu0 : 0 < u := hu.1
      have hnonneg : 0 ≤ K u := by
        dsimp [K]
        exact mul_nonneg (Real.rpow_pos_of_pos (by norm_num) _).le
          (div_nonneg (Real.rpow_pos_of_pos hu0 _).le (Real.rpow_pos_of_pos (by linarith) _).le)
      rw [Real.norm_of_nonneg hnonneg]
      dsimp [K]
      have h1 : u ^ ((7 : ℝ) / 3 - 1) ≤ 1 := Real.rpow_le_one hu0.le hu.2 (by norm_num)
      have h2 : (1 : ℝ) ≤ (2 + u) ^ (3 : ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
      have h3 : u ^ ((7 : ℝ) / 3 - 1) / (2 + u) ^ (3 : ℝ) ≤ 1 := by
        rw [div_le_one (by linarith)]; linarith
      calc 2 ^ ((8 : ℝ) / 3) * (u ^ ((7 : ℝ) / 3 - 1) / (2 + u) ^ (3 : ℝ))
          ≤ 2 ^ ((8 : ℝ) / 3) * 1 := mul_le_mul_of_nonneg_left h3 (Real.rpow_pos_of_pos (by norm_num) _).le
        _ = 2 ^ ((8 : ℝ) / 3) := mul_one _
    have hIoi : IntegrableOn K (Set.Ioi 1) := by
      have hdom : IntegrableOn (fun u : ℝ => 2 ^ ((8 : ℝ) / 3) * u ^ (-(5 : ℝ) / 3)) (Set.Ioi 1) :=
        (integrableOn_Ioi_rpow_of_lt (by norm_num : -(5 : ℝ) / 3 < -1) (by norm_num : (0 : ℝ) < 1)).const_mul _
      refine hdom.mono' ((hK_cont.mono fun _ h => lt_trans zero_lt_one h).aestronglyMeasurable measurableSet_Ioi) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      have hu0 : 0 < u := lt_trans zero_lt_one hu
      have hnonneg : 0 ≤ K u := by
        dsimp [K]
        exact mul_nonneg (Real.rpow_pos_of_pos (by norm_num) _).le
          (div_nonneg (Real.rpow_pos_of_pos hu0 _).le (Real.rpow_pos_of_pos (by linarith) _).le)
      rw [Real.norm_of_nonneg hnonneg]
      dsimp [K]
      have hden_le : u ^ (3 : ℝ) ≤ (2 + u) ^ (3 : ℝ) :=
        Real.rpow_le_rpow hu0.le (by linarith) (by norm_num)
      have hdiv : u ^ ((7 : ℝ) / 3 - 1) / (2 + u) ^ (3 : ℝ) ≤ u ^ (-(5 : ℝ) / 3) := by
        calc u ^ ((7 : ℝ) / 3 - 1) / (2 + u) ^ (3 : ℝ)
            ≤ u ^ ((7 : ℝ) / 3 - 1) / u ^ (3 : ℝ) :=
              div_le_div_of_nonneg_left (Real.rpow_pos_of_pos hu0 _).le
                (Real.rpow_pos_of_pos hu0 _) hden_le
          _ = u ^ (-(5 : ℝ) / 3) := by rw [← Real.rpow_sub hu0]; congr 1; norm_num
      exact mul_le_mul_of_nonneg_left hdiv (Real.rpow_pos_of_pos (by norm_num) _).le
    rw [← Set.Ioc_union_Ioi_eq_Ioi (zero_le_one : (0 : ℝ) ≤ 1)]
    exact hIoc.union hIoi
  have hK_split : (∫ u in Set.Ioi (0 : ℝ), K u) =
      (∫ u in Set.Ioo (0 : ℝ) 2, K u) + (∫ u in Set.Ioi 2, K u) := by
    have hdisj : Disjoint (Set.Ioc (0 : ℝ) 2) (Set.Ioi (2 : ℝ)) :=
      Set.disjoint_left.2 fun _ h1 h2 => not_lt_of_ge h1.2 h2
    have hsub1 : Set.Ioc (0 : ℝ) 2 ⊆ Set.Ioi (0 : ℝ) := fun _ h => h.1
    have hsub2 : Set.Ioi (2 : ℝ) ⊆ Set.Ioi (0 : ℝ) := fun _ h => lt_of_le_of_lt (by norm_num) h
    rw [← Set.Ioc_union_Ioi_eq_Ioi (by norm_num : (0 : ℝ) ≤ 2),
      setIntegral_union hdisj measurableSet_Ioi (hK_int.mono_set hsub1) (hK_int.mono_set hsub2),
      MeasureTheory.integral_Ioc_eq_integral_Ioo]
  have h2pow64 : (2 : ℝ) * 2 ^ ((8 : ℝ) / 3) * 2 ^ ((7 : ℝ) / 3) = 64 := by
    rw [mul_assoc, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
      show (8 : ℝ) / 3 + (7 : ℝ) / 3 = ((5 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    norm_num
  have hright : (∫ u in Set.Ioi (2 : ℝ), K u) =
      ∫ t in Set.Ioi (0 : ℝ), Real.exp ((5 / 3) * t) / (Real.cosh t) ^ 3 := by
    let g₁ : ℝ → ℝ := fun t => 2 * Real.exp (2 * t)
    have hg₁_img : g₁ '' Set.Ioi (0 : ℝ) = Set.Ioi 2 := by
      ext u
      simp only [Set.mem_image, Set.mem_Ioi, g₁]
      constructor
      · rintro ⟨t, ht, rfl⟩
        have h1 : 1 < Real.exp (2 * t) := Real.one_lt_exp_iff.mpr (by linarith)
        linarith
      · intro hu
        have hq : 1 < u / 2 := by linarith
        refine ⟨Real.log (u / 2) / 2, div_pos (Real.log_pos hq) (by norm_num), ?_⟩
        rw [show 2 * (Real.log (u / 2) / 2) = Real.log (u / 2) by ring,
          Real.exp_log (by linarith)]
        ring
    have hg₁_inj : Set.InjOn g₁ (Set.Ioi 0) := fun t₁ _ t₂ _ heq => by
      have h1 := Real.exp_injective (mul_left_cancel₀ (by norm_num : (2 : ℝ) ≠ 0) heq)
      linarith
    have hg₁' : ∀ t ∈ Set.Ioi (0 : ℝ), HasDerivWithinAt g₁ (4 * Real.exp (2 * t)) (Set.Ioi 0) t :=
      fun t _ => ((((hasDerivAt_id t).const_mul 2).exp.const_mul 2).congr_deriv
        (by simp only [id_eq]; ring)).hasDerivWithinAt
    rw [← hg₁_img, MeasureTheory.integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hg₁' hg₁_inj K]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
    simp only [smul_eq_mul]
    dsimp only [K, g₁]
    set u : ℝ := 2 * Real.exp (2 * t)
    have hu : 0 < u := by positivity
    rw [show 4 * Real.exp (2 * t) = 2 * u by dsimp [u]; ring,
      abs_of_pos (by positivity : 0 < 2 * u)]
    have hden_eq : (2 + u) ^ (3 : ℝ) = 64 * Real.exp (3 * t) * (Real.cosh t) ^ 3 := by
      rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      have h2u : 2 + u = 4 * Real.exp t * Real.cosh t := by
        dsimp [u]
        rw [Real.cosh_eq, Real.exp_neg,
          show Real.exp (2 * t) = Real.exp t * Real.exp t by rw [← Real.exp_add]; congr 1; ring]
        field_simp [(Real.exp_pos t).ne'] ; ring
      rw [h2u, mul_pow, mul_pow,
        show Real.exp t ^ 3 = Real.exp (3 * t) by
          rw [pow_three, ← Real.exp_add, ← Real.exp_add]; congr 1; ring]
      ring
    have hnum_eq : 2 * u * (2 ^ ((8 : ℝ) / 3) * u ^ ((7 : ℝ) / 3 - 1)) =
        64 * Real.exp ((14 / 3) * t) := by
      have hu1 : u * u ^ ((7 : ℝ) / 3 - 1) = u ^ ((7 : ℝ) / 3) := by
        rw [Real.rpow_sub hu, Real.rpow_one]
        field_simp [hu.ne']
      calc 2 * u * (2 ^ ((8 : ℝ) / 3) * u ^ ((7 : ℝ) / 3 - 1))
          = 2 * 2 ^ ((8 : ℝ) / 3) * (u * u ^ ((7 : ℝ) / 3 - 1)) := by ring
        _ = 2 * 2 ^ ((8 : ℝ) / 3) * u ^ ((7 : ℝ) / 3) := by rw [hu1]
        _ = 2 * 2 ^ ((8 : ℝ) / 3) * (2 ^ ((7 : ℝ) / 3) * Real.exp ((14 / 3) * t)) := by
            dsimp [u]
            rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) (Real.exp_pos _).le,
              Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp,
              show 2 * t * ((7 : ℝ) / 3) = (14 / 3) * t by ring]
        _ = (2 * 2 ^ ((8 : ℝ) / 3) * 2 ^ ((7 : ℝ) / 3)) * Real.exp ((14 / 3) * t) := by ring
        _ = 64 * Real.exp ((14 / 3) * t) := by rw [h2pow64]
    rw [hden_eq,
      show 2 * u * (2 ^ ((8 : ℝ) / 3) * (u ^ ((7 : ℝ) / 3 - 1) / (64 * Real.exp (3 * t) * (Real.cosh t) ^ 3))) =
        (2 * u * (2 ^ ((8 : ℝ) / 3) * u ^ ((7 : ℝ) / 3 - 1))) / (64 * Real.exp (3 * t) * (Real.cosh t) ^ 3) by ring,
      hnum_eq]
    have hexp_ratio : Real.exp ((14 / 3) * t) = Real.exp (3 * t) * Real.exp ((5 / 3) * t) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hexp_ratio]
    field_simp [(Real.exp_pos (3 * t)).ne', (pow_pos (Real.cosh_pos t) 3).ne']
  have hleft : (∫ u in Set.Ioo (0 : ℝ) 2, K u) =
      ∫ t in Set.Ioi (0 : ℝ), Real.exp (-(5 / 3) * t) / (Real.cosh t) ^ 3 := by
    let g₂ : ℝ → ℝ := fun t => 2 * Real.exp (-2 * t)
    have hg₂_img : g₂ '' Set.Ioi (0 : ℝ) = Set.Ioo 0 2 := by
      ext u
      simp only [Set.mem_image, Set.mem_Ioi, Set.mem_Ioo, g₂]
      constructor
      · rintro ⟨t, ht, rfl⟩
        have h1 : Real.exp (-2 * t) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
        exact ⟨by positivity, by linarith⟩
      · rintro ⟨hu0, hu2⟩
        have hq : 1 < 2 / u := by rw [one_lt_div hu0]; linarith
        refine ⟨Real.log (2 / u) / 2, div_pos (Real.log_pos hq) (by norm_num), ?_⟩
        rw [show -2 * (Real.log (2 / u) / 2) = -Real.log (2 / u) by ring,
          Real.exp_neg, Real.exp_log (by positivity)]
        field_simp [hu0.ne']
    have hg₂_inj : Set.InjOn g₂ (Set.Ioi 0) := fun t₁ _ t₂ _ heq => by
      have h1 := Real.exp_injective (mul_left_cancel₀ (by norm_num : (2 : ℝ) ≠ 0) heq)
      linarith
    have hg₂' : ∀ t ∈ Set.Ioi (0 : ℝ), HasDerivWithinAt g₂ (-4 * Real.exp (-2 * t)) (Set.Ioi 0) t :=
      fun t _ => ((((hasDerivAt_id t).const_mul (-2)).exp.const_mul 2).congr_deriv
        (by simp only [id_eq]; ring)).hasDerivWithinAt
    rw [← hg₂_img, MeasureTheory.integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hg₂' hg₂_inj K]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
    simp only [smul_eq_mul]
    dsimp only [K, g₂]
    set u : ℝ := 2 * Real.exp (-2 * t)
    have hu : 0 < u := by positivity
    rw [show -4 * Real.exp (-2 * t) = -(2 * u) by dsimp [u]; ring,
      abs_neg, abs_of_pos (by positivity : 0 < 2 * u)]
    have hden_eq : (2 + u) ^ (3 : ℝ) = 64 * Real.exp (-3 * t) * (Real.cosh t) ^ 3 := by
      rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      have h2u : 2 + u = 4 * Real.exp (-t) * Real.cosh t := by
        dsimp [u]
        rw [Real.cosh_eq,
          show Real.exp (-2 * t) = Real.exp (-t) * Real.exp (-t) by rw [← Real.exp_add]; congr 1; ring,
          Real.exp_neg]
        field_simp [(Real.exp_pos t).ne'] ; ring
      rw [h2u, mul_pow, mul_pow,
        show Real.exp (-t) ^ 3 = Real.exp (-3 * t) by
          rw [pow_three, ← Real.exp_add, ← Real.exp_add]; congr 1; ring]
      ring
    have hnum_eq : 2 * u * (2 ^ ((8 : ℝ) / 3) * u ^ ((7 : ℝ) / 3 - 1)) =
        64 * Real.exp (-(14 / 3) * t) := by
      have hu1 : u * u ^ ((7 : ℝ) / 3 - 1) = u ^ ((7 : ℝ) / 3) := by
        rw [Real.rpow_sub hu, Real.rpow_one]
        field_simp [hu.ne']
      calc 2 * u * (2 ^ ((8 : ℝ) / 3) * u ^ ((7 : ℝ) / 3 - 1))
          = 2 * 2 ^ ((8 : ℝ) / 3) * (u * u ^ ((7 : ℝ) / 3 - 1)) := by ring
        _ = 2 * 2 ^ ((8 : ℝ) / 3) * u ^ ((7 : ℝ) / 3) := by rw [hu1]
        _ = 2 * 2 ^ ((8 : ℝ) / 3) * (2 ^ ((7 : ℝ) / 3) * Real.exp (-(14 / 3) * t)) := by
            dsimp [u]
            rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) (Real.exp_pos _).le,
              Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp,
              show -2 * t * ((7 : ℝ) / 3) = -(14 / 3) * t by ring]
        _ = (2 * 2 ^ ((8 : ℝ) / 3) * 2 ^ ((7 : ℝ) / 3)) * Real.exp (-(14 / 3) * t) := by ring
        _ = 64 * Real.exp (-(14 / 3) * t) := by rw [h2pow64]
    rw [hden_eq,
      show 2 * u * (2 ^ ((8 : ℝ) / 3) * (u ^ ((7 : ℝ) / 3 - 1) / (64 * Real.exp (-3 * t) * (Real.cosh t) ^ 3))) =
        (2 * u * (2 ^ ((8 : ℝ) / 3) * u ^ ((7 : ℝ) / 3 - 1))) / (64 * Real.exp (-3 * t) * (Real.cosh t) ^ 3) by ring,
      hnum_eq]
    have hexp_ratio : Real.exp (-(14 / 3) * t) = Real.exp (-3 * t) * Real.exp (-(5 / 3) * t) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hexp_ratio]
    field_simp [(Real.exp_pos (-3 * t)).ne', (pow_pos (Real.cosh_pos t) 3).ne']
  have hint_p : IntegrableOn (fun t : ℝ => Real.exp ((5 / 3) * t) / (Real.cosh t) ^ 3) (Set.Ioi 0) := by
    have hcont : Continuous (fun t : ℝ => Real.exp ((5 / 3) * t) / (Real.cosh t) ^ 3) :=
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).div (Real.continuous_cosh.pow 3)
        fun t => (pow_pos (Real.cosh_pos t) 3).ne'
    refine houter_int.mono' hcont.aestronglyMeasurable ?_
    refine Filter.Eventually.of_forall fun t => ?_
    have hc3 : 0 < (Real.cosh t) ^ 3 := pow_pos (Real.cosh_pos t) 3
    rw [Real.norm_of_nonneg (div_nonneg (Real.exp_pos _).le hc3.le), Real.cosh_eq ((5 / 3) * t)]
    have hle : Real.exp ((5 / 3) * t) ≤ 2 * ((Real.exp ((5 / 3) * t) + Real.exp (-((5 / 3) * t))) / 2) := by
      linarith [Real.exp_pos (-((5 / 3) * t))]
    calc Real.exp ((5 / 3) * t) / (Real.cosh t) ^ 3
        ≤ (2 * ((Real.exp ((5 / 3) * t) + Real.exp (-((5 / 3) * t))) / 2)) / (Real.cosh t) ^ 3 :=
          div_le_div_of_nonneg_right hle hc3.le
      _ = (2 / (Real.cosh t) ^ 3) * ((Real.exp ((5 / 3) * t) + Real.exp (-((5 / 3) * t))) / 2) := by ring
  have hint_m : IntegrableOn (fun t : ℝ => Real.exp (-(5 / 3) * t) / (Real.cosh t) ^ 3) (Set.Ioi 0) := by
    have hcont : Continuous (fun t : ℝ => Real.exp (-(5 / 3) * t) / (Real.cosh t) ^ 3) :=
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).div (Real.continuous_cosh.pow 3)
        fun t => (pow_pos (Real.cosh_pos t) 3).ne'
    refine houter_int.mono' hcont.aestronglyMeasurable ?_
    refine Filter.Eventually.of_forall fun t => ?_
    have hc3 : 0 < (Real.cosh t) ^ 3 := pow_pos (Real.cosh_pos t) 3
    rw [Real.norm_of_nonneg (div_nonneg (Real.exp_pos _).le hc3.le), Real.cosh_eq ((5 / 3) * t)]
    have hle : Real.exp (-(5 / 3) * t) ≤ 2 * ((Real.exp ((5 / 3) * t) + Real.exp (-((5 / 3) * t))) / 2) := by
      rw [show -(5 / 3 : ℝ) * t = -((5 / 3) * t) by ring]
      linarith [Real.exp_pos ((5 / 3) * t)]
    calc Real.exp (-(5 / 3) * t) / (Real.cosh t) ^ 3
        ≤ (2 * ((Real.exp ((5 / 3) * t) + Real.exp (-((5 / 3) * t))) / 2)) / (Real.cosh t) ^ 3 :=
          div_le_div_of_nonneg_right hle hc3.le
      _ = (2 / (Real.cosh t) ^ 3) * ((Real.exp ((5 / 3) * t) + Real.exp (-((5 / 3) * t))) / 2) := by ring
  have heq_K : (∫ t in Set.Ioi (0 : ℝ), (2 / (Real.cosh t) ^ 3) * Real.cosh ((5 / 3) * t)) =
      ∫ u in Set.Ioi (0 : ℝ), K u := by
    rw [hK_split, hleft, hright, ← integral_add hint_m hint_p]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
    rw [Real.cosh_eq ((5 / 3) * t), show -((5 / 3 : ℝ) * t) = -(5 / 3) * t by ring]
    ring
  rw [heq_K]
  dsimp [K]
  rw [integral_const_mul,
    beta_shifted_integral (a := (7 : ℝ) / 3) (b := 3) (by norm_num) (by norm_num)]
  have h2pow4 : (2 : ℝ) ^ ((8 : ℝ) / 3) * (2 : ℝ) ^ ((7 : ℝ) / 3 - 3) = 4 := by
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
      show (8 : ℝ) / 3 + ((7 : ℝ) / 3 - 3) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    norm_num
  have hG73 : Real.Gamma (7 / 3) = (4 / 9 : ℝ) * Real.Gamma (1 / 3) := by
    rw [show (7 / 3 : ℝ) = (4 / 3 : ℝ) + 1 by norm_num, Real.Gamma_add_one (by norm_num),
      show (4 / 3 : ℝ) = (1 / 3 : ℝ) + 1 by norm_num, Real.Gamma_add_one (by norm_num)]
    ring
  have hG3 : Real.Gamma 3 = 2 := by
    rw [show (3 : ℝ) = 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num),
      show (2 : ℝ) = 1 + 1 by norm_num, Real.Gamma_add_one (by norm_num), Real.Gamma_one]
    norm_num
  have hGref : Real.Gamma (1 / 3) * Real.Gamma (2 / 3) = 2 * Real.pi / Real.sqrt 3 := by
    have h := Real.Gamma_mul_Gamma_one_sub (1 / 3 : ℝ)
    rw [show (1 : ℝ) - 1 / 3 = 2 / 3 by norm_num,
      show Real.pi * (1 / 3 : ℝ) = Real.pi / 3 by ring, Real.sin_pi_div_three] at h
    rw [h]
    have hsq : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    field_simp [hsq]
  rw [← mul_assoc, h2pow4, hG73, show (3 : ℝ) - 7 / 3 = 2 / 3 by norm_num, hG3]
  calc 4 * (4 / 9 * Real.Gamma (1 / 3) * Real.Gamma (2 / 3) / 2)
      = (8 / 9 : ℝ) * (Real.Gamma (1 / 3) * Real.Gamma (2 / 3)) := by ring
    _ = (8 / 9 : ℝ) * (2 * Real.pi / Real.sqrt 3) := by rw [hGref]
    _ = 16 * Real.pi / (9 * Real.sqrt 3) := by ring

end RadiationReaction
