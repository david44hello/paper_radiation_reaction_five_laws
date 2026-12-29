-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import RadiationReaction.Defs

open scoped ContDiff RealInnerProductSpace

@[expose] public section

namespace RadiationReaction

/-!
# Concrete Non-Vacuous Witnesses and Definitional Equivalences

Verifies that the core definitions in `RadiationReaction.Defs` are non-vacuous
and agree with standard mathematical objects (e.g., `Matrix.crossProduct`,
non-negativity of `wEffSq`, and explicit non-trivial trajectories for Models 1--3
and vacuum Maxwell fields).
-/

/-- Concrete unit-parameter physical system ($q = m = c = \varepsilon_0 = \hbar = 1$). -/
def unitParams : PhysParams where
  q := 1
  hq := one_ne_zero
  m := 1
  hm := zero_lt_one
  c := 1
  hc := zero_lt_one
  ε₀ := 1
  hε₀ := zero_lt_one
  ℏ := 1
  hℏ := zero_lt_one

/-- Concrete negative-charge physical system ($q = -1, m = c = \varepsilon_0 = \hbar = 1$). -/
def negUnitParams : PhysParams where
  q := -1
  hq := by norm_num
  m := 1
  hm := zero_lt_one
  c := 1
  hc := zero_lt_one
  ε₀ := 1
  hε₀ := zero_lt_one
  ℏ := 1
  hℏ := zero_lt_one

/-- `cross3` agrees componentwise with Mathlib's `Matrix.crossProduct`. -/
theorem cross3_eq_matrix_crossProduct (u v : Vec3) :
    (cross3 u v).ofLp = crossProduct u.ofLp v.ofLp := by
  ext i
  fin_cases i <;> simp [cross3, crossProduct, Matrix.cons_val_zero, Matrix.cons_val_one]

/-- Euclidean squared norm of a `Vec3` in components. -/
theorem norm_sq_vec3 (u : Vec3) : ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]

/-- Euclidean inner product of two `Vec3` vectors in components. -/
theorem inner_vec3 (u v : Vec3) : inner ℝ u v = u 0 * v 0 + u 1 * v 1 + u 2 * v 2 := by
  rw [PiLp.inner_apply]
  simp [Fin.sum_univ_three, mul_comm]

/-- `lorentzGamma P p ≥ 1` for every momentum `p`. -/
theorem one_le_lorentzGamma (P : PhysParams) (p : Vec3) : 1 ≤ lorentzGamma P p := by
  unfold lorentzGamma
  calc (1 : ℝ) = Real.sqrt 1 := by simp
    _ ≤ Real.sqrt (1 + ‖uVec P p‖ ^ 2) := Real.sqrt_le_sqrt (by linarith [sq_nonneg ‖uVec P p‖])

/-- `lorentzGamma P p > 0` for every momentum `p`. -/
theorem lorentzGamma_pos (P : PhysParams) (p : Vec3) : 0 < lorentzGamma P p :=
  lt_of_lt_of_le zero_lt_one (one_le_lorentzGamma P p)

/-- Squared speed relation: $\beta^2 = 1 - \gamma^{-2} = |\mathbf{u}|^2 / \gamma^2$. -/
theorem betaMag_sq (P : PhysParams) (p : Vec3) :
    betaMag P p ^ 2 = 1 - (lorentzGamma P p)⁻¹ ^ 2 := by
  have hγ : 0 < lorentzGamma P p := lorentzGamma_pos P p
  have hγ2 : lorentzGamma P p ^ 2 = 1 + ‖uVec P p‖ ^ 2 := by
    unfold lorentzGamma
    exact Real.sq_sqrt (by positivity)
  have hβ : betaVec P p = (1 / lorentzGamma P p) • uVec P p := by
    unfold betaVec vVec uVec
    rw [smul_smul, smul_smul]
    congr 1
    have hm : P.m ≠ 0 := P.hm.ne'
    have hc : P.c ≠ 0 := P.hc.ne'
    have hγne : lorentzGamma P p ≠ 0 := hγ.ne'
    field_simp
  unfold betaMag
  rw [hβ, norm_smul, Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr hγ), mul_pow, one_div, inv_pow]
  have hγ2ne : lorentzGamma P p ^ 2 ≠ 0 := pow_ne_zero 2 hγ.ne'
  field_simp [hγ2ne]
  linarith

/-- Subluminality: `betaMag P p < 1` for every momentum `p`. -/
theorem betaMag_lt_one (P : PhysParams) (p : Vec3) : betaMag P p < 1 := by
  have hγ : 0 < lorentzGamma P p := lorentzGamma_pos P p
  have hsq : betaMag P p ^ 2 < 1 := by
    rw [betaMag_sq]
    have : 0 < (lorentzGamma P p)⁻¹ ^ 2 := by positivity
    linarith
  have hnn : 0 ≤ betaMag P p := norm_nonneg _
  nlinarith

/-- Exact algebraic non-negativity of `wEffSq`: $|\mathbf{F}_L|^2 - (\mathbf{E}\cdot\boldsymbol{\beta})^2 \ge 0$. -/
theorem wEffSq_nonneg (P : PhysParams) (E B p : Vec3) : 0 ≤ wEffSq P E B p := by
  unfold wEffSq lorentzField
  have h1 : inner ℝ (cross3 (betaVec P p) (P.c • B)) (betaVec P p) = 0 := by
    rw [inner_vec3]
    simp only [cross3, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring
  have h2 : inner ℝ (E + cross3 (betaVec P p) (P.c • B)) (betaVec P p) =
      inner ℝ E (betaVec P p) := by
    rw [inner_add_left, h1, add_zero]
  have hcs := abs_real_inner_le_norm (E + cross3 (betaVec P p) (P.c • B)) (betaVec P p)
  rw [h2] at hcs
  have hβ : ‖betaVec P p‖ ≤ 1 := le_of_lt (betaMag_lt_one P p)
  have h3 : |inner ℝ E (betaVec P p)| ≤ ‖E + cross3 (betaVec P p) (P.c • B)‖ :=
    hcs.trans (mul_le_of_le_one_right (norm_nonneg _) hβ)
  have h4 : (inner ℝ E (betaVec P p)) ^ 2 ≤ ‖E + cross3 (betaVec P p) (P.c • B)‖ ^ 2 := by
    rw [← sq_abs (inner ℝ E (betaVec P p))]
    exact sq_le_sq' (by linarith [abs_nonneg (inner ℝ E (betaVec P p)), norm_nonneg (E + cross3 (betaVec P p) (P.c • B))]) h3
  linarith

/-- `PhiHat` agrees with $\gamma^4 \beta^5$ along any momentum `p`. -/
theorem PhiHat_eq_gamma_pow_four_mul_beta_pow_five (P : PhysParams) (p : Vec3) :
    PhiHat (lorentzGamma P p) = (lorentzGamma P p) ^ 4 * (betaMag P p) ^ 5 := by
  have hγ : 0 < lorentzGamma P p := lorentzGamma_pos P p
  have hβnn : 0 ≤ betaMag P p := norm_nonneg _
  have hsq : lorentzGamma P p ^ 2 - 1 = (lorentzGamma P p * betaMag P p) ^ 2 := by
    rw [mul_pow, betaMag_sq]
    have hγne : lorentzGamma P p ≠ 0 := hγ.ne'
    field_simp [hγne]
  unfold PhiHat
  rw [hsq]
  have hprod_nn : 0 ≤ lorentzGamma P p * betaMag P p := mul_nonneg hγ.le hβnn
  rw [show ((5 : ℝ) / 2) = (1 / 2 : ℝ) * 5 by norm_num, Real.rpow_mul (sq_nonneg _)]
  rw [show ((lorentzGamma P p * betaMag P p) ^ 2) ^ (1 / 2 : ℝ) = lorentzGamma P p * betaMag P p by
    rw [← Real.sqrt_eq_rpow, Real.sqrt_sq hprod_nn]]
  norm_cast
  rw [mul_pow]
  have hγne : lorentzGamma P p ≠ 0 := hγ.ne'
  field_simp [hγne]

/-- `Phi` agrees with $\gamma^4 \beta^3$ along any momentum `p`. -/
theorem Phi_eq_gamma_pow_four_mul_beta_pow_three (P : PhysParams) (p : Vec3) :
    Phi (lorentzGamma P p) = (lorentzGamma P p) ^ 4 * (betaMag P p) ^ 3 := by
  have hγ : 0 < lorentzGamma P p := lorentzGamma_pos P p
  have hβnn : 0 ≤ betaMag P p := norm_nonneg _
  have hsq : lorentzGamma P p ^ 2 - 1 = (lorentzGamma P p * betaMag P p) ^ 2 := by
    rw [mul_pow, betaMag_sq]
    have hγne : lorentzGamma P p ≠ 0 := hγ.ne'
    field_simp [hγne]
  unfold Phi
  rw [hsq]
  have hprod_nn : 0 ≤ lorentzGamma P p * betaMag P p := mul_nonneg hγ.le hβnn
  rw [show ((3 : ℝ) / 2) = (1 / 2 : ℝ) * 3 by norm_num, Real.rpow_mul (sq_nonneg _)]
  rw [show ((lorentzGamma P p * betaMag P p) ^ 2) ^ (1 / 2 : ℝ) = lorentzGamma P p * betaMag P p by
    rw [← Real.sqrt_eq_rpow, Real.sqrt_sq hprod_nn]]
  norm_cast
  rw [mul_pow]
  ring

/-- Non-vacuous moving witness: uniform rectilinear motion with nonzero velocity $\mathbf{p}(t) = \hat{\mathbf{x}}$
($\gamma = \sqrt{2} > 1$) in zero fields satisfies Model 1, Model 2, and Model 3 simultaneously. -/
theorem witness_rectilinear_moving :
    let E : Vec3 → ℝ → Vec3 := fun _ _ => 0
    let B : Vec3 → ℝ → Vec3 := fun _ _ => 0
    let p : ℝ → Vec3 := fun _ => eX
    let x : ℝ → Vec3 := fun t => t • vVec unitParams eX
    IsModel1Solution unitParams E B 0 1 x p ∧
    IsModel2Solution unitParams Set.univ E B 0 1 x p ∧
    IsModel3Solution unitParams E B 0 1 x p ∧
    lorentzGamma unitParams (p 0) = Real.sqrt 2 := by
  dsimp only
  have hx_deriv : ∀ t : ℝ, HasDerivAt (fun s : ℝ => s • vVec unitParams eX) (vVec unitParams eX) t := by
    intro t
    simpa using (hasDerivAt_id t).smul_const (vVec unitParams eX)
  have hP0 : P_rad unitParams 0 0 eX = 0 := by
    simp [P_rad, wEffSq, lorentzField, cross3]
  have hFL0 : lorentzField unitParams 0 0 eX = 0 := by
    ext i; fin_cases i <;> simp [lorentzField, cross3]
  have hFderiv0 : ∀ t : ℝ, F_LL_deriv unitParams (fun _ _ => 0) (fun _ _ => 0)
      (t • vVec unitParams eX) eX t = 0 := by
    intro t
    have hf0 : totalDerivField (fun _ _ => (0 : Vec3)) (t • vVec unitParams eX)
        (vVec unitParams eX) t = 0 := by
      unfold totalDerivField
      simp
    ext i; fin_cases i <;> simp [F_LL_deriv, hf0, cross3]
  have hFquad0 : F_LL_quad unitParams 0 0 eX = 0 := by
    have hwe0 : wEffSq unitParams 0 0 eX = 0 := by
      simp [wEffSq, lorentzField, cross3]
    ext i; fin_cases i <;> simp [F_LL_quad, hFL0, hwe0, cross3]
  have hγ : lorentzGamma unitParams eX = Real.sqrt 2 := by
    unfold lorentzGamma uVec unitParams
    rw [one_mul, div_self one_ne_zero, one_smul, norm_sq_vec3]
    norm_num [eX]
  refine ⟨?_, ?_, ?_, hγ⟩
  · refine ⟨zero_le_one, ?_, contDiffOn_const, continuousOn_const, continuousOn_const, ?_, ?_⟩
    · exact (contDiff_id.smul contDiff_const).contDiffOn
    · intro t _; exact (hx_deriv t).hasDerivWithinAt
    · intro t _
      have hrhs : (unitParams.q • ((0 : Vec3) + cross3 (vVec unitParams eX) 0) -
          (P_rad unitParams 0 0 eX / unitParams.c ^ 2) • vVec unitParams eX) = 0 := by
        rw [hP0]; ext i; fin_cases i <;> simp [cross3]
      rw [hrhs]
      exact (hasDerivAt_const t eX).hasDerivWithinAt
  · refine ⟨zero_le_one, isOpen_univ, fun _ _ => trivial,
      fun _ _ _ _ => contDiffAt_const, fun _ _ _ _ => contDiffAt_const, ?_, ?_⟩
    · intro t _; exact (hx_deriv t).hasDerivWithinAt
    · intro t _
      have hrhs : (V_LL unitParams (fun _ _ => 0) (fun _ _ => 0)
          (t • vVec unitParams eX, eX) t).2 = 0 := by
        simp [V_LL, hFL0, hFderiv0 t, hFquad0]
      rw [hrhs]
      exact (hasDerivAt_const t eX).hasDerivWithinAt
  · refine ⟨zero_le_one, ?_, contDiffOn_const, continuousOn_const, continuousOn_const, ?_, ?_⟩
    · exact (contDiff_id.smul contDiff_const).contDiffOn
    · intro t _; exact (hx_deriv t).hasDerivWithinAt
    · intro t _
      have hrhs : (unitParams.q • ((0 : Vec3) + cross3 (vVec unitParams eX) 0) -
          (gaunt (chiParam unitParams 0 0 eX) * P_rad unitParams 0 0 eX / unitParams.c ^ 2) •
            vVec unitParams eX) = 0 := by
        rw [hP0]; ext i; fin_cases i <;> simp [cross3]
      rw [hrhs]
      exact (hasDerivAt_const t eX).hasDerivWithinAt

/-- Non-vacuous vacuum Maxwell wave witness: $\mathbf{E} = \cos(t - z)\hat{\mathbf{x}}$,
$\mathbf{B} = \cos(t - z)\hat{\mathbf{y}}$ satisfies vacuum Maxwell equations everywhere
with $\mathbf{A}_- = \mathbf{0}$ and $\mathbf{A}_+ \neq \mathbf{0}$ at $(0, 0)$. -/
theorem witness_vacuum_plane_wave :
    let E : Vec3 → ℝ → Vec3 := fun x t => Real.cos (t - x 2) • eX
    let B : Vec3 → ℝ → Vec3 := fun x t => Real.cos (t - x 2) • eY
    (∀ x t, SatisfiesMaxwellAt unitParams E B (fun _ _ => 0) (fun _ _ => 0) x t) ∧
    (∀ x t, A_minus unitParams (E x t) (B x t) = 0) ∧
    A_plus unitParams (E 0 0) (B 0 0) ≠ 0 := by
  dsimp only
  -- Helper: fderiv of fun y => cos (t - y 2) • v
  have hfderiv_wave : ∀ (v : Vec3) (x : Vec3) (t : ℝ) (h : Vec3),
      fderiv ℝ (fun y : Vec3 => Real.cos (t - y 2) • v) x h =
        (Real.sin (t - x 2) * h 2) • v := by
    intro v x t h
    let pr2 : Vec3 →L[ℝ] ℝ := EuclideanSpace.proj (2 : Fin 3)
    have hproj : HasFDerivAt (fun y : Vec3 => y 2) pr2 x := pr2.hasFDerivAt
    have hsub : HasFDerivAt (fun y : Vec3 => t - y 2) (-pr2) x := hproj.const_sub t
    have hcos : HasFDerivAt (fun y : Vec3 => Real.cos (t - y 2))
        ((-Real.sin (t - x 2)) • (-pr2)) x := by
      simpa [Function.comp_def] using (Real.hasDerivAt_cos (t - x 2)).comp_hasFDerivAt x hsub
    have hsmul : HasFDerivAt (fun y : Vec3 => Real.cos (t - y 2) • v)
        (((-Real.sin (t - x 2)) • (-pr2)).smulRight v) x :=
      hcos.smul_const v
    rw [hsmul.fderiv]
    simp [ContinuousLinearMap.smulRight_apply, pr2, EuclideanSpace.proj]
  have hdiv_wave : ∀ (v : Vec3) (x : Vec3) (t : ℝ),
      spatialDiv (fun y => Real.cos (t - y 2) • v) x = Real.sin (t - x 2) * v 2 := by
    intro v x t
    unfold spatialDiv
    let b := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
    rw [LinearMap.trace_eq_matrix_trace ℝ b]
    simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_three, LinearMap.toMatrix_apply,
      ContinuousLinearMap.coe_coe, b, OrthonormalBasis.coe_toBasis,
      OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_apply,
      EuclideanSpace.basisFun_repr]
    rw [hfderiv_wave, hfderiv_wave, hfderiv_wave]
    simp
  have hdt_wave : ∀ (v : Vec3) (x : Vec3) (t : ℝ),
      timeDeriv (fun y s => Real.cos (s - y 2) • v) x t = (-Real.sin (t - x 2)) • v := by
    intro v x t
    unfold timeDeriv
    have h1 : HasDerivAt (fun s : ℝ => s - x 2) 1 t := (hasDerivAt_id t).sub_const (x 2)
    have h2 : HasDerivAt (fun s : ℝ => Real.cos (s - x 2)) (-Real.sin (t - x 2)) t := by
      simpa using h1.cos
    exact (h2.smul_const v).deriv
  refine ⟨?_, ?_, ?_⟩
  · intro x t
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hdiv_wave]; simp [eX]
    · rw [hdiv_wave]; simp [eY]
    · rw [hdt_wave]
      ext i; fin_cases i <;>
        simp [spatialCurl, hfderiv_wave, eX, eY, eZ]
    · rw [hdt_wave]
      ext i; fin_cases i <;>
        simp [spatialCurl, hfderiv_wave, unitParams, eX, eY, eZ]
  · intro x t
    ext i; fin_cases i <;>
      simp [A_minus, perpZ, cross3, unitParams, eX, eY, eZ, PiLp.toLp_apply]
  · intro h
    have h0 := congr_arg (fun v : Vec3 => v 0) h
    simp [A_plus, perpZ, cross3, unitParams, eX, eY, eZ, PiLp.toLp_apply] at h0

end RadiationReaction
