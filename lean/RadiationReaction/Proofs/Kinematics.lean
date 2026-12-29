-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import RadiationReaction.Defs
public import RadiationReaction.Witnesses
public import RadiationReaction.Proofs.LemmaBallCurv

open scoped ContDiff RealInnerProductSpace
open Filter Topology

@[expose] public section

namespace RadiationReaction

/-!
# Shared Kinematics, Vector Algebra, Energy Identities, and Arc-Length Reparametrization

Reusable building blocks for Theorems 1--5.
-/

/-! ### `PhysParams` Positivity and Scaling Relations -/

namespace PhysParams

variable (P : PhysParams)

theorem q_abs_pos : 0 < |P.q| := abs_pos.mpr P.hq

theorem r_q_pos : 0 < P.r_q := by
  unfold r_q
  have hq2 : 0 < P.q ^ 2 := sq_pos_of_ne_zero P.hq
  have hm := P.hm; have hc := P.hc; have hε := P.hε₀; have hpi := Real.pi_pos
  positivity

theorem τ₀_pos : 0 < P.τ₀ := by
  unfold τ₀
  have hr := P.r_q_pos; have hc := P.hc
  positivity

theorem α_q_pos : 0 < P.α_q := by
  unfold α_q
  have hq2 : 0 < P.q ^ 2 := sq_pos_of_ne_zero P.hq
  have hℏ := P.hℏ; have hc := P.hc; have hε := P.hε₀; have hpi := Real.pi_pos
  positivity

theorem lambda_C_pos : 0 < P.lambda_C := by
  unfold lambda_C
  have hℏ := P.hℏ; have hm := P.hm; have hc := P.hc
  positivity

theorem E_S_pos : 0 < P.E_S := by
  unfold E_S
  have hq := P.q_abs_pos; have hℏ := P.hℏ; have hm := P.hm; have hc := P.hc
  positivity

theorem B_S_pos : 0 < P.B_S := div_pos P.E_S_pos P.hc

theorem E_burn_pos : 0 < P.E_burn := by
  unfold E_burn
  have hm := P.hm; have hc := P.hc; have hα := P.α_q_pos
  positivity

theorem sgn_q_sq : P.sgn_q ^ 2 = 1 := by
  unfold sgn_q
  rw [div_pow, sq_abs, div_self (pow_ne_zero 2 P.hq)]

theorem abs_sgn_q : |P.sgn_q| = 1 := by
  unfold sgn_q
  rw [abs_div, abs_abs, div_self P.q_abs_pos.ne']

theorem sgn_q_mul_abs : P.sgn_q * |P.q| = P.q := by
  unfold sgn_q
  exact div_mul_cancel₀ P.q P.q_abs_pos.ne'

theorem r_q_eq_alpha_mul_lambda_C : P.r_q = P.α_q * P.lambda_C := by
  unfold r_q α_q lambda_C
  have hm := P.hm.ne'; have hc := P.hc.ne'; have hε := P.hε₀.ne'
  have hℏ := P.hℏ.ne'; have hpi := Real.pi_pos.ne'
  field_simp

theorem τ₀_eq_two_thirds_r_q_div_c : P.τ₀ = (2 / 3 : ℝ) * (P.r_q / P.c) := by
  unfold τ₀; ring

theorem γ_curv_pow_four {E₀ R : ℝ} (hE₀ : 0 ≤ E₀) (_hR : 0 ≤ R) :
    (gamma_curv P E₀ R) ^ 4 = 3 * (4 * Real.pi * P.ε₀) * E₀ * R ^ 2 / (2 * |P.q|) := by
  unfold gamma_curv
  have hnn : 0 ≤ 3 * (4 * Real.pi * P.ε₀) * E₀ * R ^ 2 / (2 * |P.q|) := by
    have hq := P.q_abs_pos; have hε := P.hε₀; have hpi := Real.pi_pos
    positivity
  rw [← Real.rpow_natCast, ← Real.rpow_mul hnn]
  norm_num

theorem γ_curv_pow_four_eq_calE {E₀ R : ℝ} (hE₀ : 0 ≤ E₀) (hR : 0 ≤ R) :
    (gamma_curv P E₀ R) ^ 4 = 3 * (|P.q| * E₀ / (P.m * P.c ^ 2)) * R ^ 2 / (2 * P.r_q) := by
  rw [P.γ_curv_pow_four hE₀ hR]
  unfold r_q
  have hq : |P.q| ≠ 0 := P.q_abs_pos.ne'
  have hm := P.hm.ne'; have hc := P.hc.ne'; have hε := P.hε₀.ne'; have hpi := Real.pi_pos.ne'
  have hq2 : P.q ^ 2 = |P.q| ^ 2 := (sq_abs P.q).symm
  rw [hq2]
  field_simp

theorem gamma_curv_pos {E₀ R : ℝ} (hE₀ : 0 < E₀) (hR : 0 < R) : 0 < gamma_curv P E₀ R := by
  unfold gamma_curv
  apply Real.rpow_pos_of_pos
  have hq := P.q_abs_pos; have hε := P.hε₀; have hpi := Real.pi_pos
  positivity

theorem Delta_lin_pos {E₀ R : ℝ} (hE₀ : 0 < E₀) (hR : 0 < R) : 0 < Delta_lin P E₀ R := by
  unfold Delta_lin
  have hq := P.q_abs_pos; have hm := P.hm; have hc := P.hc
  positivity

theorem eps_E_nonneg {E₀ : ℝ} (hE₀ : 0 ≤ E₀) : 0 ≤ eps_E P E₀ := by
  unfold eps_E
  have hτ := P.τ₀_pos; have hq := P.q_abs_pos; have hm := P.hm; have hc := P.hc
  positivity

theorem eps_B_nonneg {B₀ : ℝ} (hB₀ : 0 ≤ B₀) : 0 ≤ eps_B P B₀ := by
  unfold eps_B
  have hτ := P.τ₀_pos; have hq := P.q_abs_pos; have hm := P.hm
  positivity

theorem eps_E_eq_ratio {E₀ R : ℝ} (hE₀ : 0 < E₀) (hR : 0 < R) :
    eps_E P E₀ = (Delta_lin P E₀ R) ^ 2 / (4 * (gamma_curv P E₀ R) ^ 4) := by
  rw [P.γ_curv_pow_four_eq_calE hE₀.le hR.le]
  unfold eps_E Delta_lin τ₀
  have hq := P.q_abs_pos.ne'; have hm := P.hm.ne'; have hc := P.hc.ne'
  have hr := P.r_q_pos.ne'; have hE := hE₀.ne'; have hRne := hR.ne'
  field_simp
  ring

end PhysParams

/-! ### 3D Cross Product and `Vec3` Identities -/

theorem cross3_self (u : Vec3) : cross3 u u = 0 := by
  ext i; fin_cases i <;> simp [cross3, PiLp.toLp_apply] <;> ring

theorem cross3_anticomm (u v : Vec3) : cross3 u v = -cross3 v u := by
  ext i; fin_cases i <;> simp [cross3, PiLp.toLp_apply] <;> ring

theorem cross3_zero_left (v : Vec3) : cross3 0 v = 0 := by
  ext i; fin_cases i <;> simp [cross3, PiLp.toLp_apply]

theorem cross3_zero_right (u : Vec3) : cross3 u 0 = 0 := by
  ext i; fin_cases i <;> simp [cross3, PiLp.toLp_apply]

theorem cross3_add_left (u v w : Vec3) : cross3 (u + v) w = cross3 u w + cross3 v w := by
  ext i; fin_cases i <;> simp [cross3, PiLp.toLp_apply] <;> ring

theorem cross3_add_right (u v w : Vec3) : cross3 u (v + w) = cross3 u v + cross3 u w := by
  ext i; fin_cases i <;> simp [cross3, PiLp.toLp_apply] <;> ring

theorem cross3_sub_left (u v w : Vec3) : cross3 (u - v) w = cross3 u w - cross3 v w := by
  ext i; fin_cases i <;> simp [cross3, PiLp.toLp_apply] <;> ring

theorem cross3_sub_right (u v w : Vec3) : cross3 u (v - w) = cross3 u v - cross3 u w := by
  ext i; fin_cases i <;> simp [cross3, PiLp.toLp_apply] <;> ring

theorem cross3_smul_left (a : ℝ) (u v : Vec3) : cross3 (a • u) v = a • cross3 u v := by
  ext i; fin_cases i <;> simp [cross3, PiLp.toLp_apply] <;> ring

theorem cross3_smul_right (a : ℝ) (u v : Vec3) : cross3 u (a • v) = a • cross3 u v := by
  ext i; fin_cases i <;> simp [cross3, PiLp.toLp_apply] <;> ring

theorem inner_cross3_self_left (u v : Vec3) : inner ℝ u (cross3 u v) = 0 := by
  rw [inner_vec3]; simp [cross3, PiLp.toLp_apply]; ring

theorem inner_cross3_self_right (u v : Vec3) : inner ℝ v (cross3 u v) = 0 := by
  rw [inner_vec3]; simp [cross3, PiLp.toLp_apply]; ring

theorem inner_cross3_left_self (u v : Vec3) : inner ℝ (cross3 u v) u = 0 := by
  rw [real_inner_comm]; exact inner_cross3_self_left u v

theorem inner_cross3_right_self (u v : Vec3) : inner ℝ (cross3 u v) v = 0 := by
  rw [real_inner_comm]; exact inner_cross3_self_right u v

/-- Lagrange identity: `‖u × v‖² + ⟪u, v⟫² = ‖u‖² ‖v‖²`. -/
theorem norm_cross3_sq_add_inner_sq (u v : Vec3) :
    ‖cross3 u v‖ ^ 2 + (inner ℝ u v) ^ 2 = ‖u‖ ^ 2 * ‖v‖ ^ 2 := by
  rw [norm_sq_vec3, norm_sq_vec3, norm_sq_vec3, inner_vec3]
  simp only [cross3, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

theorem norm_cross3_le (u v : Vec3) : ‖cross3 u v‖ ≤ ‖u‖ * ‖v‖ := by
  have h := norm_cross3_sq_add_inner_sq u v
  have hsq : ‖cross3 u v‖ ^ 2 ≤ (‖u‖ * ‖v‖) ^ 2 := by
    rw [mul_pow]; linarith [sq_nonneg (inner ℝ u v)]
  exact le_of_sq_le_sq hsq (mul_nonneg (norm_nonneg u) (norm_nonneg v))

/-- Vector triple product (BAC-CAB): `(u × v) × w = ⟪u, w⟫ • v - ⟪v, w⟫ • u`. -/
theorem cross3_cross3_left (u v w : Vec3) :
    cross3 (cross3 u v) w = (inner ℝ u w) • v - (inner ℝ v w) • u := by
  ext i; fin_cases i <;>
    simp [cross3, inner_vec3, PiLp.toLp_apply] <;> ring

/-- Scalar triple product cyclic identity: `⟪u, v × w⟫ = ⟪v, w × u⟫`. -/
theorem inner_cross3_cycle (u v w : Vec3) :
    inner ℝ u (cross3 v w) = inner ℝ v (cross3 w u) := by
  rw [inner_vec3, inner_vec3]
  simp [cross3, PiLp.toLp_apply]; ring

/-! ### Relativistic Kinematics Helpers -/

theorem lorentzGamma_sq (P : PhysParams) (p : Vec3) :
    (lorentzGamma P p) ^ 2 = 1 + ‖uVec P p‖ ^ 2 := by
  unfold lorentzGamma
  exact Real.sq_sqrt (by positivity)

theorem norm_uVec_sq (P : PhysParams) (p : Vec3) :
    ‖uVec P p‖ ^ 2 = (lorentzGamma P p) ^ 2 - 1 := by
  linarith [lorentzGamma_sq P p]

theorem betaVec_eq_uVec_div_gamma (P : PhysParams) (p : Vec3) :
    betaVec P p = (1 / lorentzGamma P p) • uVec P p := by
  unfold betaVec vVec uVec
  rw [smul_smul, smul_smul]
  congr 1
  have hm := P.hm.ne'; have hc := P.hc.ne'; have hγ := (lorentzGamma_pos P p).ne'
  field_simp

theorem vVec_eq_c_smul_betaVec (P : PhysParams) (p : Vec3) :
    vVec P p = P.c • betaVec P p := by
  unfold betaVec
  rw [smul_smul, mul_one_div_cancel P.hc.ne', one_smul]

theorem norm_vVec_eq (P : PhysParams) (p : Vec3) :
    ‖vVec P p‖ = P.c * betaMag P p := by
  rw [vVec_eq_c_smul_betaVec, norm_smul, Real.norm_eq_abs, abs_of_pos P.hc]
  rfl

theorem norm_uVec_eq (P : PhysParams) (p : Vec3) :
    ‖uVec P p‖ = lorentzGamma P p * betaMag P p := by
  have hγ := lorentzGamma_pos P p
  have hβ := betaVec_eq_uVec_div_gamma P p
  unfold betaMag
  rw [hβ, norm_smul, Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr hγ)]
  field_simp [hγ.ne']

theorem p_eq_gamma_m_v (P : PhysParams) (p : Vec3) :
    p = (lorentzGamma P p * P.m) • vVec P p := by
  unfold vVec
  rw [smul_smul]
  have hne : lorentzGamma P p * P.m ≠ 0 := mul_ne_zero (lorentzGamma_pos P p).ne' P.hm.ne'
  rw [mul_one_div_cancel hne, one_smul]

theorem norm_p_eq (P : PhysParams) (p : Vec3) :
    ‖p‖ = lorentzGamma P p * P.m * P.c * betaMag P p := by
  conv_lhs => rw [p_eq_gamma_m_v P p]
  rw [norm_smul, norm_vVec_eq, Real.norm_eq_abs,
      abs_of_pos (mul_pos (lorentzGamma_pos P p) P.hm)]
  ring

theorem betaMag_pos_iff (P : PhysParams) (p : Vec3) :
    0 < betaMag P p ↔ 1 < lorentzGamma P p := by
  have hγ := one_le_lorentzGamma P p
  have hγp := lorentzGamma_pos P p
  have hsq := betaMag_sq P p
  have hnn : 0 ≤ betaMag P p := norm_nonneg _
  constructor
  · intro hpos
    by_contra hle
    have h1 : lorentzGamma P p = 1 := le_antisymm (not_lt.mp hle) hγ
    rw [h1] at hsq
    norm_num at hsq
    linarith [hsq]
  · intro hgt
    have hinv : (lorentzGamma P p)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hgt
    have hinv2 : (lorentzGamma P p)⁻¹ ^ 2 < 1 := by nlinarith [inv_nonneg.mpr hγp.le]
    have hβ2 : 0 < betaMag P p ^ 2 := by linarith
    by_contra hle
    have h0 : betaMag P p = 0 := le_antisymm (not_lt.mp hle) hnn
    rw [h0] at hβ2; norm_num at hβ2

theorem p_ne_zero_iff (P : PhysParams) (p : Vec3) :
    p ≠ 0 ↔ 0 < betaMag P p := by
  rw [← norm_pos_iff, norm_p_eq]
  have h1 : 0 < lorentzGamma P p * P.m * P.c := by
    have hγ := lorentzGamma_pos P p; have hm := P.hm; have hc := P.hc; positivity
  constructor
  · intro h; nlinarith [norm_nonneg (betaVec P p)]
  · intro h; exact mul_pos h1 h

theorem wEff_nonneg (P : PhysParams) (E B p : Vec3) : 0 ≤ wEff P E B p :=
  Real.sqrt_nonneg _

theorem wEff_sq (P : PhysParams) (E B p : Vec3) : (wEff P E B p) ^ 2 = wEffSq P E B p :=
  Real.sq_sqrt (wEffSq_nonneg P E B p)

theorem P_rad_nonneg (P : PhysParams) (E B p : Vec3) : 0 ≤ P_rad P E B p := by
  unfold P_rad
  have hτ := P.τ₀_pos; have hm := P.hm; have hq2 : 0 ≤ P.q ^ 2 := sq_nonneg _
  have hγ2 : 0 ≤ (lorentzGamma P p) ^ 2 := sq_nonneg _
  have hw := wEffSq_nonneg P E B p
  positivity

/-- Decomposition of `wEffSq` into parallel and perpendicular parts when `β > 0`. -/
theorem wEffSq_decomp (P : PhysParams) (E B p : Vec3) (hβ : 0 < betaMag P p) :
    let bhat := (betaMag P p)⁻¹ • betaVec P p
    let w_perp := E - (inner ℝ E bhat) • bhat + cross3 (betaVec P p) (P.c • B)
    wEffSq P E B p = (inner ℝ E bhat) ^ 2 / (lorentzGamma P p) ^ 2 + ‖w_perp‖ ^ 2 := by
  intro bhat w_perp
  have hβne : betaMag P p ≠ 0 := hβ.ne'
  have hbhat_norm : ‖bhat‖ = 1 := by
    dsimp only [bhat]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hβ)]
    exact inv_mul_cancel₀ hβne
  have hbhat_sq : inner ℝ bhat bhat = 1 := by
    rw [real_inner_self_eq_norm_sq, hbhat_norm, one_pow]
  have hβ_eq : betaVec P p = (betaMag P p) • bhat := by
    dsimp only [bhat]; rw [smul_smul, mul_inv_cancel₀ hβne, one_smul]
  have horth : inner ℝ w_perp bhat = 0 := by
    dsimp only [w_perp]
    rw [inner_add_left, inner_sub_left, real_inner_smul_left, hbhat_sq, mul_one, sub_self, zero_add]
    rw [hβ_eq, cross3_smul_left, real_inner_smul_left, inner_cross3_left_self, mul_zero]
  have hFL : lorentzField P E B p = (inner ℝ E bhat) • bhat + w_perp := by
    unfold lorentzField; dsimp only [w_perp]; abel
  have hFL_sq : ‖lorentzField P E B p‖ ^ 2 = (inner ℝ E bhat) ^ 2 + ‖w_perp‖ ^ 2 := by
    have h1 : inner ℝ ((inner ℝ E bhat) • bhat) w_perp = 0 := by
      rw [real_inner_smul_left, real_inner_comm w_perp bhat, horth, mul_zero]
    rw [hFL, norm_add_sq_real, h1, norm_smul, Real.norm_eq_abs, hbhat_norm, mul_one, sq_abs]
    ring
  have hEβ : inner ℝ E (betaVec P p) = betaMag P p * inner ℝ E bhat := by
    rw [hβ_eq, inner_smul_right]
  unfold wEffSq
  rw [hFL_sq, hEβ, mul_pow, betaMag_sq]
  have hγne : lorentzGamma P p ≠ 0 := (lorentzGamma_pos P p).ne'
  field_simp [hγne]
  ring

theorem wEffSq_ge_wPerp_sq (P : PhysParams) (E B p : Vec3) (hβ : 0 < betaMag P p) :
    let bhat := (betaMag P p)⁻¹ • betaVec P p
    let w_perp := E - (inner ℝ E bhat) • bhat + cross3 (betaVec P p) (P.c • B)
    ‖w_perp‖ ^ 2 ≤ wEffSq P E B p := by
  intro bhat w_perp
  rw [wEffSq_decomp P E B p hβ]
  have hnn : 0 ≤ (inner ℝ E bhat) ^ 2 / (lorentzGamma P p) ^ 2 := by positivity
  linarith

/-! ### Derivatives of `lorentzGamma` and Model 1--3 Energy Balances -/

/-- Differentiability and exact derivative of `t ↦ lorentzGamma P (p t)`:
`dγ/dt = ⟪vVec P (p t), p'(t)⟫ / (m c²) = ⟪betaVec P (p t), p'(t)⟫ / (m c)`. -/
theorem hasDerivWithinAt_lorentzGamma (P : PhysParams) {p : ℝ → Vec3} {p' : Vec3}
    {s : Set ℝ} {t : ℝ} (hp : HasDerivWithinAt p p' s t) :
    HasDerivWithinAt (fun τ => lorentzGamma P (p τ))
      (inner ℝ (betaVec P (p t)) p' / (P.m * P.c)) s t := by
  have hu : HasDerivWithinAt (fun τ => uVec P (p τ)) ((1 / (P.m * P.c)) • p') s t := by
    unfold uVec
    exact hp.const_smul (1 / (P.m * P.c))
  have hu_sq : HasDerivWithinAt (fun τ => ‖uVec P (p τ)‖ ^ 2)
      (2 * inner ℝ (uVec P (p t)) ((1 / (P.m * P.c)) • p')) s t := by
    have hinner := hu.inner ℝ hu
    have heq : (fun τ => ‖uVec P (p τ)‖ ^ 2) = (fun τ => inner ℝ (uVec P (p τ)) (uVec P (p τ))) := by
      ext τ; exact (real_inner_self_eq_norm_sq _).symm
    rw [heq]
    refine hinner.congr_deriv ?_
    rw [real_inner_comm ((1 / (P.m * P.c)) • p') (uVec P (p t))]
    ring
  have hadd : HasDerivWithinAt (fun τ => 1 + ‖uVec P (p τ)‖ ^ 2)
      (2 * inner ℝ (uVec P (p t)) ((1 / (P.m * P.c)) • p')) s t :=
    hu_sq.const_add 1
  have hpos : 1 + ‖uVec P (p t)‖ ^ 2 ≠ 0 := by positivity
  have hsqrt := hadd.sqrt hpos
  refine hsqrt.congr_deriv ?_
  rw [inner_smul_right, betaVec_eq_uVec_div_gamma, inner_smul_left]
  change 2 * (1 / (P.m * P.c) * inner ℝ (uVec P (p t)) p') / (2 * lorentzGamma P (p t)) =
    (1 / lorentzGamma P (p t)) * inner ℝ (uVec P (p t)) p' / (P.m * P.c)
  have hm := P.hm.ne'; have hc := P.hc.ne'; have hγ := (lorentzGamma_pos P (p t)).ne'
  field_simp

/-- Exact Model 1 energy balance:
`dγ/dt = (q / (m c)) ⟪E, β⟫ - β² P_rad / (m c²)`. -/
theorem model1_gamma_deriv (P : PhysParams) {E B : Vec3 → ℝ → Vec3} {t₀ t₁ : ℝ}
    {x p : ℝ → Vec3} (hsol : IsModel1Solution P E B t₀ t₁ x p)
    {t : ℝ} (ht : t ∈ Set.Icc t₀ t₁) :
    HasDerivWithinAt (fun τ => lorentzGamma P (p τ))
      ((P.q / (P.m * P.c)) * inner ℝ (E (x t) t) (betaVec P (p t)) -
        (betaMag P (p t)) ^ 2 * P_rad P (E (x t) t) (B (x t) t) (p t) / (P.m * P.c ^ 2))
      (Set.Icc t₀ t₁) t := by
  have h := hasDerivWithinAt_lorentzGamma P (hsol.hp_deriv t ht)
  refine h.congr_deriv ?_
  rw [inner_sub_right, real_inner_smul_right, inner_add_right, vVec_eq_c_smul_betaVec,
      cross3_smul_left, real_inner_smul_right, inner_cross3_self_left, mul_zero, add_zero,
      real_inner_smul_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
      real_inner_comm (E (x t) t) (betaVec P (p t))]
  unfold betaMag
  have hm := P.hm.ne'; have hc := P.hc.ne'
  field_simp

/-- Exact Model 3 energy balance:
`dγ/dt = (q / (m c)) ⟪E, β⟫ - β² g(χ) P_rad / (m c²)`. -/
theorem model3_gamma_deriv (P : PhysParams) {E B : Vec3 → ℝ → Vec3} {t₀ t₁ : ℝ}
    {x p : ℝ → Vec3} (hsol : IsModel3Solution P E B t₀ t₁ x p)
    {t : ℝ} (ht : t ∈ Set.Icc t₀ t₁) :
    HasDerivWithinAt (fun τ => lorentzGamma P (p τ))
      ((P.q / (P.m * P.c)) * inner ℝ (E (x t) t) (betaVec P (p t)) -
        (betaMag P (p t)) ^ 2 * gaunt (chiParam P (E (x t) t) (B (x t) t) (p t)) *
          P_rad P (E (x t) t) (B (x t) t) (p t) / (P.m * P.c ^ 2))
      (Set.Icc t₀ t₁) t := by
  have h := hasDerivWithinAt_lorentzGamma P (hsol.hp_deriv t ht)
  refine h.congr_deriv ?_
  rw [inner_sub_right, real_inner_smul_right, inner_add_right, vVec_eq_c_smul_betaVec,
      cross3_smul_left, real_inner_smul_right, inner_cross3_self_left, mul_zero, add_zero,
      real_inner_smul_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
      real_inner_comm (E (x t) t) (betaVec P (p t))]
  unfold betaMag
  have hm := P.hm.ne'; have hc := P.hc.ne'
  field_simp

/-! ### Unit-Tangent Derivative and Curvature Formula for Any `C^1` Momentum Trajectory -/

/-- Exact derivative of the unit tangent `tvec(t) = ‖p(t)‖⁻¹ • p(t)` whenever `p(t) ≠ 0`:
`tvec'(t) = ‖p(t)‖⁻¹ • (p'(t) - ⟪p'(t), tvec(t)⟫ • tvec(t))`. -/
theorem hasDerivWithinAt_unit_tangent {p : ℝ → Vec3} {p' : Vec3} {s : Set ℝ} {t : ℝ}
    (hp : HasDerivWithinAt p p' s t) (hpnz : p t ≠ 0) :
    let u := ‖p t‖⁻¹ • p t
    HasDerivWithinAt (fun τ => ‖p τ‖⁻¹ • p τ)
      (‖p t‖⁻¹ • (p' - (inner ℝ p' u) • u)) s t := by
  intro u
  have hnorm_pos : 0 < ‖p t‖ := norm_pos_iff.mpr hpnz
  have hnorm_sq : HasDerivWithinAt (fun τ => ‖p τ‖ ^ 2) (2 * inner ℝ (p t) p') s t := by
    have hinner := hp.inner ℝ hp
    have heq : (fun τ => ‖p τ‖ ^ 2) = (fun τ => inner ℝ (p τ) (p τ)) := by
      ext τ; exact (real_inner_self_eq_norm_sq _).symm
    rw [heq]
    refine hinner.congr_deriv ?_
    rw [real_inner_comm p' (p t)]; ring
  have hnorm : HasDerivWithinAt (fun τ => ‖p τ‖) (inner ℝ (p t) p' / ‖p t‖) s t := by
    have hsqrt := hnorm_sq.sqrt (pow_ne_zero 2 hnorm_pos.ne')
    have heq : (fun τ => Real.sqrt (‖p τ‖ ^ 2)) = (fun τ => ‖p τ‖) := by
      ext τ; exact Real.sqrt_sq (norm_nonneg _)
    rw [heq] at hsqrt
    refine hsqrt.congr_deriv ?_
    rw [Real.sqrt_sq hnorm_pos.le]
    have hn : ‖p t‖ ≠ 0 := hnorm_pos.ne'
    field_simp
  have hinv : HasDerivWithinAt (fun τ => ‖p τ‖⁻¹) (-(inner ℝ (p t) p' / ‖p t‖) / ‖p t‖ ^ 2) s t :=
    hnorm.inv hnorm_pos.ne'
  have hsmul := hinv.smul hp
  refine hsmul.congr_deriv ?_
  dsimp only [u]
  rw [real_inner_smul_right, real_inner_comm p' (p t), smul_sub, smul_smul, smul_smul]
  have hn : ‖p t‖ ≠ 0 := hnorm_pos.ne'
  rw [sub_eq_add_neg, ← neg_smul]
  congr 1
  congr 1
  field_simp

/-- The unit tangent `‖p‖⁻¹ • p` equals `(betaMag P p)⁻¹ • betaVec P p` whenever `p ≠ 0`. -/
theorem unit_p_eq_unit_beta (P : PhysParams) (p : Vec3) (hp : p ≠ 0) :
    ‖p‖⁻¹ • p = (betaMag P p)⁻¹ • betaVec P p := by
  have hβ : 0 < betaMag P p := (p_ne_zero_iff P p).mp hp
  have hc := P.hc; have hm := P.hm; have hγ := lorentzGamma_pos P p
  have hscale : betaVec P p = (1 / (lorentzGamma P p * P.m * P.c)) • p := by
    unfold betaVec vVec
    rw [smul_smul]
    congr 1; field_simp [hc.ne', hm.ne', hγ.ne']
  rw [hscale, smul_smul, norm_p_eq]
  congr 1
  have hne : lorentzGamma P p * P.m * P.c ≠ 0 := by positivity
  have hβne : betaMag P p ≠ 0 := hβ.ne'
  field_simp

/-- For any force `p' = q • (E + v × B) - drag • v` (covering both Model 1 and Model 3),
the perpendicular projection of `p'` onto `bhat^⊥` equals `q • w_perp`. -/
theorem perp_proj_collinear_drag (P : PhysParams) (E B p : Vec3) (drag : ℝ) (hβ : 0 < betaMag P p) :
    let bhat := (betaMag P p)⁻¹ • betaVec P p
    let p' := P.q • (E + cross3 (vVec P p) B) - drag • vVec P p
    let w_perp := E - (inner ℝ E bhat) • bhat + cross3 (betaVec P p) (P.c • B)
    p' - (inner ℝ p' bhat) • bhat = P.q • w_perp := by
  intro bhat p' w_perp
  have hβne : betaMag P p ≠ 0 := hβ.ne'
  have hbhat_sq : inner ℝ bhat bhat = 1 := by
    rw [real_inner_self_eq_norm_sq]
    dsimp only [bhat]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hβ)]
    change ((betaMag P p)⁻¹ * betaMag P p) ^ 2 = 1
    rw [inv_mul_cancel₀ hβne, one_pow]
  have hv_eq : vVec P p = (P.c * betaMag P p) • bhat := by
    rw [vVec_eq_c_smul_betaVec]
    dsimp only [bhat]; rw [smul_smul, mul_assoc, mul_inv_cancel₀ hβne, mul_one]
  have hcross_eq : cross3 (vVec P p) B = cross3 (betaVec P p) (P.c • B) := by
    rw [vVec_eq_c_smul_betaVec, cross3_smul_left, cross3_smul_right]
  have hcross_orth : inner ℝ (cross3 (betaVec P p) (P.c • B)) bhat = 0 := by
    have hβb : betaVec P p = betaMag P p • bhat := by
      dsimp only [bhat]; rw [smul_smul, mul_inv_cancel₀ hβne, one_smul]
    rw [hβb, cross3_smul_left, real_inner_smul_left, inner_cross3_left_self, mul_zero]
  have hp'_inner : inner ℝ p' bhat = P.q * inner ℝ E bhat - drag * (P.c * betaMag P p) := by
    dsimp only [p']
    rw [inner_sub_left, real_inner_smul_left, inner_add_left, hcross_eq, hcross_orth, add_zero,
        hv_eq, real_inner_smul_left, real_inner_smul_left, hbhat_sq, mul_one]
  dsimp only [p', w_perp]
  rw [hp'_inner, hcross_eq, hv_eq]
  module

/-- Norm of the curvature vector for collinear drag (Model 1 and Model 3):
`‖tvec'(t)‖ / ‖vVec P (p t)‖ = |q| ‖w_perp‖ / (γ m c² β²)`. -/
theorem curvature_eq_wPerp_collinear_drag (P : PhysParams) (E B p : Vec3) (drag : ℝ)
    (hβ : 0 < betaMag P p) :
    let bhat := (betaMag P p)⁻¹ • betaVec P p
    let p' := P.q • (E + cross3 (vVec P p) B) - drag • vVec P p
    let w_perp := E - (inner ℝ E bhat) • bhat + cross3 (betaVec P p) (P.c • B)
    ‖‖p‖⁻¹ • (p' - (inner ℝ p' bhat) • bhat)‖ / ‖vVec P p‖ =
      |P.q| * ‖w_perp‖ / (lorentzGamma P p * P.m * P.c ^ 2 * (betaMag P p) ^ 2) := by
  intro bhat p' w_perp
  rw [perp_proj_collinear_drag P E B p drag hβ, norm_smul, norm_smul,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg p)),
      norm_p_eq P p, norm_vVec_eq P p, inv_mul_eq_div, div_div]
  congr 1
  ring

/-! ### Exact Length Optimization and `hillasFactor` Properties -/

theorem hillasFactor_gt_one {Λ : ℝ} (hΛ : 1 < Λ) : 1 < hillasFactor Λ := by
  unfold hillasFactor
  have hpos : 0 < Λ * (Λ - 1) := mul_pos (by linarith) (by linarith)
  have hsqrt_lt : Real.sqrt (Λ * (Λ - 1)) < Λ := by
    rw [Real.sqrt_lt' (by linarith)]
    nlinarith
  have hden : 0 < Λ + Real.sqrt (Λ * (Λ - 1)) := by linarith [Real.sqrt_nonneg (Λ * (Λ - 1))]
  rw [one_lt_div hden]
  linarith

theorem hillasFactor_le_two {Λ : ℝ} (hΛ : 1 < Λ) : hillasFactor Λ ≤ 2 := by
  unfold hillasFactor
  have hden : 0 < Λ + Real.sqrt (Λ * (Λ - 1)) := by linarith [Real.sqrt_nonneg (Λ * (Λ - 1))]
  rw [div_le_iff₀ hden]
  linarith [Real.sqrt_nonneg (Λ * (Λ - 1))]

theorem hillasFactor_pos {Λ : ℝ} (hΛ : 1 < Λ) : 0 < hillasFactor Λ :=
  lt_trans zero_lt_one (hillasFactor_gt_one hΛ)

/-- `hillasFactor Λ = 2 / (1 + √(1 - 1/Λ))` for `Λ > 1`. -/
theorem hillasFactor_eq_two_div {Λ : ℝ} (hΛ : 1 < Λ) :
    hillasFactor Λ = 2 / (1 + Real.sqrt (1 - Λ⁻¹)) := by
  unfold hillasFactor
  have hΛ0 : 0 < Λ := by linarith
  have hsqrt : Real.sqrt (Λ * (Λ - 1)) = Λ * Real.sqrt (1 - Λ⁻¹) := by
    have heq : Λ * (Λ - 1) = Λ ^ 2 * (1 - Λ⁻¹) := by
      field_simp [hΛ0.ne']
    rw [heq, Real.sqrt_mul (sq_nonneg Λ), Real.sqrt_sq hΛ0.le]
  rw [hsqrt]
  have hden : 1 + Real.sqrt (1 - Λ⁻¹) ≠ 0 := by linarith [Real.sqrt_nonneg (1 - Λ⁻¹)]
  field_simp [hΛ0.ne', hden]

theorem hillasFactor_strictAnti : StrictAntiOn hillasFactor (Set.Ioi 1) := by
  intro a ha b hb hab
  rw [hillasFactor_eq_two_div ha, hillasFactor_eq_two_div hb]
  have ha0 : 0 < a := by linarith [Set.mem_Ioi.mp ha]
  have hb0 : 0 < b := by linarith [Set.mem_Ioi.mp hb]
  have hinv : b⁻¹ < a⁻¹ := inv_strictAnti₀ ha0 hab
  have hsub : 1 - a⁻¹ < 1 - b⁻¹ := by linarith
  have hsqrt : Real.sqrt (1 - a⁻¹) < Real.sqrt (1 - b⁻¹) :=
    Real.sqrt_lt_sqrt (by rw [sub_nonneg]; exact inv_le_one_of_one_le₀ (le_of_lt ha)) hsub
  have hda : 0 < 1 + Real.sqrt (1 - a⁻¹) := by linarith [Real.sqrt_nonneg (1 - a⁻¹)]
  exact div_lt_div_of_pos_left (by norm_num) hda (by linarith)

/-- Exact concave length-optimization bound:
for `Λ > 1`, `R > 0`, `L ≥ 0`, `L - Λ * (max (L - 2R) 0)² / L ≤ 2 R * hillasFactor Λ`. -/
theorem hillas_length_opt {Λ R L : ℝ} (hΛ : 1 < Λ) (hR : 0 < R) (_hL : 0 ≤ L) :
    L - Λ * (max (L - 2 * R) 0) ^ 2 / L ≤ 2 * R * hillasFactor Λ := by
  rcases le_or_gt L (2 * R) with hle | hgt
  · have hmax : max (L - 2 * R) 0 = 0 := max_eq_right (by linarith)
    rw [hmax, sq, zero_mul, mul_zero, zero_div, sub_zero]
    calc L ≤ 2 * R := hle
      _ ≤ 2 * R * hillasFactor Λ := by nlinarith [hillasFactor_gt_one hΛ]
  · have hmax : max (L - 2 * R) 0 = L - 2 * R := max_eq_left (by linarith)
    rw [hmax]
    have hLpos : 0 < L := by linarith
    have hΛm1 : 0 < Λ - 1 := by linarith
    have hsqrt_sq : (Real.sqrt (Λ * (Λ - 1))) ^ 2 = Λ * (Λ - 1) :=
      Real.sq_sqrt (by positivity)
    have hden_pos : 0 < Λ + Real.sqrt (Λ * (Λ - 1)) := by
      linarith [Real.sqrt_nonneg (Λ * (Λ - 1))]
    -- Note 2 R * hillasFactor Λ = 4 R (Λ - √(Λ(Λ-1)))
    have hrat : hillasFactor Λ = 2 * (Λ - Real.sqrt (Λ * (Λ - 1))) := by
      unfold hillasFactor
      rw [div_eq_iff hden_pos.ne']
      nlinarith [hsqrt_sq]
    rw [hrat]
    -- Show L - Λ (L - 2R)^2 / L ≤ 4 R (Λ - √(Λ(Λ-1)))
    -- Equivalently, (Λ - 1) L^2 - 4 R √(Λ(Λ-1)) L + 4 Λ R^2 ≥ 0
    -- which is (√(Λ-1) L - 2 R √Λ)^2 ≥ 0!
    rw [sub_le_iff_le_add]
    have hsq_nn : 0 ≤ (Real.sqrt (Λ - 1) * L - 2 * R * Real.sqrt Λ) ^ 2 := sq_nonneg _
    have hs1 : (Real.sqrt (Λ - 1)) ^ 2 = Λ - 1 := Real.sq_sqrt hΛm1.le
    have hs2 : (Real.sqrt Λ) ^ 2 = Λ := Real.sq_sqrt (by linarith)
    have hs12 : Real.sqrt (Λ - 1) * Real.sqrt Λ = Real.sqrt (Λ * (Λ - 1)) := by
      rw [← Real.sqrt_mul hΛm1.le, mul_comm]
    have hquad : 0 ≤ (Λ - 1) * L ^ 2 - 4 * R * Real.sqrt (Λ * (Λ - 1)) * L + 4 * Λ * R ^ 2 := by
      have hexp : (Real.sqrt (Λ - 1) * L - 2 * R * Real.sqrt Λ) ^ 2 =
          (Real.sqrt (Λ - 1)) ^ 2 * L ^ 2 - 4 * R * (Real.sqrt (Λ - 1) * Real.sqrt Λ) * L +
            4 * (Real.sqrt Λ) ^ 2 * R ^ 2 := by ring
      rw [hs1, hs2, hs12] at hexp
      linarith
    have hgoal : L ≤ 2 * R * (2 * (Λ - Real.sqrt (Λ * (Λ - 1)))) + Λ * (L - 2 * R) ^ 2 / L := by
      rw [← sub_nonneg]
      have heq : 2 * R * (2 * (Λ - Real.sqrt (Λ * (Λ - 1)))) + Λ * (L - 2 * R) ^ 2 / L - L =
          ((Λ - 1) * L ^ 2 - 4 * R * Real.sqrt (Λ * (Λ - 1)) * L + 4 * Λ * R ^ 2) / L := by
        field_simp [hLpos.ne']
        ring
      rw [heq]
      exact div_nonneg hquad hLpos.le
    exact hgoal

/-! ### Arc-Length Reparametrization + Shifted Lemma 2.1 Bridge -/

/-- Reparametrizing a trajectory `x, p` on `[t₁, t₂]` strictly away from rest (`1 < γ_lo ≤ γ(t)`)
by arc length `s(t) = ∫_{t₁}^t ‖vVec P (p τ)‖ dτ` transfers Lemma 2.1 directly to time integrals:
for `L = ∫_{t₁}^{t₂} ‖vVec P (p τ)‖ dτ > 0` and any `κ_D ≥ 0` with `η = 1 - κ_D R > 0`,
`(max (η L - 2R) 0)² / (L R²) ≤ ∫_{t₁}^{t₂} (max (κ(t) - κ_D) 0)² * ‖vVec P (p t)‖ dt`,
where `κ(t) = ‖tvec'(t)‖ / ‖vVec P (p t)‖` is the geometric curvature. -/
theorem arclength_reparam_ball_curv_shifted
    (P : PhysParams) {R t₁ t₂ : ℝ} (hR : 0 < R) (ht : t₁ < t₂)
    {x p p' : ℝ → Vec3}
    (hball : ∀ t ∈ Set.Icc t₁ t₂, ‖x t‖ ≤ R)
    (hx_deriv : ∀ t ∈ Set.Icc t₁ t₂, HasDerivWithinAt x (vVec P (p t)) (Set.Icc t₁ t₂) t)
    (hp_deriv : ∀ t ∈ Set.Icc t₁ t₂, HasDerivWithinAt p (p' t) (Set.Icc t₁ t₂) t)
    (hp'_cont : ContinuousOn p' (Set.Icc t₁ t₂))
    (hβ_pos : ∀ t ∈ Set.Icc t₁ t₂, 0 < betaMag P (p t)) :
    let L := ∫ t in t₁..t₂, ‖vVec P (p t)‖
    let u : ℝ → Vec3 := fun t => ‖p t‖⁻¹ • p t
    let u' : ℝ → Vec3 := fun t => ‖p t‖⁻¹ • (p' t - (inner ℝ (p' t) (u t)) • u t)
    let κ : ℝ → ℝ := fun t => ‖u' t‖ / ‖vVec P (p t)‖
    0 < L ∧
    ∀ κ_D : ℝ, 0 ≤ κ_D → 0 < 1 - κ_D * R →
      let η := 1 - κ_D * R
      (max (η * L - 2 * R) 0) ^ 2 / (L * R ^ 2) ≤
        ∫ t in t₁..t₂, (max (κ t - κ_D) 0) ^ 2 * ‖vVec P (p t)‖ := by
  intro L u u' κ
  have hp_cont : ContinuousOn p (Set.Icc t₁ t₂) := fun t ht' => (hp_deriv t ht').continuousWithinAt
  have hp_nz : ∀ t ∈ Set.Icc t₁ t₂, p t ≠ 0 := fun t ht' => (p_ne_zero_iff P (p t)).mpr (hβ_pos t ht')
  have hγ_cont : ContinuousOn (fun t => lorentzGamma P (p t)) (Set.Icc t₁ t₂) := by
    have h1 : ContinuousOn (fun t => ‖uVec P (p t)‖) (Set.Icc t₁ t₂) :=
      continuous_norm.comp_continuousOn (hp_cont.const_smul (1 / (P.m * P.c)))
    have h2 : ContinuousOn (fun t => 1 + ‖uVec P (p t)‖ ^ 2) (Set.Icc t₁ t₂) :=
      continuousOn_const.add (h1.pow 2)
    exact Continuous.comp_continuousOn Real.continuous_sqrt h2
  have hv_cont : ContinuousOn (fun t => vVec P (p t)) (Set.Icc t₁ t₂) := by
    have hcoeff : ContinuousOn (fun t => (1 : ℝ) / (lorentzGamma P (p t) * P.m)) (Set.Icc t₁ t₂) :=
      continuousOn_const.div (hγ_cont.mul continuousOn_const) fun t _ =>
        mul_ne_zero (lorentzGamma_pos P (p t)).ne' P.hm.ne'
    exact hcoeff.smul hp_cont
  have hspd_cont : ContinuousOn (fun t => ‖vVec P (p t)‖) (Set.Icc t₁ t₂) :=
    continuous_norm.comp_continuousOn hv_cont
  have hspd_pos : ∀ t ∈ Set.Icc t₁ t₂, 0 < ‖vVec P (p t)‖ := fun t ht' => by
    rw [norm_vVec_eq]; exact mul_pos P.hc (hβ_pos t ht')
  have hspd_int : IntervalIntegrable (fun t => ‖vVec P (p t)‖) MeasureTheory.volume t₁ t₂ :=
    hspd_cont.intervalIntegrable_of_Icc ht.le
  have hL_pos : 0 < L := by
    refine intervalIntegral.integral_pos ht hspd_cont (fun t ht' => (hspd_pos t (Set.Ioc_subset_Icc_self ht')).le) ?_
    exact ⟨t₁, ⟨le_rfl, ht.le⟩, hspd_pos t₁ ⟨le_rfl, ht.le⟩⟩
  -- Continuity and derivatives of u(t) = ‖p t‖⁻¹ • p t and φ(t) = ⟪x t, u t⟫
  have hx_cont : ContinuousOn x (Set.Icc t₁ t₂) := fun t ht' => (hx_deriv t ht').continuousWithinAt
  have hu_deriv : ∀ t ∈ Set.Icc t₁ t₂, HasDerivWithinAt u (u' t) (Set.Icc t₁ t₂) t := fun t ht' =>
    hasDerivWithinAt_unit_tangent (hp_deriv t ht') (hp_nz t ht')
  have hu_cont : ContinuousOn u (Set.Icc t₁ t₂) := fun t ht' => (hu_deriv t ht').continuousWithinAt
  have hu'_cont : ContinuousOn u' (Set.Icc t₁ t₂) := by
    have hinv : ContinuousOn (fun t => ‖p t‖⁻¹) (Set.Icc t₁ t₂) :=
      (continuous_norm.comp_continuousOn hp_cont).inv₀ fun t ht' => norm_ne_zero_iff.mpr (hp_nz t ht')
    have hsc : ContinuousOn (fun t => inner ℝ (p' t) (u t)) (Set.Icc t₁ t₂) :=
      hp'_cont.inner hu_cont
    have hproj : ContinuousOn (fun t => (inner ℝ (p' t) (u t)) • u t) (Set.Icc t₁ t₂) :=
      ContinuousOn.smul hsc hu_cont
    exact ContinuousOn.smul hinv (hp'_cont.sub hproj)
  have hu_norm : ∀ t ∈ Set.Icc t₁ t₂, ‖u t‖ = 1 := fun t ht' => by
    dsimp only [u]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr (hp_nz t ht'))),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hp_nz t ht'))]
  have hv_eq_u : ∀ t ∈ Set.Icc t₁ t₂, vVec P (p t) = ‖vVec P (p t)‖ • u t := fun t ht' => by
    rw [norm_vVec_eq, vVec_eq_c_smul_betaVec]
    have h1 := unit_p_eq_unit_beta P (p t) (hp_nz t ht')
    dsimp only [u]
    rw [h1, smul_smul, mul_assoc, mul_inv_cancel₀ (hβ_pos t ht').ne', mul_one]
  -- Differentiate φ(t) = ⟪x t, u t⟫ on (t₁, t₂)
  let φ : ℝ → ℝ := fun t => inner ℝ (x t) (u t)
  let φ' : ℝ → ℝ := fun t => ‖vVec P (p t)‖ + inner ℝ (x t) (u' t)
  have hφ_cont : ContinuousOn φ (Set.Icc t₁ t₂) := hx_cont.inner hu_cont
  have hφ'_cont : ContinuousOn φ' (Set.Icc t₁ t₂) := hspd_cont.add (hx_cont.inner hu'_cont)
  have hφ_deriv : ∀ t ∈ Set.Ioo t₁ t₂, HasDerivAt φ (φ' t) t := by
    intro t ht'
    have ht'' := Set.Ioo_subset_Icc_self ht'
    have hnhds : Set.Icc t₁ t₂ ∈ 𝓝 t := Icc_mem_nhds ht'.1 ht'.2
    have hxd := (hx_deriv t ht'').hasDerivAt hnhds
    have hud := (hu_deriv t ht'').hasDerivAt hnhds
    have hinner := hxd.inner ℝ hud
    refine hinner.congr_deriv ?_
    rw [hv_eq_u t ht'', real_inner_smul_left, real_inner_self_eq_norm_sq, hu_norm t ht'', one_pow,
        mul_one, add_comm]
  have hftc : (∫ t in t₁..t₂, φ' t) = φ t₂ - φ t₁ :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.le hφ_cont hφ_deriv
      (hφ'_cont.intervalIntegrable_of_Icc ht.le)
  have hφ_diff : φ t₂ - φ t₁ ≤ 2 * R := by
    have hbd : ∀ t ∈ Set.Icc t₁ t₂, |φ t| ≤ R := fun t ht' => by
      calc |φ t| ≤ ‖x t‖ * ‖u t‖ := abs_real_inner_le_norm _ _
        _ = ‖x t‖ := by rw [hu_norm t ht', mul_one]
        _ ≤ R := hball t ht'
    linarith [(abs_le.mp (hbd t₂ ⟨ht.le, le_rfl⟩)).2, (abs_le.mp (hbd t₁ ⟨le_rfl, ht.le⟩)).1]
  have hκ_cont : ContinuousOn κ (Set.Icc t₁ t₂) :=
    (continuous_norm.comp_continuousOn hu'_cont).div hspd_cont fun t ht' => (hspd_pos t ht').ne'
  have hκv_eq : ∀ t ∈ Set.Icc t₁ t₂, κ t * ‖vVec P (p t)‖ = ‖u' t‖ := fun t ht' =>
    div_mul_cancel₀ _ (hspd_pos t ht').ne'
  have hφ'_ge : ∀ t ∈ Set.Icc t₁ t₂, ‖vVec P (p t)‖ - R * (κ t * ‖vVec P (p t)‖) ≤ φ' t := by
    intro t ht'
    rw [hκv_eq t ht']
    have hcs : |inner ℝ (x t) (u' t)| ≤ R * ‖u' t‖ :=
      (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hball t ht') (norm_nonneg _))
    dsimp only [φ']
    linarith [(abs_le.mp hcs).1]
  have hκv_int : IntervalIntegrable (fun t => κ t * ‖vVec P (p t)‖) MeasureTheory.volume t₁ t₂ :=
    (hκ_cont.mul hspd_cont).intervalIntegrable_of_Icc ht.le
  have hint_main : L - R * (∫ t in t₁..t₂, κ t * ‖vVec P (p t)‖) ≤ 2 * R := by
    have hmono : (∫ t in t₁..t₂, (‖vVec P (p t)‖ - R * (κ t * ‖vVec P (p t)‖))) ≤
        ∫ t in t₁..t₂, φ' t :=
      intervalIntegral.integral_mono_on ht.le
        (hspd_int.sub (hκv_int.const_mul R))
        (hφ'_cont.intervalIntegrable_of_Icc ht.le) hφ'_ge
    rw [intervalIntegral.integral_sub hspd_int (hκv_int.const_mul R),
        intervalIntegral.integral_const_mul, hftc] at hmono
    linarith
  -- Weighted Cauchy-Schwarz with weight w(t) = ‖vVec P (p t)‖ > 0
  have hcs_weighted : ∀ (f : ℝ → ℝ), ContinuousOn f (Set.Icc t₁ t₂) →
      (∫ t in t₁..t₂, f t * ‖vVec P (p t)‖) ^ 2 ≤
        L * ∫ t in t₁..t₂, (f t) ^ 2 * ‖vVec P (p t)‖ := by
    intro f hf_cont
    have hfw : IntervalIntegrable (fun t => f t * ‖vVec P (p t)‖) MeasureTheory.volume t₁ t₂ :=
      (hf_cont.mul hspd_cont).intervalIntegrable_of_Icc ht.le
    have hf2w : IntervalIntegrable (fun t => (f t) ^ 2 * ‖vVec P (p t)‖) MeasureTheory.volume t₁ t₂ :=
      ((hf_cont.pow 2).mul hspd_cont).intervalIntegrable_of_Icc ht.le
    set avg : ℝ := (∫ t in t₁..t₂, f t * ‖vVec P (p t)‖) / L
    have hsq_nn : 0 ≤ ∫ t in t₁..t₂, (f t - avg) ^ 2 * ‖vVec P (p t)‖ :=
      intervalIntegral.integral_nonneg ht.le fun t _ => mul_nonneg (sq_nonneg _) (norm_nonneg _)
    have hexp : (∫ t in t₁..t₂, (f t - avg) ^ 2 * ‖vVec P (p t)‖) =
        (∫ t in t₁..t₂, (f t) ^ 2 * ‖vVec P (p t)‖) -
          2 * avg * (∫ t in t₁..t₂, f t * ‖vVec P (p t)‖) + avg ^ 2 * L := by
      have heq : (fun t => (f t - avg) ^ 2 * ‖vVec P (p t)‖) =
          (fun t => (f t) ^ 2 * ‖vVec P (p t)‖ - (2 * avg) * (f t * ‖vVec P (p t)‖) +
            avg ^ 2 * ‖vVec P (p t)‖) := by ext t; ring
      rw [heq, intervalIntegral.integral_add (hf2w.sub (hfw.const_mul _)) (hspd_int.const_mul _),
          intervalIntegral.integral_sub hf2w (hfw.const_mul _),
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    rw [hexp] at hsq_nn
    have hmul := mul_nonneg hL_pos.le hsq_nn
    have halg : L * ((∫ t in t₁..t₂, (f t) ^ 2 * ‖vVec P (p t)‖) -
          2 * avg * (∫ t in t₁..t₂, f t * ‖vVec P (p t)‖) + avg ^ 2 * L) =
        L * (∫ t in t₁..t₂, (f t) ^ 2 * ‖vVec P (p t)‖) -
          (∫ t in t₁..t₂, f t * ‖vVec P (p t)‖) ^ 2 := by
      dsimp only [avg]; field_simp [hL_pos.ne']; ring
    linarith
  refine ⟨hL_pos, ?_⟩
  intro κ_D hκD hη η
  let f : ℝ → ℝ := fun t => max (κ t - κ_D) 0
  have hf_cont : ContinuousOn f (Set.Icc t₁ t₂) :=
    (hκ_cont.sub continuousOn_const).sup continuousOn_const
  have hfw : IntervalIntegrable (fun t => f t * ‖vVec P (p t)‖) MeasureTheory.volume t₁ t₂ :=
    (hf_cont.mul hspd_cont).intervalIntegrable_of_Icc ht.le
  have hL1_nn : 0 ≤ ∫ t in t₁..t₂, f t * ‖vVec P (p t)‖ :=
    intervalIntegral.integral_nonneg ht.le fun t _ => mul_nonneg (le_max_right _ _) (norm_nonneg _)
  have hL1_raw : (η * L - 2 * R) / R ≤ ∫ t in t₁..t₂, f t * ‖vVec P (p t)‖ := by
    have hmono : (∫ t in t₁..t₂, (κ t * ‖vVec P (p t)‖ - κ_D * ‖vVec P (p t)‖)) ≤
        ∫ t in t₁..t₂, f t * ‖vVec P (p t)‖ := by
      refine intervalIntegral.integral_mono_on ht.le
        (hκv_int.sub (hspd_int.const_mul κ_D)) hfw fun t _ => ?_
      have : (κ t - κ_D) * ‖vVec P (p t)‖ ≤ f t * ‖vVec P (p t)‖ :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)
      linarith
    rw [intervalIntegral.integral_sub hκv_int (hspd_int.const_mul κ_D),
        intervalIntegral.integral_const_mul] at hmono
    rw [div_le_iff₀ hR]
    dsimp only [η]
    nlinarith
  have hL1 : max (η * L - 2 * R) 0 / R ≤ ∫ t in t₁..t₂, f t * ‖vVec P (p t)‖ := by
    rcases le_or_gt (η * L - 2 * R) 0 with hle | hgt
    · rw [max_eq_right hle, zero_div]; exact hL1_nn
    · rw [max_eq_left hgt.le]; exact hL1_raw
  have hsq : (max (η * L - 2 * R) 0 / R) ^ 2 ≤ (∫ t in t₁..t₂, f t * ‖vVec P (p t)‖) ^ 2 :=
    sq_le_sq' (by linarith [div_nonneg (le_max_right (η * L - 2 * R) 0) hR.le]) hL1
  have hcs := hcs_weighted f hf_cont
  rw [div_pow] at hsq
  rw [div_le_iff₀ (by positivity : 0 < L * R ^ 2)]
  have h1 : (max (η * L - 2 * R) 0) ^ 2 ≤ R ^ 2 * (∫ t in t₁..t₂, f t * ‖vVec P (p t)‖) ^ 2 := by
    rw [div_le_iff₀ (sq_pos_of_pos hR)] at hsq; nlinarith
  nlinarith

/-! ### `PhiHat` and `Phi` Bijection and Smoothness Properties -/

theorem PhiHat_one : PhiHat 1 = 0 := by
  unfold PhiHat; norm_num

theorem Phi_one : Phi 1 = 0 := by
  unfold Phi; norm_num

theorem PhiHat_hasDerivAt {γ : ℝ} (hγ : 1 < γ) :
    HasDerivAt PhiHat ((γ ^ 2 - 1) ^ ((3 : ℝ) / 2) * (4 * γ ^ 2 + 1) / γ ^ 2) γ := by
  have hpos : 0 < γ ^ 2 - 1 := by nlinarith
  have hγ0 : γ ≠ 0 := by linarith
  have h1 : HasDerivAt (fun x : ℝ => x ^ 2 - 1) (2 * γ) γ := by
    simpa using (hasDerivAt_pow 2 γ).sub_const 1
  have h2 : HasDerivAt (fun x : ℝ => (x ^ 2 - 1) ^ ((5 : ℝ) / 2))
      ((2 * γ) * ((5 : ℝ) / 2) * (γ ^ 2 - 1) ^ ((5 : ℝ) / 2 - 1)) γ :=
    HasDerivAt.rpow_const h1 (Or.inl hpos.ne')
  have h3 := h2.div (hasDerivAt_id γ) hγ0
  refine h3.congr_deriv ?_
  simp only [id_eq]
  have hexp : (5 : ℝ) / 2 - 1 = 3 / 2 := by norm_num
  have hexp2 : (γ ^ 2 - 1) ^ ((5 : ℝ) / 2) = (γ ^ 2 - 1) ^ ((3 : ℝ) / 2) * (γ ^ 2 - 1) := by
    rw [← Real.rpow_add_one hpos.ne']; norm_num
  rw [hexp, hexp2]
  field_simp [hγ0]
  ring

theorem PhiHat_strictMonoOn : StrictMonoOn PhiHat (Set.Ici 1) := by
  have hcont : ContinuousOn PhiHat (Set.Ici 1) := by
    unfold PhiHat
    refine ContinuousOn.div ?_ continuousOn_id (fun x hx => by linarith [Set.mem_Ici.mp hx])
    exact ((continuousOn_pow 2).sub continuousOn_const).rpow_const (fun _ _ => Or.inr (by norm_num))
  refine strictMonoOn_of_deriv_pos (convex_Ici 1) hcont ?_
  intro γ hγ
  rw [interior_Ici] at hγ
  have hγgt : 1 < γ := Set.mem_Ioi.mp hγ
  rw [(PhiHat_hasDerivAt hγgt).deriv]
  have hpos : 0 < γ ^ 2 - 1 := by nlinarith
  have hγ0 : 0 < γ := by linarith
  positivity

theorem PhiHat_tendsto_atTop : Tendsto PhiHat atTop atTop := by
  have hbound : ∀ᶠ γ : ℝ in atTop, (γ - 1) ^ 2 ≤ PhiHat γ := by
    filter_upwards [eventually_ge_atTop (2 : ℝ)] with γ hγ
    have hγ0 : 0 < γ := by linarith
    have hpos : 0 < γ ^ 2 - 1 := by nlinarith
    have h1 : (γ - 1) ^ 2 * γ ≤ (γ ^ 2 - 1) ^ ((5 : ℝ) / 2) := by
      have hsq : ((γ - 1) ^ 2 * γ) ^ 2 ≤ ((γ ^ 2 - 1) ^ ((5 : ℝ) / 2)) ^ 2 := by
        have hrhs : ((γ ^ 2 - 1) ^ ((5 : ℝ) / 2)) ^ 2 = (γ ^ 2 - 1) ^ (5 : ℕ) := by
          rw [← Real.rpow_natCast ((γ ^ 2 - 1) ^ ((5 : ℝ) / 2)) 2, ← Real.rpow_mul hpos.le]
          norm_num
        rw [hrhs]
        have hfac : (γ ^ 2 - 1) ^ 5 = (γ - 1) ^ 5 * (γ + 1) ^ 5 := by ring
        rw [hfac]
        have h_p1 : (γ - 1) ^ 4 ≤ (γ - 1) ^ 5 := by nlinarith [pow_nonneg (by linarith : 0 ≤ γ - 1) 4]
        have h_p2 : γ ^ 2 ≤ (γ + 1) ^ 5 := by
          have h1 : γ ^ 2 ≤ (γ + 1) ^ 2 := by nlinarith
          have h2 : (γ + 1) ^ 2 ≤ (γ + 1) ^ 5 :=
            pow_le_pow_right₀ (by linarith) (by norm_num : 2 ≤ 5)
          linarith
        have : ((γ - 1) ^ 2 * γ) ^ 2 = (γ - 1) ^ 4 * γ ^ 2 := by ring
        rw [this]
        exact mul_le_mul h_p1 h_p2 (sq_nonneg γ) (pow_nonneg (by linarith) 5)
      exact le_of_sq_le_sq hsq (Real.rpow_nonneg hpos.le _)
    unfold PhiHat
    exact (le_div_iff₀ hγ0).mpr h1
  refine tendsto_atTop_mono' atTop hbound ?_
  have hsub : Tendsto (fun γ : ℝ => γ - 1) atTop atTop :=
    tendsto_atTop_add_const_right atTop (-1) tendsto_id
  exact (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp hsub

/-- Complete proof of `theorem_1_phiHat_bijection`:
$\widehat{\Phi}$ is a strictly increasing $C^2$ bijection $[1, \infty) \to [0, \infty)$,
with inverse continuous on $[0, \infty)$ and $C^2$ on $(0, \infty)$. -/
theorem theorem_1_phiHat_bijection_proof :
    StrictMonoOn PhiHat (Set.Ici 1) ∧
    Set.BijOn PhiHat (Set.Ici 1) (Set.Ici 0) ∧
    ContDiffOn ℝ 2 PhiHat (Set.Ici 1) ∧
    ContinuousOn (invOnIci PhiHat) (Set.Ici 0) ∧
    ContDiffOn ℝ 2 (invOnIci PhiHat) (Set.Ioi 0) ∧
    (∀ y ∈ Set.Ici (0 : ℝ), PhiHat (invOnIci PhiHat y) = y ∧ 1 ≤ invOnIci PhiHat y) ∧
    (∀ γ ∈ Set.Ici (1 : ℝ), invOnIci PhiHat (PhiHat γ) = γ) := by
  have hcont : ContinuousOn PhiHat (Set.Ici 1) := by
    unfold PhiHat
    refine ContinuousOn.div ?_ continuousOn_id (fun x hx => by linarith [Set.mem_Ici.mp hx])
    exact ((continuousOn_pow 2).sub continuousOn_const).rpow_const (fun _ _ => Or.inr (by norm_num))
  obtain ⟨hbij, hright, hleft, hinv_mono, hinv_cont⟩ :=
    invOnIci_spec hcont PhiHat_strictMonoOn PhiHat_one PhiHat_tendsto_atTop
  -- C^2 on [1, ∞): for x ≥ 1, PhiHat'(x) = (x^2-1)^(3/2)(4x^2+1)/x^2 is C^1 on [1, ∞)!
  -- And on (1, ∞) it's even C^∞. Let's prove ContDiffOn ℝ 2 PhiHat (Set.Ici 1) using
  -- contDiffOn_succ_iff_deriv_of_isPreconnected or explicit HasDerivWithinAt twice!
  have hPhiHat_deriv_at1 : HasDerivWithinAt PhiHat 0 (Set.Ici 1) 1 := by
    rw [hasDerivWithinAt_iff_tendsto_slope]
    have hzero : (fun x : ℝ => (x - 1)⁻¹ • (PhiHat x - PhiHat 1)) =ᶠ[𝓝[>] 1]
        (fun x : ℝ => (x - 1) ^ ((3 : ℝ) / 2) * (x + 1) ^ ((5 : ℝ) / 2) / x) := by
      filter_upwards [self_mem_nhdsWithin] with x hx
      rw [Set.mem_Ioi] at hx
      have hx1 : 0 < x - 1 := by linarith
      have hx2 : 0 < x + 1 := by linarith
      rw [PhiHat_one, sub_zero, smul_eq_mul]
      unfold PhiHat
      have hfac : x ^ 2 - 1 = (x - 1) * (x + 1) := by ring
      rw [hfac, Real.mul_rpow hx1.le hx2.le]
      have hsplit : (x - 1) ^ ((5 : ℝ) / 2) = (x - 1) * (x - 1) ^ ((3 : ℝ) / 2) := by
        rw [← Real.rpow_one_add' hx1.le (by norm_num)]; norm_num
      rw [hsplit]
      field_simp [hx1.ne']
    have hconv : Tendsto (fun x : ℝ => (x - 1) ^ ((3 : ℝ) / 2) * (x + 1) ^ ((5 : ℝ) / 2) / x)
        (𝓝[>] 1) (𝓝 ((1 - 1 : ℝ) ^ ((3 : ℝ) / 2) * (1 + 1) ^ ((5 : ℝ) / 2) / 1)) := by
      refine ContinuousWithinAt.tendsto ?_
      refine (((continuousWithinAt_id.sub continuousWithinAt_const).rpow_const (Or.inr (by norm_num))).mul
        ((continuousWithinAt_id.add continuousWithinAt_const).rpow_const (Or.inr (by norm_num)))).div
        continuousWithinAt_id one_ne_zero
    simp only [sub_self, Real.zero_rpow (by norm_num : ((3 : ℝ) / 2) ≠ 0), zero_mul, zero_div] at hconv
    have heq_nhds : 𝓝[Set.Ici (1 : ℝ) \ {1}] 1 = 𝓝[>] (1 : ℝ) := by
      congr 1; ext x; simp [lt_iff_le_and_ne, ne_comm]
    rw [heq_nhds]
    exact hconv.congr' hzero.symm
  -- First derivative function g(x) = (x^2 - 1)^(3/2) * (4x^2 + 1) / x^2
  let g : ℝ → ℝ := fun x => (x ^ 2 - 1) ^ ((3 : ℝ) / 2) * (4 * x ^ 2 + 1) / x ^ 2
  have hg_deriv_all : ∀ x ∈ Set.Ici (1 : ℝ), HasDerivWithinAt PhiHat (g x) (Set.Ici 1) x := by
    intro x hx
    rcases eq_or_lt_of_le (Set.mem_Ici.mp hx) with rfl | hgt
    · simpa [g] using hPhiHat_deriv_at1
    · exact (PhiHat_hasDerivAt hgt).hasDerivWithinAt
  -- Second derivative function g'(x) = (x^2 - 1)^(1/2) * (12 x^4 + x^2 + 2) / x^3
  let g' : ℝ → ℝ := fun x => (x ^ 2 - 1) ^ ((1 : ℝ) / 2) * (12 * x ^ 4 + x ^ 2 + 2) / x ^ 3
  have hg_hasDeriv : ∀ x ∈ Set.Ici (1 : ℝ), HasDerivWithinAt g (g' x) (Set.Ici 1) x := by
    intro x hx
    rcases eq_or_lt_of_le (Set.mem_Ici.mp hx) with rfl | hgt
    · rw [hasDerivWithinAt_iff_tendsto_slope]
      have hzero : (fun y : ℝ => (y - 1)⁻¹ • (g y - g 1)) =ᶠ[𝓝[>] 1]
          (fun y : ℝ => (y - 1) ^ ((1 : ℝ) / 2) * (y + 1) ^ ((3 : ℝ) / 2) * (4 * y ^ 2 + 1) / y ^ 2) := by
        filter_upwards [self_mem_nhdsWithin] with y hy
        rw [Set.mem_Ioi] at hy
        have hy1 : 0 < y - 1 := by linarith
        have hy2 : 0 < y + 1 := by linarith
        simp only [g, one_pow, sub_self, Real.zero_rpow (by norm_num : ((3 : ℝ) / 2) ≠ 0),
          zero_mul, zero_div, sub_zero, smul_eq_mul]
        have hfac : y ^ 2 - 1 = (y - 1) * (y + 1) := by ring
        rw [hfac, Real.mul_rpow hy1.le hy2.le]
        have hsplit : (y - 1) ^ ((3 : ℝ) / 2) = (y - 1) * (y - 1) ^ ((1 : ℝ) / 2) := by
          rw [← Real.rpow_one_add' hy1.le (by norm_num)]; norm_num
        rw [hsplit]
        field_simp [hy1.ne']
      have hconv : Tendsto
          (fun y : ℝ => (y - 1) ^ ((1 : ℝ) / 2) * (y + 1) ^ ((3 : ℝ) / 2) * (4 * y ^ 2 + 1) / y ^ 2)
          (𝓝[>] 1) (𝓝 (g' 1)) := by
        have hg1 : g' 1 = 0 := by simp [g']
        rw [hg1]
        have hc : ContinuousWithinAt
            (fun y : ℝ => (y - 1) ^ ((1 : ℝ) / 2) * (y + 1) ^ ((3 : ℝ) / 2) * (4 * y ^ 2 + 1) / y ^ 2)
            (Set.Ioi 1) 1 := by
          refine ((((continuousWithinAt_id.sub continuousWithinAt_const).rpow_const (Or.inr (by norm_num))).mul
            ((continuousWithinAt_id.add continuousWithinAt_const).rpow_const (Or.inr (by norm_num)))).mul
            ((continuousWithinAt_const.mul (continuousWithinAt_id.pow 2)).add continuousWithinAt_const)).div
            (continuousWithinAt_id.pow 2) (by norm_num)
        simpa using hc.tendsto
      have heq_nhds : 𝓝[Set.Ici (1 : ℝ) \ {1}] 1 = 𝓝[>] (1 : ℝ) := by
        congr 1; ext y; simp [lt_iff_le_and_ne, ne_comm]
      rw [heq_nhds]
      exact hconv.congr' hzero.symm
    · have hpos : 0 < x ^ 2 - 1 := by nlinarith
      have hx0 : x ≠ 0 := by linarith
      have h1 : HasDerivAt (fun y : ℝ => y ^ 2 - 1) (2 * x) x := by
        simpa using (hasDerivAt_pow 2 x).sub_const 1
      have h2 : HasDerivAt (fun y : ℝ => (y ^ 2 - 1) ^ ((3 : ℝ) / 2))
          ((2 * x) * ((3 : ℝ) / 2) * (x ^ 2 - 1) ^ ((3 : ℝ) / 2 - 1)) x :=
        HasDerivAt.rpow_const h1 (Or.inl hpos.ne')
      have h3 : HasDerivAt (fun y : ℝ => 4 * y ^ 2 + 1) (8 * x) x := by
        have := ((hasDerivAt_pow 2 x).const_mul 4).add_const 1
        refine this.congr_deriv (by ring)
      have h4 : HasDerivAt (fun y : ℝ => y ^ 2) (2 * x) x := by
        simpa using hasDerivAt_pow 2 x
      have h5 := (h2.mul h3).div h4 (pow_ne_zero 2 hx0)
      refine h5.hasDerivWithinAt.congr_deriv ?_
      change ((((2 * x) * ((3 : ℝ) / 2) * (x ^ 2 - 1) ^ ((3 : ℝ) / 2 - 1)) * (4 * x ^ 2 + 1) +
        (x ^ 2 - 1) ^ ((3 : ℝ) / 2) * (8 * x)) * x ^ 2 -
        ((x ^ 2 - 1) ^ ((3 : ℝ) / 2) * (4 * x ^ 2 + 1)) * (2 * x)) / (x ^ 2) ^ 2 = g' x
      have hexp : (3 : ℝ) / 2 - 1 = 1 / 2 := by norm_num
      have hexp2 : (x ^ 2 - 1) ^ ((3 : ℝ) / 2) = (x ^ 2 - 1) ^ ((1 : ℝ) / 2) * (x ^ 2 - 1) := by
        rw [← Real.rpow_add_one hpos.ne']; norm_num
      rw [hexp, hexp2]
      dsimp only [g']
      field_simp [hx0]
      ring
  have hg'_cont : ContinuousOn g' (Set.Ici 1) := by
    refine ContinuousOn.div ?_ (continuousOn_pow 3) (fun x hx => pow_ne_zero 3 (by linarith [Set.mem_Ici.mp hx]))
    refine ContinuousOn.mul ?_
      (((continuousOn_const.mul (continuousOn_pow 4)).add (continuousOn_pow 2)).add continuousOn_const)
    exact ((continuousOn_pow 2).sub continuousOn_const).rpow_const (fun _ _ => Or.inr (by norm_num))
  have hg_c1 : ContDiffOn ℝ 1 g (Set.Ici 1) := by
    rw [show (1 : WithTop ℕ∞) = 0 + 1 from rfl,
        contDiffOn_succ_iff_derivWithin (uniqueDiffOn_Ici 1)]
    refine ⟨fun x hx => (hg_hasDeriv x hx).differentiableWithinAt,
      by simp, contDiffOn_zero.mpr (hg'_cont.congr fun x hx => (hg_hasDeriv x hx).derivWithin (uniqueDiffOn_Ici 1 x hx))⟩
  have hPhiHat_c2 : ContDiffOn ℝ 2 PhiHat (Set.Ici 1) := by
    rw [show (2 : WithTop ℕ∞) = 1 + 1 from rfl,
        contDiffOn_succ_iff_derivWithin (uniqueDiffOn_Ici 1)]
    refine ⟨fun x hx => (hg_deriv_all x hx).differentiableWithinAt,
      by simp, hg_c1.congr fun x hx => (hg_deriv_all x hx).derivWithin (uniqueDiffOn_Ici 1 x hx)⟩
  -- Inverse C^2 on (0, ∞) via inverse function theorem on 1D real functions!
  have hinv_c2 : ContDiffOn ℝ 2 (invOnIci PhiHat) (Set.Ioi 0) := by
    intro y hy
    set γ := invOnIci PhiHat y
    have hy0 : 0 < y := Set.mem_Ioi.mp hy
    have hγ_ge : 1 ≤ γ := (hright y hy0.le).2
    have hγ_eq : PhiHat γ = y := (hright y hy0.le).1
    have hγ_gt : 1 < γ := by
      rcases eq_or_lt_of_le hγ_ge with h1 | hgt
      · exfalso; rw [← h1, PhiHat_one] at hγ_eq; linarith
      · exact hgt
    -- PhiHat is C^2 at γ with nonzero derivative g γ > 0
    have hPhi_c2_at : ContDiffAt ℝ 2 PhiHat γ :=
      hPhiHat_c2.contDiffAt (Ici_mem_nhds hγ_gt)
    have hderiv_pos : 0 < g γ := by
      dsimp only [g]
      have hpos : 0 < γ ^ 2 - 1 := by nlinarith
      positivity
    let f' : ℝ ≃L[ℝ] ℝ := ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 (g γ) hderiv_pos.ne')
    have hf' : HasFDerivAt PhiHat (f' : ℝ →L[ℝ] ℝ) γ := by
      have h1 := (PhiHat_hasDerivAt hγ_gt).hasFDerivAt
      refine h1.congr_fderiv ?_
      ext
      simp [f', ContinuousLinearEquiv.unitsEquivAut, ContinuousLinearMap.toSpanSingleton_apply, g, mul_comm]
    have hloc_c2 : ContDiffAt ℝ 2 (hPhi_c2_at.localInverse hf' (by norm_num)) y := by
      rw [← hγ_eq]
      exact hPhi_c2_at.to_localInverse hf' (by norm_num)
    have hstrict := hPhi_c2_at.hasStrictFDerivAt hf' (by norm_num)
    have hagree : invOnIci PhiHat =ᶠ[𝓝 y] (hPhi_c2_at.localInverse hf' (by norm_num)) := by
      have hmem_Ioi : Set.Ioi (0 : ℝ) ∈ 𝓝 y := Ioi_mem_nhds hy0
      have hright_ev := hstrict.eventually_right_inverse
      rw [hγ_eq] at hright_ev
      have hcont_loc : ContinuousAt (hPhi_c2_at.localInverse hf' (by norm_num)) y :=
        hloc_c2.continuousAt
      have hloc_at_y : hPhi_c2_at.localInverse hf' (by norm_num) y = γ := by
        rw [← hγ_eq]; exact hPhi_c2_at.localInverse_apply_image hf' (by norm_num)
      have hloc_gt : ∀ᶠ z in 𝓝 y, 1 ≤ hPhi_c2_at.localInverse hf' (by norm_num) z :=
        hcont_loc.eventually (by rw [hloc_at_y]; exact Ici_mem_nhds hγ_gt)
      filter_upwards [hmem_Ioi, hright_ev, hloc_gt] with z _ hrz hlg
      have hrz' : PhiHat (hPhi_c2_at.localInverse hf' (by norm_num) z) = z := hrz
      have h1 := hleft (hPhi_c2_at.localInverse hf' (by norm_num) z) hlg
      rw [hrz'] at h1
      exact h1
    exact (hloc_c2.congr_of_eventuallyEq hagree).contDiffWithinAt
  exact ⟨PhiHat_strictMonoOn, hbij, hPhiHat_c2, hinv_cont, hinv_c2, hright, hleft⟩

/-! ### `Phi` Bijection Properties (for Theorem 1(b)) -/

theorem Phi_hasDerivAt {γ : ℝ} (hγ : 1 < γ) :
    HasDerivAt Phi ((γ ^ 2 - 1) ^ ((1 : ℝ) / 2) * (4 * γ ^ 2 - 1)) γ := by
  have hpos : 0 < γ ^ 2 - 1 := by nlinarith
  have h1 : HasDerivAt (fun x : ℝ => x ^ 2 - 1) (2 * γ) γ := by
    simpa using (hasDerivAt_pow 2 γ).sub_const 1
  have h2 : HasDerivAt (fun x : ℝ => (x ^ 2 - 1) ^ ((3 : ℝ) / 2))
      ((2 * γ) * ((3 : ℝ) / 2) * (γ ^ 2 - 1) ^ ((3 : ℝ) / 2 - 1)) γ :=
    HasDerivAt.rpow_const h1 (Or.inl hpos.ne')
  have h3 := (hasDerivAt_id γ).mul h2
  refine h3.congr_deriv ?_
  simp only [id_eq]
  have hexp : (3 : ℝ) / 2 - 1 = 1 / 2 := by norm_num
  have hexp2 : (γ ^ 2 - 1) ^ ((3 : ℝ) / 2) = (γ ^ 2 - 1) ^ ((1 : ℝ) / 2) * (γ ^ 2 - 1) := by
    rw [← Real.rpow_add_one hpos.ne']; norm_num
  rw [hexp, hexp2]
  ring

theorem Phi_strictMonoOn : StrictMonoOn Phi (Set.Ici 1) := by
  have hcont : ContinuousOn Phi (Set.Ici 1) := by
    unfold Phi
    exact continuousOn_id.mul
      (((continuousOn_pow 2).sub continuousOn_const).rpow_const (fun _ _ => Or.inr (by norm_num)))
  refine strictMonoOn_of_deriv_pos (convex_Ici 1) hcont ?_
  intro γ hγ
  rw [interior_Ici] at hγ
  have hγgt : 1 < γ := Set.mem_Ioi.mp hγ
  rw [(Phi_hasDerivAt hγgt).deriv]
  have hpos : 0 < γ ^ 2 - 1 := by nlinarith
  have h4 : 0 < 4 * γ ^ 2 - 1 := by nlinarith
  positivity

theorem Phi_tendsto_atTop : Tendsto Phi atTop atTop := by
  have hbound : ∀ᶠ γ : ℝ in atTop, γ - 1 ≤ Phi γ := by
    filter_upwards [eventually_ge_atTop (2 : ℝ)] with γ hγ
    have hpos : 0 < γ ^ 2 - 1 := by nlinarith
    have hge1 : 1 ≤ (γ ^ 2 - 1) ^ ((3 : ℝ) / 2) :=
      Real.one_le_rpow (by nlinarith) (by norm_num)
    unfold Phi
    nlinarith
  refine tendsto_atTop_mono' atTop hbound ?_
  exact tendsto_atTop_add_const_right atTop (-1) tendsto_id

theorem Phi_inv_spec :
    Set.BijOn Phi (Set.Ici 1) (Set.Ici 0) ∧
    (∀ y ∈ Set.Ici (0 : ℝ), Phi (invOnIci Phi y) = y ∧ 1 ≤ invOnIci Phi y) ∧
    (∀ γ ∈ Set.Ici (1 : ℝ), invOnIci Phi (Phi γ) = γ) ∧
    StrictMonoOn (invOnIci Phi) (Set.Ici 0) ∧
    ContinuousOn (invOnIci Phi) (Set.Ici 0) := by
  have hcont : ContinuousOn Phi (Set.Ici 1) := by
    unfold Phi
    exact continuousOn_id.mul
      (((continuousOn_pow 2).sub continuousOn_const).rpow_const (fun _ _ => Or.inr (by norm_num)))
  exact invOnIci_spec hcont Phi_strictMonoOn Phi_one Phi_tendsto_atTop

end RadiationReaction
