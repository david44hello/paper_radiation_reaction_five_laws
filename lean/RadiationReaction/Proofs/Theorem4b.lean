-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import RadiationReaction.Defs
public import RadiationReaction.Witnesses
public import RadiationReaction.Proofs.Kinematics

open scoped ContDiff RealInnerProductSpace
open Filter Topology

@[expose] public section

namespace RadiationReaction

/-!
# Proofs of Theorem 4(b) (3D Full-LL Light-Cone Law) and Remark 1.1 (Holomorphic Vacuum Maxwell Waves)
-/

/-- Light-cone momentum `p_minus P p = γ - u_z` is strictly positive for all `p : Vec3`. -/
theorem p_minus_pos (P : PhysParams) (p : Vec3) : 0 < p_minus P p := by
  unfold p_minus
  have hγ_sq : (lorentzGamma P p) ^ 2 = 1 + ‖uVec P p‖ ^ 2 := lorentzGamma_sq P p
  have hu2_le : (uVec P p 2) ^ 2 ≤ ‖uVec P p‖ ^ 2 := by
    rw [norm_sq_vec3]; nlinarith [sq_nonneg (uVec P p 0), sq_nonneg (uVec P p 1)]
  have hlt : (uVec P p 2) ^ 2 < (lorentzGamma P p) ^ 2 := by linarith
  have hγ_pos : 0 < lorentzGamma P p := lorentzGamma_pos P p
  nlinarith [abs_nonneg (uVec P p 2)]

/-- Algebraic identity for `p_-` times `p_+`: `(γ - u_z)(γ + u_z) = 1 + u_x^2 + u_y^2`. -/
theorem p_minus_mul_p_plus (P : PhysParams) (p : Vec3) :
    p_minus P p * (lorentzGamma P p + (uVec P p) 2) = 1 + (uVec P p 0) ^ 2 + (uVec P p 1) ^ 2 := by
  unfold p_minus
  have h := lorentzGamma_sq P p
  rw [norm_sq_vec3] at h
  nlinarith

/-- **Theorem 4(b) proof:** exact derivative cancellation, forward-wave `p_minus_tilde` identity,
and `E_z ≡ 0` integral law generalizing Di Piazza's 1D plane-wave solution. -/
theorem theorem_4b_lightcone_law_proof
    (P : PhysParams) {Ω : Set Vec3} {E B : Vec3 → ℝ → Vec3} {t₀ t₁ : ℝ} {x p : ℝ → Vec3}
    (hsol : IsModel2Solution P Ω E B t₀ t₁ x p) :
    (∀ t ∈ Set.Icc t₀ t₁,
      let F_d := F_LL_deriv P E B (x t) (p t) t
      let dE := totalDerivField E (x t) (vVec P (p t)) t
      let dB := totalDerivField B (x t) (vVec P (p t)) t
      let dA_minus := (1 / 2 : ℝ) • (perpZ dE + cross3 eZ (P.c • perpZ dB))
      (1 / (P.m * P.c)) * (inner ℝ (betaVec P (p t)) F_d - F_d 2) =
        P.τ₀ * (P.q / (P.m * P.c)) *
          (-(p_minus P (p t)) * dE 2 + 2 * inner ℝ (perpZ (uVec P (p t))) dA_minus)) ∧
    ((∀ t ∈ Set.Icc t₀ t₁, A_minus P (E (x t) t) (B (x t) t) = 0) →
      ∀ t ∈ Set.Icc t₀ t₁,
        let Ev := E (x t) t
        let Bv := B (x t) t
        let pm := p_minus P (p t)
        let u_perp := perpZ (uVec P (p t))
        let A_p := A_plus P Ev Bv
        let xi_dot := P.c * pm / lorentzGamma P (p t)
        0 < pm ∧ 0 < xi_dot ∧
        HasDerivWithinAt (fun s => p_minus_tilde P (E (x s) s) (p s))
          (xi_dot * (-Real.exp (P.τ₀ * (P.q / (P.m * P.c)) * Ev 2) *
            ((P.q / (P.m * P.c ^ 2)) * Ev 2 +
              (2 * P.r_q / 3) * (P.q ^ 2 / (P.m ^ 2 * P.c ^ 4)) *
                ‖pm • A_p + (Ev 2) • u_perp + (P.c * Bv 2) • cross3 u_perp eZ‖ ^ 2)))
          (Set.Icc t₀ t₁) t) ∧
    ((∀ t ∈ Set.Icc t₀ t₁, A_minus P (E (x t) t) (B (x t) t) = 0 ∧ (E (x t) t) 2 = 0) →
      (1 / p_minus P (p t₁)) - (1 / p_minus P (p t₀)) =
        (2 * P.r_q / 3) * (P.q ^ 2 / (P.m ^ 2 * P.c ^ 4)) *
          ∫ t in t₀..t₁,
            ‖A_plus P (E (x t) t) (B (x t) t) +
              (P.c * (B (x t) t) 2 / p_minus P (p t)) • cross3 (perpZ (uVec P (p t))) eZ‖ ^ 2 *
            (P.c * p_minus P (p t) / lorentzGamma P (p t)) ∧
      0 ≤ (1 / p_minus P (p t₁)) - (1 / p_minus P (p t₀))) := by
  -- Part (i): exact derivative cancellation (pure coordinate algebra!)
  have hpart1 : ∀ t ∈ Set.Icc t₀ t₁,
      let F_d := F_LL_deriv P E B (x t) (p t) t
      let dE := totalDerivField E (x t) (vVec P (p t)) t
      let dB := totalDerivField B (x t) (vVec P (p t)) t
      let dA_minus := (1 / 2 : ℝ) • (perpZ dE + cross3 eZ (P.c • perpZ dB))
      (1 / (P.m * P.c)) * (inner ℝ (betaVec P (p t)) F_d - F_d 2) =
        P.τ₀ * (P.q / (P.m * P.c)) *
          (-(p_minus P (p t)) * dE 2 + 2 * inner ℝ (perpZ (uVec P (p t))) dA_minus) := by
    intro t _ F_d dE dB dA_minus
    have hβ : betaVec P (p t) = (1 / lorentzGamma P (p t)) • uVec P (p t) :=
      betaVec_eq_uVec_div_gamma P (p t)
    have hγne : lorentzGamma P (p t) ≠ 0 := (lorentzGamma_pos P (p t)).ne'
    have hm := P.hm.ne'; have hc := P.hc.ne'
    dsimp only [F_d, dA_minus]; unfold F_LL_deriv p_minus
    rw [hβ, real_inner_smul_right, inner_add_right, inner_cross3_self_left, add_zero]
    rw [inner_vec3, inner_vec3]
    simp only [perpZ, cross3, eZ, PiLp.toLp_apply, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    field_simp [hγne, hm, hc]
    ring
  -- Part (ii): exact along-trajectory identity when A_- ≡ 0
  have hpart2 : (∀ t ∈ Set.Icc t₀ t₁, A_minus P (E (x t) t) (B (x t) t) = 0) →
      ∀ t ∈ Set.Icc t₀ t₁,
        let Ev := E (x t) t
        let Bv := B (x t) t
        let pm := p_minus P (p t)
        let u_perp := perpZ (uVec P (p t))
        let A_p := A_plus P Ev Bv
        let xi_dot := P.c * pm / lorentzGamma P (p t)
        0 < pm ∧ 0 < xi_dot ∧
        HasDerivWithinAt (fun s => p_minus_tilde P (E (x s) s) (p s))
          (xi_dot * (-Real.exp (P.τ₀ * (P.q / (P.m * P.c)) * Ev 2) *
            ((P.q / (P.m * P.c ^ 2)) * Ev 2 +
              (2 * P.r_q / 3) * (P.q ^ 2 / (P.m ^ 2 * P.c ^ 4)) *
                ‖pm • A_p + (Ev 2) • u_perp + (P.c * Bv 2) • cross3 u_perp eZ‖ ^ 2)))
          (Set.Icc t₀ t₁) t := by
    intro hAm t ht Ev Bv pm u_perp A_p xi_dot
    have hpm_pos : 0 < pm := p_minus_pos P (p t)
    have hγ_pos : 0 < lorentzGamma P (p t) := lorentzGamma_pos P (p t)
    have hxi_pos : 0 < xi_dot := div_pos (mul_pos P.hc hpm_pos) hγ_pos
    refine ⟨hpm_pos, hxi_pos, ?_⟩
    -- Compute derivatives of E(x(s), s), B(x(s), s), and A_minus(E(x(s), s), B(x(s), s)) along trajectory
    have hE_along : HasDerivWithinAt (fun s => E (x s) s)
        (totalDerivField E (x t) (vVec P (p t)) t) (Set.Icc t₀ t₁) t := by
      have hf : HasFDerivAt (fun z : Vec3 × ℝ => E z.1 z.2)
          (fderiv ℝ (fun z : Vec3 × ℝ => E z.1 z.2) (x t, t)) (x t, t) :=
        ((hsol.hE_c1 (x t) (hsol.hx_mem t ht) t ht).differentiableAt one_ne_zero).hasFDerivAt
      have hg : HasDerivWithinAt (fun s : ℝ => (x s, s)) (vVec P (p t), 1) (Set.Icc t₀ t₁) t :=
        (hsol.hx_deriv t ht).prodMk (hasDerivWithinAt_id t (Set.Icc t₀ t₁))
      exact HasFDerivAt.comp_hasDerivWithinAt (f := fun s : ℝ => (x s, s)) t hf hg
    have hB_along : HasDerivWithinAt (fun s => B (x s) s)
        (totalDerivField B (x t) (vVec P (p t)) t) (Set.Icc t₀ t₁) t := by
      have hf : HasFDerivAt (fun z : Vec3 × ℝ => B z.1 z.2)
          (fderiv ℝ (fun z : Vec3 × ℝ => B z.1 z.2) (x t, t)) (x t, t) :=
        ((hsol.hB_c1 (x t) (hsol.hx_mem t ht) t ht).differentiableAt one_ne_zero).hasFDerivAt
      have hg : HasDerivWithinAt (fun s : ℝ => (x s, s)) (vVec P (p t), 1) (Set.Icc t₀ t₁) t :=
        (hsol.hx_deriv t ht).prodMk (hasDerivWithinAt_id t (Set.Icc t₀ t₁))
      exact HasFDerivAt.comp_hasDerivWithinAt (f := fun s : ℝ => (x s, s)) t hf hg
    set dE := totalDerivField E (x t) (vVec P (p t)) t
    set dB := totalDerivField B (x t) (vVec P (p t)) t
    set dA_minus := (1 / 2 : ℝ) • (perpZ dE + cross3 eZ (P.c • perpZ dB))
    -- Crucial observation: when t₀ = t₁, Set.Icc t₀ t₁ = {t₀} so HasDerivWithinAt is trivial!
    rcases eq_or_lt_of_le hsol.ht with rfl | hlt
    · rw [Set.Icc_self] at ht ⊢
      have hteq : t = t₀ := Set.mem_singleton_iff.mp ht
      rw [hteq]
      exact hasDerivWithinAt_iff_tendsto_slope.mpr (by simp)
    · -- When t₀ < t₁, A_minus(E(x s) s, B(x s) s) = 0 on Icc t₀ t₁ ⇒ its derivative dA_minus = 0!
      have hdAm_zero : dA_minus = 0 := by
        -- Linear map L : Vec3 × Vec3 →L[ℝ] Vec3 giving A_minus P e b
        have hAm_deriv : HasDerivWithinAt (fun s => A_minus P (E (x s) s) (B (x s) s))
            dA_minus (Set.Icc t₀ t₁) t := by
          -- Differentiate each component via EuclideanSpace.proj
          have hE0 := (EuclideanSpace.proj (0 : Fin 3)).hasFDerivAt.comp_hasDerivWithinAt t hE_along
          have hE1 := (EuclideanSpace.proj (1 : Fin 3)).hasFDerivAt.comp_hasDerivWithinAt t hE_along
          have hB0 := (EuclideanSpace.proj (0 : Fin 3)).hasFDerivAt.comp_hasDerivWithinAt t hB_along
          have hB1 := (EuclideanSpace.proj (1 : Fin 3)).hasFDerivAt.comp_hasDerivWithinAt t hB_along
          -- Write A_minus in coordinates: (1/2) * (E_0 - c B_1, E_1 + c B_0, 0)
          have heq : (fun s => A_minus P (E (x s) s) (B (x s) s)) =
              fun s => ((1 / 2 : ℝ) * ((E (x s) s) 0 - P.c * (B (x s) s) 1)) • eX +
                       ((1 / 2 : ℝ) * ((E (x s) s) 1 + P.c * (B (x s) s) 0)) • eY := by
            ext s i; fin_cases i <;>
              simp [A_minus, perpZ, cross3, eX, eY, eZ, PiLp.toLp_apply] <;> ring
          rw [heq]
          have hd0 : HasDerivWithinAt (fun s => (1 / 2 : ℝ) * ((E (x s) s) 0 - P.c * (B (x s) s) 1))
              ((1 / 2 : ℝ) * (dE 0 - P.c * dB 1)) (Set.Icc t₀ t₁) t :=
            (hE0.sub (hB1.const_mul P.c)).const_mul (1 / 2 : ℝ)
          have hd1 : HasDerivWithinAt (fun s => (1 / 2 : ℝ) * ((E (x s) s) 1 + P.c * (B (x s) s) 0))
              ((1 / 2 : ℝ) * (dE 1 + P.c * dB 0)) (Set.Icc t₀ t₁) t :=
            (hE1.add (hB0.const_mul P.c)).const_mul (1 / 2 : ℝ)
          refine (hd0.smul_const eX |>.add (hd1.smul_const eY)).congr_deriv ?_
          ext i; fin_cases i <;>
            simp [dA_minus, perpZ, cross3, eX, eY, eZ, PiLp.toLp_apply] <;> ring
        have hzero_deriv : HasDerivWithinAt (fun s => A_minus P (E (x s) s) (B (x s) s))
            0 (Set.Icc t₀ t₁) t := by
          refine (hasDerivWithinAt_const t (Set.Icc t₀ t₁) (0 : Vec3)).congr hAm (hAm t ht)
        exact (uniqueDiffOn_Icc hlt t ht).eq_deriv _ hAm_deriv hzero_deriv
      -- Now differentiate p_minus P (p s) = γ(s) - u_z(s)
      have hγ_d := hasDerivWithinAt_lorentzGamma P (hsol.hp_deriv t ht)
      have huz_d : HasDerivWithinAt (fun s => (uVec P (p s)) 2)
          ((V_LL P E B (x t, p t) t).2 2 / (P.m * P.c)) (Set.Icc t₀ t₁) t := by
        have h1 := (EuclideanSpace.proj (2 : Fin 3)).hasFDerivAt.comp_hasDerivWithinAt t
          ((hsol.hp_deriv t ht).const_smul (1 / (P.m * P.c)))
        refine h1.congr_deriv ?_
        simp [EuclideanSpace.proj, div_eq_inv_mul]
      have hpm_d : HasDerivWithinAt (fun s => p_minus P (p s))
          ((1 / (P.m * P.c)) * (inner ℝ (betaVec P (p t)) (V_LL P E B (x t, p t) t).2 -
            (V_LL P E B (x t, p t) t).2 2)) (Set.Icc t₀ t₁) t := by
        refine (hγ_d.sub huz_d).congr_deriv ?_; ring
      -- Differentiate exp(τ₀ (q/(mc)) E_z(x(s), s))
      have hEz_d : HasDerivWithinAt (fun s => (E (x s) s) 2) (dE 2) (Set.Icc t₀ t₁) t := by
        simpa [Function.comp_def, EuclideanSpace.proj] using
          (EuclideanSpace.proj (2 : Fin 3) : Vec3 →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivWithinAt t hE_along
      have hexp_d : HasDerivWithinAt
          (fun s => Real.exp (P.τ₀ * (P.q / (P.m * P.c)) * (E (x s) s) 2))
          (Real.exp (P.τ₀ * (P.q / (P.m * P.c)) * Ev 2) * (P.τ₀ * (P.q / (P.m * P.c)) * dE 2))
          (Set.Icc t₀ t₁) t :=
        (hEz_d.const_mul (P.τ₀ * (P.q / (P.m * P.c)))).exp
      have htilde_d := hexp_d.mul hpm_d
      refine htilde_d.congr_deriv ?_
      -- Now pure polynomial algebra! Extract A_minus = 0 ⇒ c B_1 = E_0 and c B_0 = -E_1!
      have hAm_t := hAm t ht
      have hB1_eq : P.c * Bv 1 = Ev 0 := by
        have h0 := congr_arg (fun v : Vec3 => v 0) hAm_t
        simp [A_minus, perpZ, cross3, eZ, PiLp.toLp_apply] at h0
        linarith
      have hB0_eq : P.c * Bv 0 = -Ev 1 := by
        have h1 := congr_arg (fun v : Vec3 => v 1) hAm_t
        simp [A_minus, perpZ, cross3, eZ, PiLp.toLp_apply] at h1
        linarith
      -- Split (V_LL).2 = q • F_L + F_LL_deriv + F_LL_quad and use hpart1 + hdAm_zero!
      have hderiv_part := hpart1 t ht
      dsimp only at hderiv_part
      change (1 / (P.m * P.c)) * (inner ℝ (betaVec P (p t)) (F_LL_deriv P E B (x t) (p t) t) -
          (F_LL_deriv P E B (x t) (p t) t) 2) =
        P.τ₀ * (P.q / (P.m * P.c)) *
          (-(p_minus P (p t)) * dE 2 + 2 * inner ℝ (perpZ (uVec P (p t))) dA_minus) at hderiv_part
      rw [hdAm_zero, inner_zero_right, mul_zero, add_zero] at hderiv_part
      have hV2_split :
          (1 / (P.m * P.c)) * (inner ℝ (betaVec P (p t)) (V_LL P E B (x t, p t) t).2 -
            (V_LL P E B (x t, p t) t).2 2) =
          (1 / (P.m * P.c)) * (inner ℝ (betaVec P (p t)) (P.q • lorentzField P Ev Bv (p t)) -
            (P.q • lorentzField P Ev Bv (p t)) 2) +
          (1 / (P.m * P.c)) * (inner ℝ (betaVec P (p t)) (F_LL_deriv P E B (x t) (p t) t) -
            (F_LL_deriv P E B (x t) (p t) t) 2) +
          (1 / (P.m * P.c)) * (inner ℝ (betaVec P (p t)) (F_LL_quad P Ev Bv (p t)) -
            (F_LL_quad P Ev Bv (p t)) 2) := by
        change (1 / (P.m * P.c)) *
          (inner ℝ (betaVec P (p t)) (P.q • lorentzField P Ev Bv (p t) +
              F_LL_deriv P E B (x t) (p t) t + F_LL_quad P Ev Bv (p t)) -
            (P.q • lorentzField P Ev Bv (p t) +
              F_LL_deriv P E B (x t) (p t) t + F_LL_quad P Ev Bv (p t)) 2) = _
        rw [inner_add_right, inner_add_right]
        simp only [PiLp.add_apply]
        ring
      rw [hV2_split, hderiv_part]
      -- The derivative term cancels `exp * (τ₀ q/(mc) dE_2) * pm` identically!
      -- What remains is the Lorentz term + quadratic term, both pure polynomials in coordinates!
      have hγ_sq : (lorentzGamma P (p t)) ^ 2 =
          1 + (uVec P (p t) 0) ^ 2 + (uVec P (p t) 1) ^ 2 + (uVec P (p t) 2) ^ 2 := by
        rw [lorentzGamma_sq, norm_sq_vec3]; ring
      have hβ_eq : betaVec P (p t) = (1 / lorentzGamma P (p t)) • uVec P (p t) :=
        betaVec_eq_uVec_div_gamma P (p t)
      have hτ : P.τ₀ = (2 * P.r_q / 3) / P.c := by unfold PhysParams.τ₀; ring
      -- Let's evaluate the Lorentz part and quadratic part directly in coordinates!
      have hLor_quad :
          (1 / (P.m * P.c)) * (inner ℝ (betaVec P (p t)) (P.q • lorentzField P Ev Bv (p t)) -
            (P.q • lorentzField P Ev Bv (p t)) 2) +
          (1 / (P.m * P.c)) * (inner ℝ (betaVec P (p t)) (F_LL_quad P Ev Bv (p t)) -
            (F_LL_quad P Ev Bv (p t)) 2) =
          -(xi_dot * ((P.q / (P.m * P.c ^ 2)) * Ev 2 +
            (2 * P.r_q / 3) * (P.q ^ 2 / (P.m ^ 2 * P.c ^ 4)) *
              ‖pm • A_p + (Ev 2) • u_perp + (P.c * Bv 2) • cross3 u_perp eZ‖ ^ 2)) := by
        unfold lorentzField F_LL_quad wEffSq lorentzField
        rw [hβ_eq, hτ]
        dsimp only [xi_dot, pm, A_p, u_perp]
        unfold p_minus A_plus perpZ
        rw [norm_sq_vec3, norm_sq_vec3, inner_vec3, inner_vec3, inner_vec3]
        simp only [cross3, eZ, PiLp.toLp_apply, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply,
          smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        have hγne := hγ_pos.ne'; have hm := P.hm.ne'; have hc := P.hc.ne'
        have hB0 : Bv 0 = -Ev 1 / P.c := by field_simp [hc]; linarith
        have hB1 : Bv 1 = Ev 0 / P.c := by field_simp [hc]; linarith
        rw [hB0, hB1]
        field_simp [hγne, hm, hc]
        -- Eliminate all γ^k (k ≥ 2) using γ^2 = 1 + u₀^2 + u₁^2 + u₂^2!
        set γv := lorentzGamma P (p t)
        have hγ4 : γv ^ 4 = (γv ^ 2) ^ 2 := by ring
        have hγ3 : γv ^ 3 = γv * γv ^ 2 := by ring
        ring_nf
        rw [show γv ^ 4 = (γv ^ 2) ^ 2 by ring, show γv ^ 3 = γv * γv ^ 2 by ring, hγ_sq]
        ring
      calc Real.exp (P.τ₀ * (P.q / (P.m * P.c)) * Ev 2) * (P.τ₀ * (P.q / (P.m * P.c)) * dE 2) * p_minus P (p t) +
            Real.exp (P.τ₀ * (P.q / (P.m * P.c)) * Ev 2) *
              (1 / (P.m * P.c) * (inner ℝ (betaVec P (p t)) (P.q • lorentzField P Ev Bv (p t)) -
                (P.q • lorentzField P Ev Bv (p t)) 2) +
              P.τ₀ * (P.q / (P.m * P.c)) * (-p_minus P (p t) * dE 2) +
              1 / (P.m * P.c) * (inner ℝ (betaVec P (p t)) (F_LL_quad P Ev Bv (p t)) -
                (F_LL_quad P Ev Bv (p t)) 2))
          = Real.exp (P.τ₀ * (P.q / (P.m * P.c)) * Ev 2) *
              (1 / (P.m * P.c) * (inner ℝ (betaVec P (p t)) (P.q • lorentzField P Ev Bv (p t)) -
                (P.q • lorentzField P Ev Bv (p t)) 2) +
              1 / (P.m * P.c) * (inner ℝ (betaVec P (p t)) (F_LL_quad P Ev Bv (p t)) -
                (F_LL_quad P Ev Bv (p t)) 2)) := by ring
        _ = Real.exp (P.τ₀ * (P.q / (P.m * P.c)) * Ev 2) *
              (-(xi_dot * ((P.q / (P.m * P.c ^ 2)) * Ev 2 +
                (2 * P.r_q / 3) * (P.q ^ 2 / (P.m ^ 2 * P.c ^ 4)) *
                  ‖pm • A_p + (Ev 2) • u_perp + (P.c * Bv 2) • cross3 u_perp eZ‖ ^ 2))) := by rw [hLor_quad]
        _ = _ := by ring
  -- Part (iii): E_z ≡ 0 integral law
  have hpart3 : (∀ t ∈ Set.Icc t₀ t₁, A_minus P (E (x t) t) (B (x t) t) = 0 ∧ (E (x t) t) 2 = 0) →
      (1 / p_minus P (p t₁)) - (1 / p_minus P (p t₀)) =
        (2 * P.r_q / 3) * (P.q ^ 2 / (P.m ^ 2 * P.c ^ 4)) *
          ∫ t in t₀..t₁,
            ‖A_plus P (E (x t) t) (B (x t) t) +
              (P.c * (B (x t) t) 2 / p_minus P (p t)) • cross3 (perpZ (uVec P (p t))) eZ‖ ^ 2 *
            (P.c * p_minus P (p t) / lorentzGamma P (p t)) ∧
      0 ≤ (1 / p_minus P (p t₁)) - (1 / p_minus P (p t₀)) := by
    intro hAmEz
    have hAm : ∀ t ∈ Set.Icc t₀ t₁, A_minus P (E (x t) t) (B (x t) t) = 0 := fun t ht => (hAmEz t ht).1
    have hEz : ∀ t ∈ Set.Icc t₀ t₁, (E (x t) t) 2 = 0 := fun t ht => (hAmEz t ht).2
    -- Differentiate 1 / p_minus P (p s) on [t₀, t₁] using hpart2!
    have hinv_deriv : ∀ t ∈ Set.Icc t₀ t₁,
        HasDerivWithinAt (fun s => 1 / p_minus P (p s))
          ((2 * P.r_q / 3) * (P.q ^ 2 / (P.m ^ 2 * P.c ^ 4)) *
            (‖A_plus P (E (x t) t) (B (x t) t) +
              (P.c * (B (x t) t) 2 / p_minus P (p t)) • cross3 (perpZ (uVec P (p t))) eZ‖ ^ 2 *
              (P.c * p_minus P (p t) / lorentzGamma P (p t))))
          (Set.Icc t₀ t₁) t := by
      intro t ht
      obtain ⟨hpm_pos, _, htd⟩ := hpart2 hAm t ht
      have hcongr : ∀ s ∈ Set.Icc t₀ t₁, p_minus_tilde P (E (x s) s) (p s) = p_minus P (p s) := by
        intro s hs; unfold p_minus_tilde; rw [hEz s hs, mul_zero, Real.exp_zero, one_mul]
      have hpm_d : HasDerivWithinAt (fun s => p_minus P (p s))
          ((P.c * p_minus P (p t) / lorentzGamma P (p t)) *
            (-(2 * P.r_q / 3) * (P.q ^ 2 / (P.m ^ 2 * P.c ^ 4)) *
              ‖p_minus P (p t) • A_plus P (E (x t) t) (B (x t) t) +
                (P.c * (B (x t) t) 2) • cross3 (perpZ (uVec P (p t))) eZ‖ ^ 2))
          (Set.Icc t₀ t₁) t := by
        have h1 := htd.congr (fun s hs => (hcongr s hs).symm) (hcongr t ht).symm
        refine h1.congr_deriv ?_
        rw [hEz t ht, mul_zero, Real.exp_zero, mul_zero, zero_add, zero_smul, add_zero]
        ring
      have h1div := (hasDerivWithinAt_const t (Set.Icc t₀ t₁) (1 : ℝ)).div hpm_d hpm_pos.ne'
      refine h1div.congr_deriv ?_
      have hfac : p_minus P (p t) • A_plus P (E (x t) t) (B (x t) t) +
          (P.c * (B (x t) t) 2) • cross3 (perpZ (uVec P (p t))) eZ =
          p_minus P (p t) • (A_plus P (E (x t) t) (B (x t) t) +
            (P.c * (B (x t) t) 2 / p_minus P (p t)) • cross3 (perpZ (uVec P (p t))) eZ) := by
        rw [smul_add, smul_smul, mul_div_cancel₀ _ hpm_pos.ne']
      rw [hfac, norm_smul, Real.norm_eq_abs, abs_of_pos hpm_pos, mul_pow]
      field_simp [hpm_pos.ne']
      ring
    -- Apply FTC on [t₀, t₁]
    have hx_cont : ContinuousOn x (Set.Icc t₀ t₁) := fun t ht => (hsol.hx_deriv t ht).continuousWithinAt
    have hp_cont : ContinuousOn p (Set.Icc t₀ t₁) := fun t ht => (hsol.hp_deriv t ht).continuousWithinAt
    have hE_cont : ContinuousOn (fun t => E (x t) t) (Set.Icc t₀ t₁) := by
      intro t ht
      have hc : ContinuousAt (fun z : Vec3 × ℝ => E z.1 z.2) (x t, t) :=
        (hsol.hE_c1 (x t) (hsol.hx_mem t ht) t ht).continuousAt
      have hpair : ContinuousWithinAt (fun s : ℝ => (x s, s)) (Set.Icc t₀ t₁) t :=
        (hx_cont t ht).prodMk continuousWithinAt_id
      exact ContinuousAt.comp_continuousWithinAt (f := fun s : ℝ => (x s, s)) hc hpair
    have hB_cont : ContinuousOn (fun t => B (x t) t) (Set.Icc t₀ t₁) := by
      intro t ht
      have hc : ContinuousAt (fun z : Vec3 × ℝ => B z.1 z.2) (x t, t) :=
        (hsol.hB_c1 (x t) (hsol.hx_mem t ht) t ht).continuousAt
      have hpair : ContinuousWithinAt (fun s : ℝ => (x s, s)) (Set.Icc t₀ t₁) t :=
        (hx_cont t ht).prodMk continuousWithinAt_id
      exact ContinuousAt.comp_continuousWithinAt (f := fun s : ℝ => (x s, s)) hc hpair
    have hγ_cont : ContinuousOn (fun t => lorentzGamma P (p t)) (Set.Icc t₀ t₁) := by
      have h1 : ContinuousOn (fun t => ‖uVec P (p t)‖) (Set.Icc t₀ t₁) :=
        continuous_norm.comp_continuousOn (hp_cont.const_smul (1 / (P.m * P.c)))
      exact Continuous.comp_continuousOn Real.continuous_sqrt (continuousOn_const.add (h1.pow 2))
    have hu_cont : ContinuousOn (fun t => uVec P (p t)) (Set.Icc t₀ t₁) :=
      hp_cont.const_smul (1 / (P.m * P.c))
    have hpm_cont : ContinuousOn (fun t => p_minus P (p t)) (Set.Icc t₀ t₁) :=
      hγ_cont.sub ((EuclideanSpace.proj (2 : Fin 3)).continuous.comp_continuousOn hu_cont)
    have hinv_cont : ContinuousOn (fun t => 1 / p_minus P (p t)) (Set.Icc t₀ t₁) :=
      continuousOn_const.div hpm_cont (fun t _ => (p_minus_pos P (p t)).ne')
    have hAp_cont : ContinuousOn (fun t => A_plus P (E (x t) t) (B (x t) t)) (Set.Icc t₀ t₁) := by
      have heq : (fun t => A_plus P (E (x t) t) (B (x t) t)) =
          fun t => ((1 / 2 : ℝ) * ((E (x t) t) 0 + P.c * (B (x t) t) 1)) • eX +
                   ((1 / 2 : ℝ) * ((E (x t) t) 1 - P.c * (B (x t) t) 0)) • eY := by
        ext t i; fin_cases i <;>
          simp [A_plus, perpZ, cross3, eX, eY, eZ, PiLp.toLp_apply]
      rw [heq]
      refine ContinuousOn.add ?_ ?_
      · exact ((continuousOn_const.mul
          (((EuclideanSpace.proj (0 : Fin 3)).continuous.comp_continuousOn hE_cont).add
            (continuousOn_const.mul ((EuclideanSpace.proj (1 : Fin 3)).continuous.comp_continuousOn hB_cont)))).smul
          continuousOn_const)
      · exact ((continuousOn_const.mul
          (((EuclideanSpace.proj (1 : Fin 3)).continuous.comp_continuousOn hE_cont).sub
            (continuousOn_const.mul ((EuclideanSpace.proj (0 : Fin 3)).continuous.comp_continuousOn hB_cont)))).smul
          continuousOn_const)
    have huc_cont : ContinuousOn (fun t => cross3 (perpZ (uVec P (p t))) eZ) (Set.Icc t₀ t₁) := by
      have heq : (fun t => cross3 (perpZ (uVec P (p t))) eZ) =
          fun t => ((uVec P (p t)) 1) • eX + (-((uVec P (p t)) 0)) • eY := by
        ext t i; fin_cases i <;>
          simp [perpZ, cross3, eX, eY, eZ, PiLp.toLp_apply]
      rw [heq]
      exact (((EuclideanSpace.proj (1 : Fin 3)).continuous.comp_continuousOn hu_cont).smul continuousOn_const).add
        ((((EuclideanSpace.proj (0 : Fin 3)).continuous.comp_continuousOn hu_cont).neg).smul continuousOn_const)
    have hint_cont : ContinuousOn (fun t =>
        ‖A_plus P (E (x t) t) (B (x t) t) +
          (P.c * (B (x t) t) 2 / p_minus P (p t)) • cross3 (perpZ (uVec P (p t))) eZ‖ ^ 2 *
        (P.c * p_minus P (p t) / lorentzGamma P (p t))) (Set.Icc t₀ t₁) := by
      refine ContinuousOn.mul ?_ ?_
      · refine (continuous_norm.comp_continuousOn ?_).pow 2
        have hsc : ContinuousOn (fun t => P.c * (B (x t) t) 2 / p_minus P (p t)) (Set.Icc t₀ t₁) :=
          (continuousOn_const.mul ((EuclideanSpace.proj (2 : Fin 3)).continuous.comp_continuousOn hB_cont)).div
            hpm_cont (fun t _ => (p_minus_pos P (p t)).ne')
        exact hAp_cont.add (hsc.smul huc_cont)
      · exact (continuousOn_const.mul hpm_cont).div hγ_cont (fun t _ => (lorentzGamma_pos P (p t)).ne')
    have hftc : (∫ t in t₀..t₁,
          (2 * P.r_q / 3) * (P.q ^ 2 / (P.m ^ 2 * P.c ^ 4)) *
            (‖A_plus P (E (x t) t) (B (x t) t) +
              (P.c * (B (x t) t) 2 / p_minus P (p t)) • cross3 (perpZ (uVec P (p t))) eZ‖ ^ 2 *
            (P.c * p_minus P (p t) / lorentzGamma P (p t)))) =
        (1 / p_minus P (p t₁)) - (1 / p_minus P (p t₀)) := by
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hsol.ht hinv_cont ?_
        ((continuousOn_const.mul hint_cont).intervalIntegrable_of_Icc hsol.ht)
      intro t ht'
      exact (hinv_deriv t (Set.Ioo_subset_Icc_self ht')).hasDerivAt (Icc_mem_nhds ht'.1 ht'.2)
    rw [intervalIntegral.integral_const_mul] at hftc
    refine ⟨hftc.symm, ?_⟩
    rw [← hftc]
    have hcoeff : 0 ≤ (2 * P.r_q / 3) * (P.q ^ 2 / (P.m ^ 2 * P.c ^ 4)) := by
      have := P.r_q_pos; have := P.hm; have := P.hc; positivity
    refine mul_nonneg hcoeff (intervalIntegral.integral_nonneg hsol.ht fun t _ => ?_)
    have := P.hc; have := p_minus_pos P (p t); have := lorentzGamma_pos P (p t)
    positivity
  exact ⟨hpart1, hpart2, hpart3⟩

/-- **Remark 1.1 proof:** holomorphic transverse multipole waves satisfy all four vacuum Maxwell
equations everywhere on $\mathbb{R}^3 \times \mathbb{R}$, with $\mathbf{A}_- = \mathbf{0}$ and $E_z = B_z = 0$. -/
theorem remark_1_1_holomorphic_vacuum_maxwell_proof
    (P : PhysParams) {f : ℂ → ℂ} {h : ℝ → ℝ}
    (hf : Differentiable ℂ f) (hh : Differentiable ℝ h) :
    let E : Vec3 → ℝ → Vec3 := fun x t =>
      let w : ℂ := f ⟨x 0, x 1⟩
      let hval : ℝ := h (P.c * t - x 2)
      WithLp.toLp 2 ![w.re * hval, -w.im * hval, 0]
    let B : Vec3 → ℝ → Vec3 := fun x t =>
      let w : ℂ := f ⟨x 0, x 1⟩
      let hval : ℝ := h (P.c * t - x 2)
      WithLp.toLp 2 ![w.im * hval / P.c, w.re * hval / P.c, 0]
    ∀ x t, SatisfiesMaxwellAt P E B (fun _ _ => 0) (fun _ _ => 0) x t ∧
      A_minus P (E x t) (B x t) = 0 ∧ (E x t) 2 = 0 ∧ (B x t) 2 = 0 := by
  intro E B x t
  -- Let z = x 0 + i x 1, w = f z, w' = deriv f z = u + i v (Cauchy-Riemann!)
  set z : ℂ := ⟨x 0, x 1⟩
  set w : ℂ := f z
  set w' : ℂ := deriv f z
  set ξ : ℝ := P.c * t - x 2
  set hv : ℝ := h ξ
  set hv' : ℝ := deriv h ξ
  -- Real fderiv of y ↦ f ⟨y 0, y 1⟩ at x is v ↦ w' * ⟨v 0, v 1⟩
  let toC : Vec3 →L[ℝ] ℂ :=
    (EuclideanSpace.proj (0 : Fin 3)).smulRight (1 : ℂ) +
    (EuclideanSpace.proj (1 : Fin 3)).smulRight Complex.I
  have htoC_apply : ∀ y : Vec3, toC y = ⟨y 0, y 1⟩ := by
    intro y; apply Complex.ext <;> simp [toC, EuclideanSpace.proj]
  let mulW' : ℂ →L[ℝ] ℂ := (ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) w').restrictScalars ℝ
  have hf_fderiv : HasFDerivAt (fun y : Vec3 => f ⟨y 0, y 1⟩) (mulW'.comp toC) x := by
    have h1 : HasFDerivAt f mulW' z :=
      (hf z).hasDerivAt.hasFDerivAt.restrictScalars ℝ
    have h2 : HasFDerivAt (fun y : Vec3 => (⟨y 0, y 1⟩ : ℂ)) toC x := by
      have heq : (fun y : Vec3 => (⟨y 0, y 1⟩ : ℂ)) = fun y => toC y := funext fun y => (htoC_apply y).symm
      rw [heq]
      exact toC.hasFDerivAt
    exact h1.comp x h2
  have hre_fd : HasFDerivAt (fun y : Vec3 => (f ⟨y 0, y 1⟩).re)
      (Complex.reCLM.comp (mulW'.comp toC)) x :=
    Complex.reCLM.hasFDerivAt.comp x hf_fderiv
  have him_fd : HasFDerivAt (fun y : Vec3 => (f ⟨y 0, y 1⟩).im)
      (Complex.imCLM.comp (mulW'.comp toC)) x :=
    Complex.imCLM.hasFDerivAt.comp x hf_fderiv
  have hh_fd : HasFDerivAt (fun y : Vec3 => h (P.c * t - y 2))
      ((-hv') • (EuclideanSpace.proj (2 : Fin 3) : Vec3 →L[ℝ] ℝ)) x := by
    have hsub : HasFDerivAt (fun y : Vec3 => P.c * t - y 2)
        (-(EuclideanSpace.proj (2 : Fin 3) : Vec3 →L[ℝ] ℝ)) x :=
      (EuclideanSpace.proj (2 : Fin 3) : Vec3 →L[ℝ] ℝ).hasFDerivAt.const_sub (P.c * t)
    simpa [Function.comp_def, smul_neg, neg_smul] using
      (hh ξ).hasDerivAt.comp_hasFDerivAt x hsub
  -- Spatial fderiv of E(·, t) and B(·, t) at x applied to any direction v : Vec3
  have hE_fd : ∀ v : Vec3,
      fderiv ℝ (fun y => E y t) x v =
        WithLp.toLp 2 ![
          (w'.re * v 0 - w'.im * v 1) * hv - w.re * hv' * v 2,
          -(w'.im * v 0 + w'.re * v 1) * hv + w.im * hv' * v 2,
          0] := by
    have hE_eq : (fun y => E y t) =
        fun y => ((f ⟨y 0, y 1⟩).re * h (P.c * t - y 2)) • eX +
                 (-(f ⟨y 0, y 1⟩).im * h (P.c * t - y 2)) • eY := by
      ext y i; fin_cases i <;> simp [E, eX, eY]
    have h0 := (hre_fd.mul hh_fd).smul_const eX
    have h1 := (him_fd.neg.mul hh_fd).smul_const eY
    have hsum := h0.add h1
    have hsum' : HasFDerivAt (fun y => E y t) _ x :=
      hsum.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => congr_fun hE_eq y)
    rw [hsum'.fderiv]
    intro v
    ext i; fin_cases i <;>
      simp [ContinuousLinearMap.smulRight_apply, htoC_apply, EuclideanSpace.proj, eX, eY,
        mulW', hv, w, w', z] <;> ring
  have hB_fd : ∀ v : Vec3,
      fderiv ℝ (fun y => B y t) x v =
        WithLp.toLp 2 ![
          ((w'.im * v 0 + w'.re * v 1) * hv - w.im * hv' * v 2) / P.c,
          ((w'.re * v 0 - w'.im * v 1) * hv - w.re * hv' * v 2) / P.c,
          0] := by
    have hB_eq : (fun y => B y t) =
        fun y => ((P.c⁻¹ : ℝ) * ((f ⟨y 0, y 1⟩).im * h (P.c * t - y 2))) • eX +
                 ((P.c⁻¹ : ℝ) * ((f ⟨y 0, y 1⟩).re * h (P.c * t - y 2))) • eY := by
      ext y i; fin_cases i <;> simp [B, eX, eY, div_eq_inv_mul]
    have h0 := ((him_fd.mul hh_fd).const_mul P.c⁻¹).smul_const eX
    have h1 := ((hre_fd.mul hh_fd).const_mul P.c⁻¹).smul_const eY
    have hsum := h0.add h1
    have hsum' : HasFDerivAt (fun y => B y t) _ x :=
      hsum.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => congr_fun hB_eq y)
    rw [hsum'.fderiv]
    intro v
    ext i; fin_cases i <;>
      simp [ContinuousLinearMap.smulRight_apply, htoC_apply, EuclideanSpace.proj, eX, eY,
        mulW', hv, w, w', z, div_eq_inv_mul] <;> ring
  -- Time derivatives of E(x, ·) and B(x, ·) at t
  have hh_td : HasDerivAt (fun s => h (P.c * s - x 2)) (hv' * P.c) t := by
    have hlin : HasDerivAt (fun s => P.c * s - x 2) P.c t := by
      simpa using ((hasDerivAt_id t).const_mul P.c).sub_const (x 2)
    exact (hh ξ).hasDerivAt.comp t hlin
  have hE_td : timeDeriv E x t = WithLp.toLp 2 ![w.re * hv' * P.c, -w.im * hv' * P.c, 0] := by
    unfold timeDeriv
    have hE_eq : E x = fun s => (w.re * h (P.c * s - x 2)) • eX + (-w.im * h (P.c * s - x 2)) • eY := by
      ext s i; fin_cases i <;> simp [E, w, z, eX, eY]
    have hd : HasDerivAt (E x) _ t :=
      (((hh_td.const_mul w.re).smul_const eX).add ((hh_td.const_mul (-w.im)).smul_const eY)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun s => congr_fun hE_eq s)
    rw [hd.deriv]
    ext i; fin_cases i <;> simp [eX, eY] <;> ring
  have hB_td : timeDeriv B x t = WithLp.toLp 2 ![w.im * hv', w.re * hv', 0] := by
    unfold timeDeriv
    have hB_eq : B x = fun s => (w.im * h (P.c * s - x 2) / P.c) • eX + (w.re * h (P.c * s - x 2) / P.c) • eY := by
      ext s i; fin_cases i <;> simp [B, w, z, eX, eY]
    have hd : HasDerivAt (B x) _ t :=
      ((((hh_td.const_mul w.im).div_const P.c).smul_const eX).add
        (((hh_td.const_mul w.re).div_const P.c).smul_const eY)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun s => congr_fun hB_eq s)
    rw [hd.deriv]
    ext i; fin_cases i <;> simp [eX, eY] <;> field_simp [P.hc.ne']
  -- Verify all four Maxwell equations + A_- = 0 + E_z = 0 + B_z = 0
  have htrace_basis : ∀ F : Vec3 → Vec3,
      spatialDiv F x = (fderiv ℝ F x eX) 0 + (fderiv ℝ F x eY) 1 + (fderiv ℝ F x eZ) 2 := by
    intro F
    unfold spatialDiv
    let b := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
    rw [LinearMap.trace_eq_matrix_trace ℝ b]
    simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_three, LinearMap.toMatrix_apply,
      ContinuousLinearMap.coe_coe, b, OrthonormalBasis.coe_toBasis,
      OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_apply,
      EuclideanSpace.basisFun_repr]
    have hb0 : EuclideanSpace.single (0 : Fin 3) (1 : ℝ) = eX := by
      ext i; fin_cases i <;> simp [eX, EuclideanSpace.single]
    have hb1 : EuclideanSpace.single (1 : Fin 3) (1 : ℝ) = eY := by
      ext i; fin_cases i <;> simp [eY, EuclideanSpace.single]
    have hb2 : EuclideanSpace.single (2 : Fin 3) (1 : ℝ) = eZ := by
      ext i; fin_cases i <;> simp [eZ, EuclideanSpace.single]
    rw [hb0, hb1, hb2]
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · rw [htrace_basis, hE_fd, hE_fd, hE_fd]
    simp [eX, eY, eZ]
  · rw [htrace_basis, hB_fd, hB_fd, hB_fd]
    simp [eX, eY, eZ]; ring
  · rw [hB_td]
    ext i; fin_cases i <;>
      simp [spatialCurl, hE_fd, eX, eY, eZ]
  · rw [hE_td]
    have hc := P.hc.ne'
    ext i; fin_cases i <;>
      simp [spatialCurl, hB_fd, eX, eY, eZ] <;> field_simp [hc]
  · have hc := P.hc.ne'
    ext i; fin_cases i <;>
      simp [A_minus, E, B, perpZ, cross3, eZ] <;> field_simp [hc] <;> ring
  · simp [E]
  · simp [B]

end RadiationReaction
