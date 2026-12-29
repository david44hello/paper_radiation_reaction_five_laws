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
# Proofs of Theorem 2 (All 4 Parts): 3D Synchrotron-Burnoff Ceiling, Full-LL Corollary, and Escape Alternatives
-/

/-- Exact coordinate-free ideal-MHD sum-of-squares identity:
whenever `⟪E, B⟫ = 0`, setting `b = c • B`,
`‖E‖² * wEffSq P E B p = (‖b‖² - ‖E‖²) * ⟪E, β⟫² + ⟪E, F_L⟫²`. -/
theorem ideal_mhd_sos_identity (P : PhysParams) (E B p : Vec3) (hEB : inner ℝ E B = 0) :
    ‖E‖ ^ 2 * wEffSq P E B p =
      (P.c ^ 2 * ‖B‖ ^ 2 - ‖E‖ ^ 2) * (inner ℝ E (betaVec P p)) ^ 2 +
        (inner ℝ E (lorentzField P E B p)) ^ 2 := by
  let b : Vec3 := P.c • B
  let β : Vec3 := betaVec P p
  have hEb : inner ℝ E b = 0 := by
    dsimp only [b]; rw [real_inner_smul_right, hEB, mul_zero]
  have hb_norm_sq : ‖b‖ ^ 2 = P.c ^ 2 * ‖B‖ ^ 2 := by
    dsimp only [b]; rw [norm_smul, Real.norm_eq_abs, abs_of_pos P.hc, mul_pow]
  -- E × (β × b) = ⟪E, b⟫ • β - ⟪E, β⟫ • b = -⟪E, β⟫ • b
  have htriple : cross3 E (cross3 β b) = -(inner ℝ E β) • b := by
    rw [cross3_anticomm E (cross3 β b), cross3_cross3_left β b E,
        real_inner_comm E b, hEb, zero_smul, sub_zero, real_inner_comm E β, neg_smul]
  have hlag := norm_cross3_sq_add_inner_sq E (cross3 β b)
  rw [htriple, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs] at hlag
  -- ‖E‖² ‖β × b‖² = ⟪E, β⟫² ‖b‖² + ⟪E, β × b⟫²
  have hFL_sq : ‖lorentzField P E B p‖ ^ 2 =
      ‖E‖ ^ 2 + 2 * inner ℝ E (cross3 β b) + ‖cross3 β b‖ ^ 2 := by
    unfold lorentzField
    change ‖E + cross3 β b‖ ^ 2 = _
    rw [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_add_right,
        real_inner_comm (cross3 β b) E, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
    ring
  have hEFL : inner ℝ E (lorentzField P E B p) = ‖E‖ ^ 2 + inner ℝ E (cross3 β b) := by
    unfold lorentzField
    change inner ℝ E (E + cross3 β b) = _
    rw [inner_add_right, real_inner_self_eq_norm_sq]
  unfold wEffSq
  rw [hFL_sq, hEFL, ← hb_norm_sq]
  change ‖E‖ ^ 2 * (‖E‖ ^ 2 + 2 * inner ℝ E (cross3 β b) + ‖cross3 β b‖ ^ 2 - (inner ℝ E β) ^ 2) = _
  nlinarith [hlag]

/-- Ideal-MHD inner-product bound: if `⟪E, B⟫ = 0` and `‖E‖ ≤ β_fl * c * ‖B‖` with `0 ≤ β_fl < 1`,
then `|⟪E, β⟫| ≤ (√(1 - β_fl²))⁻¹ * β_fl * wEff P E B p`. -/
theorem ideal_mhd_inner_le (P : PhysParams) {β_fl : ℝ} (hβ0 : 0 ≤ β_fl) (hβ1 : β_fl < 1)
    (E B p : Vec3) (hEB : inner ℝ E B = 0) (hE : ‖E‖ ≤ β_fl * P.c * ‖B‖) :
    |inner ℝ E (betaVec P p)| ≤ (Real.sqrt (1 - β_fl ^ 2))⁻¹ * β_fl * wEff P E B p := by
  have h1m : 0 < 1 - β_fl ^ 2 := by nlinarith
  have hsqrt_pos : 0 < Real.sqrt (1 - β_fl ^ 2) := Real.sqrt_pos.mpr h1m
  rcases eq_or_lt_of_le (norm_nonneg E) with hE0 | hEpos
  · have hEz : E = 0 := norm_eq_zero.mp hE0.symm
    rw [hEz, inner_zero_left, abs_zero]
    exact mul_nonneg (mul_nonneg (inv_nonneg.mpr hsqrt_pos.le) hβ0) (wEff_nonneg P 0 B p)
  · have hβ_pos : 0 < β_fl := by
      by_contra hle
      have h0 : β_fl = 0 := le_antisymm (not_lt.mp hle) hβ0
      rw [h0, zero_mul, zero_mul] at hE; linarith
    have hsos := ideal_mhd_sos_identity P E B p hEB
    have hE2_le : ‖E‖ ^ 2 ≤ β_fl ^ 2 * (P.c ^ 2 * ‖B‖ ^ 2) := by
      have : ‖E‖ ^ 2 ≤ (β_fl * P.c * ‖B‖) ^ 2 :=
        sq_le_sq' (by linarith [norm_nonneg E, mul_nonneg (mul_nonneg hβ0 P.hc.le) (norm_nonneg B)]) hE
      linarith [show (β_fl * P.c * ‖B‖) ^ 2 = β_fl ^ 2 * (P.c ^ 2 * ‖B‖ ^ 2) by ring]
    -- Show (1 - β_fl^2) * ⟪E, β⟫^2 ≤ β_fl^2 * wEffSq
    have hkey : (1 - β_fl ^ 2) * (inner ℝ E (betaVec P p)) ^ 2 ≤ β_fl ^ 2 * wEffSq P E B p := by
      have h1 : (P.c ^ 2 * ‖B‖ ^ 2 - ‖E‖ ^ 2) * (inner ℝ E (betaVec P p)) ^ 2 ≤
          ‖E‖ ^ 2 * wEffSq P E B p := by linarith [sq_nonneg (inner ℝ E (lorentzField P E B p))]
      have h2 : (1 - β_fl ^ 2) * ‖E‖ ^ 2 ≤ β_fl ^ 2 * (P.c ^ 2 * ‖B‖ ^ 2 - ‖E‖ ^ 2) := by nlinarith
      have h3 : (1 - β_fl ^ 2) * ‖E‖ ^ 2 * (inner ℝ E (betaVec P p)) ^ 2 ≤
          β_fl ^ 2 * (‖E‖ ^ 2 * wEffSq P E B p) := by
        calc (1 - β_fl ^ 2) * ‖E‖ ^ 2 * (inner ℝ E (betaVec P p)) ^ 2
            ≤ β_fl ^ 2 * (P.c ^ 2 * ‖B‖ ^ 2 - ‖E‖ ^ 2) * (inner ℝ E (betaVec P p)) ^ 2 :=
              mul_le_mul_of_nonneg_right h2 (sq_nonneg _)
          _ = β_fl ^ 2 * ((P.c ^ 2 * ‖B‖ ^ 2 - ‖E‖ ^ 2) * (inner ℝ E (betaVec P p)) ^ 2) := by ring
          _ ≤ β_fl ^ 2 * (‖E‖ ^ 2 * wEffSq P E B p) :=
              mul_le_mul_of_nonneg_left h1 (sq_nonneg _)
      have hE2_pos : 0 < ‖E‖ ^ 2 := sq_pos_of_pos hEpos
      nlinarith
    have hsq : |inner ℝ E (betaVec P p)| ^ 2 ≤
        ((Real.sqrt (1 - β_fl ^ 2))⁻¹ * β_fl * wEff P E B p) ^ 2 := by
      rw [sq_abs, mul_pow, mul_pow, inv_pow, Real.sq_sqrt h1m.le, wEff_sq]
      rw [inv_mul_eq_div, div_mul_eq_mul_div, le_div_iff₀ h1m]
      linarith
    exact le_of_sq_le_sq hsq
      (mul_nonneg (mul_nonneg (inv_nonneg.mpr hsqrt_pos.le) hβ0) (wEff_nonneg P E B p))

/-- Ideal-MHD Lorentz-field inner-product bound: `|⟪E, F_L⟫| ≤ ‖E‖ * wEff P E B p`. -/
theorem ideal_mhd_E_dot_FL_le (P : PhysParams) (E B p : Vec3)
    (hEB : inner ℝ E B = 0) (hE : ‖E‖ ≤ P.c * ‖B‖) :
    |inner ℝ E (lorentzField P E B p)| ≤ ‖E‖ * wEff P E B p := by
  have hsos := ideal_mhd_sos_identity P E B p hEB
  have hdiff : 0 ≤ P.c ^ 2 * ‖B‖ ^ 2 - ‖E‖ ^ 2 := by
    have : ‖E‖ ^ 2 ≤ (P.c * ‖B‖) ^ 2 :=
      sq_le_sq' (by linarith [norm_nonneg E, mul_nonneg P.hc.le (norm_nonneg B)]) hE
    linarith [show (P.c * ‖B‖) ^ 2 = P.c ^ 2 * ‖B‖ ^ 2 by ring]
  have hsq : |inner ℝ E (lorentzField P E B p)| ^ 2 ≤ (‖E‖ * wEff P E B p) ^ 2 := by
    rw [sq_abs, mul_pow, wEff_sq]
    nlinarith [sq_nonneg (inner ℝ E (betaVec P p))]
  exact le_of_sq_le_sq hsq (mul_nonneg (norm_nonneg E) (wEff_nonneg P E B p))

/-- Algebraic identity relating `wEff * hbarOmegaC` and `P_rad` (used in Theorem 2 parts 1 and 3):
`wEff * hbarOmegaC = (9 / (4 α_q)) * (m c / |q|) * P_rad`. -/
theorem wEff_mul_hbarOmegaC_eq (P : PhysParams) (E B p : Vec3) :
    wEff P E B p * hbarOmegaC P E B p =
      (9 / (4 * P.α_q)) * (P.m * P.c / |P.q|) * P_rad P E B p := by
  unfold hbarOmegaC P_rad
  have hsq : wEff P E B p * wEff P E B p = wEffSq P E B p := by
    rw [← sq]; exact wEff_sq P E B p
  have hτ : P.τ₀ = (2 / 3 : ℝ) * (P.α_q * P.lambda_C / P.c) := by
    rw [P.τ₀_eq_two_thirds_r_q_div_c, P.r_q_eq_alpha_mul_lambda_C]
  rw [hτ]
  unfold PhysParams.lambda_C
  have hq2 : P.q ^ 2 = |P.q| ^ 2 := (sq_abs P.q).symm
  rw [hq2]
  have hα := P.α_q_pos.ne'; have hm := P.hm.ne'; have hc := P.hc.ne'
  have hq := P.q_abs_pos.ne'; have hℏ := P.hℏ.ne'
  calc wEff P E B p * ((3 / 2 : ℝ) * P.ℏ * (|P.q| / (P.m * P.c)) * (lorentzGamma P p) ^ 2 * wEff P E B p)
      = ((3 / 2 : ℝ) * P.ℏ * (|P.q| / (P.m * P.c)) * (lorentzGamma P p) ^ 2) * (wEff P E B p * wEff P E B p) := by ring
    _ = ((3 / 2 : ℝ) * P.ℏ * (|P.q| / (P.m * P.c)) * (lorentzGamma P p) ^ 2) * wEffSq P E B p := by rw [hsq]
    _ = (9 / (4 * P.α_q)) * (P.m * P.c / |P.q|) *
          ((2 / 3 : ℝ) * (P.α_q * (P.ℏ / (P.m * P.c)) / P.c) * (|P.q| ^ 2 / P.m) *
            (lorentzGamma P p) ^ 2 * wEffSq P E B p) := by
        field_simp; ring

/-- **Theorem 2(1) proof.** -/
theorem theorem_2_part1_gamma_cancellation_proof
    (P : PhysParams) {t₁ t₂ : ℝ} {E B : Vec3 → ℝ → Vec3} {x p : ℝ → Vec3}
    (hsol : IsModel1Solution P E B t₁ t₂ x p) :
    ∀ t ∈ Set.Icc t₁ t₂,
      ∃ γdot : ℝ,
        HasDerivWithinAt (fun s => lorentzGamma P (p s)) γdot (Set.Icc t₁ t₂) t ∧
        wEff P (E (x t) t) (B (x t) t) (p t) * (betaMag P (p t)) ^ 2 *
          hbarOmegaC P (E (x t) t) (B (x t) t) (p t) =
          (9 / (4 * P.α_q)) * (P.m * P.c / |P.q|) *
            ((betaMag P (p t)) ^ 2 * P_rad P (E (x t) t) (B (x t) t) (p t)) ∧
        (9 / (4 * P.α_q)) * (P.m * P.c / |P.q|) *
            ((betaMag P (p t)) ^ 2 * P_rad P (E (x t) t) (B (x t) t) (p t)) =
          P.E_burn * (P.sgn_q * inner ℝ (E (x t) t) (betaVec P (p t)) -
            (P.m * P.c / |P.q|) * γdot) := by
  intro t ht
  refine ⟨_, model1_gamma_deriv P hsol ht, ?_, ?_⟩
  · have h := wEff_mul_hbarOmegaC_eq P (E (x t) t) (B (x t) t) (p t)
    calc wEff P (E (x t) t) (B (x t) t) (p t) * (betaMag P (p t)) ^ 2 *
            hbarOmegaC P (E (x t) t) (B (x t) t) (p t)
        = (betaMag P (p t)) ^ 2 * (wEff P (E (x t) t) (B (x t) t) (p t) *
            hbarOmegaC P (E (x t) t) (B (x t) t) (p t)) := by ring
      _ = (betaMag P (p t)) ^ 2 * ((9 / (4 * P.α_q)) * (P.m * P.c / |P.q|) *
            P_rad P (E (x t) t) (B (x t) t) (p t)) := by rw [h]
      _ = _ := by ring
  · unfold PhysParams.E_burn PhysParams.sgn_q
    have hα := P.α_q_pos.ne'; have hm := P.hm.ne'; have hc := P.hc.ne'; have hq := P.q_abs_pos.ne'
    field_simp
    ring

/-- **Theorem 2(2) proof.** -/
theorem theorem_2_part2_ideal_mhd_proof
    (P : PhysParams) :
    (∀ {t₁ t₂ β_fl : ℝ} {E B : Vec3 → ℝ → Vec3} {x p : ℝ → Vec3},
      t₁ < t₂ → IsModel1Solution P E B t₁ t₂ x p →
      0 ≤ β_fl → β_fl < 1 →
      (∀ t ∈ Set.Icc t₁ t₂, inner ℝ (E (x t) t) (B (x t) t) = 0 ∧
        ‖E (x t) t‖ ≤ β_fl * P.c * ‖B (x t) t‖) →
      let Γ_fl := (Real.sqrt (1 - β_fl ^ 2))⁻¹
      (∀ t ∈ Set.Icc t₁ t₂, ∀ γdot : ℝ,
        HasDerivWithinAt (fun s => lorentzGamma P (p s)) γdot (Set.Icc t₁ t₂) t →
        0 ≤ γdot →
        wEff P (E (x t) t) (B (x t) t) (p t) * (betaMag P (p t)) ^ 2 *
          hbarOmegaC P (E (x t) t) (B (x t) t) (p t) ≤
          P.E_burn * Γ_fl * β_fl * wEff P (E (x t) t) (B (x t) t) (p t)) ∧
      (lorentzGamma P (p t₁) ≤ lorentzGamma P (p t₂) →
        (∫ t in t₁..t₂, wEff P (E (x t) t) (B (x t) t) (p t) * (betaMag P (p t)) ^ 2 *
          hbarOmegaC P (E (x t) t) (B (x t) t) (p t)) ≤
        P.E_burn * Γ_fl * β_fl * ∫ t in t₁..t₂, wEff P (E (x t) t) (B (x t) t) (p t))) ∧
    (∀ {β_fl B : ℝ}, 0 < β_fl → β_fl < 1 → 0 < B →
      let Γ_fl := (Real.sqrt (1 - β_fl ^ 2))⁻¹
      let E_c : Vec3 := (β_fl * P.c * B) • eY
      let B_c : Vec3 := B • eZ
      ∃ γ_eq : ℝ, Γ_fl < γ_eq ∧ ∀ γ : ℝ, γ_eq ≤ γ →
        ∃ p : Vec3, lorentzGamma P p = γ ∧
          0 < wEff P E_c B_c p ∧ 0 < betaMag P p ∧
          (P.q / (P.m * P.c)) * inner ℝ E_c (betaVec P p) -
            (betaMag P p) ^ 2 * P_rad P E_c B_c p / (P.m * P.c ^ 2) = 0 ∧
          (betaMag P p) ^ 2 * hbarOmegaC P E_c B_c p = P.E_burn * Γ_fl * β_fl) ∧
    (∀ (B : Vec3) (p : Vec3), 0 < wEff P 0 B p → 0 < betaMag P p →
      (P.q / (P.m * P.c)) * inner ℝ (0 : Vec3) (betaVec P p) -
        (betaMag P p) ^ 2 * P_rad P 0 B p / (P.m * P.c ^ 2) < 0) := by
  refine ⟨?_, ?_, ?_⟩
  · -- Parts (a) and (b)
    intro t₁ t₂ β_fl E B x p hlt hsol hβ0 hβ1 hmhd Γ_fl
    -- Pointwise identity with model1_gamma_deriv
    have hpt : ∀ t ∈ Set.Icc t₁ t₂,
        let γdot := (P.q / (P.m * P.c)) * inner ℝ (E (x t) t) (betaVec P (p t)) -
          (betaMag P (p t)) ^ 2 * P_rad P (E (x t) t) (B (x t) t) (p t) / (P.m * P.c ^ 2)
        wEff P (E (x t) t) (B (x t) t) (p t) * (betaMag P (p t)) ^ 2 *
          hbarOmegaC P (E (x t) t) (B (x t) t) (p t) ≤
          P.E_burn * Γ_fl * β_fl * wEff P (E (x t) t) (B (x t) t) (p t) -
            P.E_burn * (P.m * P.c / |P.q|) * γdot := by
      intro t ht γdot
      obtain ⟨γd, hderiv, heq1, heq2⟩ := theorem_2_part1_gamma_cancellation_proof P hsol t ht
      have hsame : γd = γdot :=
        (uniqueDiffOn_Icc hlt t ht).eq_deriv _ hderiv (model1_gamma_deriv P hsol ht)
      rw [heq1, heq2, hsame]
      have hinner := ideal_mhd_inner_le P hβ0 hβ1 (E (x t) t) (B (x t) t) (p t)
        (hmhd t ht).1 (hmhd t ht).2
      have hsgn : P.sgn_q * inner ℝ (E (x t) t) (betaVec P (p t)) ≤
          |inner ℝ (E (x t) t) (betaVec P (p t))| := by
        calc P.sgn_q * inner ℝ (E (x t) t) (betaVec P (p t))
            ≤ |P.sgn_q * inner ℝ (E (x t) t) (betaVec P (p t))| := le_abs_self _
          _ = |P.sgn_q| * |inner ℝ (E (x t) t) (betaVec P (p t))| := abs_mul _ _
          _ = |inner ℝ (E (x t) t) (betaVec P (p t))| := by rw [P.abs_sgn_q, one_mul]
      have hEb := P.E_burn_pos
      have hle : P.sgn_q * inner ℝ (E (x t) t) (betaVec P (p t)) ≤
          Γ_fl * β_fl * wEff P (E (x t) t) (B (x t) t) (p t) := hsgn.trans hinner
      nlinarith
    constructor
    · -- Part (a)
      intro t ht γdot hderiv hγnn
      have huniq := (uniqueDiffOn_Icc hlt t ht).eq_deriv _ hderiv (model1_gamma_deriv P hsol ht)
      have h := hpt t ht
      rw [← huniq] at h
      have hcoeff : 0 ≤ P.E_burn * (P.m * P.c / |P.q|) := by
        have := P.E_burn_pos; have := P.hm; have := P.hc; have := P.q_abs_pos; positivity
      nlinarith
    · -- Part (b)
      intro hgain
      · have hp_cont : ContinuousOn p (Set.Icc t₁ t₂) := hsol.hp_c1.continuousOn
        have hγ_cont : ContinuousOn (fun t => lorentzGamma P (p t)) (Set.Icc t₁ t₂) := by
          have h1 : ContinuousOn (fun t => ‖uVec P (p t)‖) (Set.Icc t₁ t₂) :=
            continuous_norm.comp_continuousOn (hp_cont.const_smul (1 / (P.m * P.c)))
          exact Continuous.comp_continuousOn Real.continuous_sqrt (continuousOn_const.add (h1.pow 2))
        have hβvec_cont : ContinuousOn (fun t => betaVec P (p t)) (Set.Icc t₁ t₂) := by
          have hcoeff : ContinuousOn (fun t => (1 : ℝ) / (lorentzGamma P (p t) * P.m)) (Set.Icc t₁ t₂) :=
            continuousOn_const.div (hγ_cont.mul continuousOn_const) fun t _ =>
              mul_ne_zero (lorentzGamma_pos P (p t)).ne' P.hm.ne'
          exact (hcoeff.smul hp_cont).const_smul (1 / P.c)
        have hβ_cont : ContinuousOn (fun t => betaMag P (p t)) (Set.Icc t₁ t₂) :=
          continuous_norm.comp_continuousOn hβvec_cont
        have hcross_cont : ContinuousOn (fun t => cross3 (betaVec P (p t)) (P.c • B (x t) t)) (Set.Icc t₁ t₂) := by
          have hc0 : ContinuousOn (fun t => (betaVec P (p t)) 0) (Set.Icc t₁ t₂) :=
            (EuclideanSpace.proj (0 : Fin 3)).continuous.comp_continuousOn hβvec_cont
          have hc1 : ContinuousOn (fun t => (betaVec P (p t)) 1) (Set.Icc t₁ t₂) :=
            (EuclideanSpace.proj (1 : Fin 3)).continuous.comp_continuousOn hβvec_cont
          have hc2 : ContinuousOn (fun t => (betaVec P (p t)) 2) (Set.Icc t₁ t₂) :=
            (EuclideanSpace.proj (2 : Fin 3)).continuous.comp_continuousOn hβvec_cont
          have hB_c : ContinuousOn (fun t => P.c • B (x t) t) (Set.Icc t₁ t₂) := hsol.hB_cont.const_smul P.c
          have hb0 : ContinuousOn (fun t => (P.c • B (x t) t) 0) (Set.Icc t₁ t₂) :=
            (EuclideanSpace.proj (0 : Fin 3)).continuous.comp_continuousOn hB_c
          have hb1 : ContinuousOn (fun t => (P.c • B (x t) t) 1) (Set.Icc t₁ t₂) :=
            (EuclideanSpace.proj (1 : Fin 3)).continuous.comp_continuousOn hB_c
          have hb2 : ContinuousOn (fun t => (P.c • B (x t) t) 2) (Set.Icc t₁ t₂) :=
            (EuclideanSpace.proj (2 : Fin 3)).continuous.comp_continuousOn hB_c
          have heq : (fun t => cross3 (betaVec P (p t)) (P.c • B (x t) t)) =
              fun t => ((betaVec P (p t)) 1 * (P.c • B (x t) t) 2 - (betaVec P (p t)) 2 * (P.c • B (x t) t) 1) • eX +
                       ((betaVec P (p t)) 2 * (P.c • B (x t) t) 0 - (betaVec P (p t)) 0 * (P.c • B (x t) t) 2) • eY +
                       ((betaVec P (p t)) 0 * (P.c • B (x t) t) 1 - (betaVec P (p t)) 1 * (P.c • B (x t) t) 0) • eZ := by
            ext t i; fin_cases i <;> simp [cross3, eX, eY, eZ, PiLp.toLp_apply]
          rw [heq]
          exact ((((hc1.mul hb2).sub (hc2.mul hb1)).smul continuousOn_const).add
            (((hc2.mul hb0).sub (hc0.mul hb2)).smul continuousOn_const)).add
            (((hc0.mul hb1).sub (hc1.mul hb0)).smul continuousOn_const)
        have hFL_cont : ContinuousOn (fun t => lorentzField P (E (x t) t) (B (x t) t) (p t)) (Set.Icc t₁ t₂) :=
          hsol.hE_cont.add hcross_cont
        have hwSq_cont : ContinuousOn (fun t => wEffSq P (E (x t) t) (B (x t) t) (p t)) (Set.Icc t₁ t₂) :=
          ((continuous_norm.comp_continuousOn hFL_cont).pow 2).sub ((hsol.hE_cont.inner hβvec_cont).pow 2)
        have hw_cont : ContinuousOn (fun t => wEff P (E (x t) t) (B (x t) t) (p t)) (Set.Icc t₁ t₂) :=
          Continuous.comp_continuousOn Real.continuous_sqrt hwSq_cont
        have hPrad_cont : ContinuousOn (fun t => P_rad P (E (x t) t) (B (x t) t) (p t)) (Set.Icc t₁ t₂) :=
          ((continuousOn_const.mul (hγ_cont.pow 2)).mul hwSq_cont)
        have hω_cont : ContinuousOn (fun t => hbarOmegaC P (E (x t) t) (B (x t) t) (p t)) (Set.Icc t₁ t₂) :=
          ((continuousOn_const.mul (hγ_cont.pow 2)).mul hw_cont)
        let γdot : ℝ → ℝ := fun t =>
          (P.q / (P.m * P.c)) * inner ℝ (E (x t) t) (betaVec P (p t)) -
            (betaMag P (p t)) ^ 2 * P_rad P (E (x t) t) (B (x t) t) (p t) / (P.m * P.c ^ 2)
        have hγdot_cont : ContinuousOn γdot (Set.Icc t₁ t₂) :=
          (continuousOn_const.mul (hsol.hE_cont.inner hβvec_cont)).sub
            (((hβ_cont.pow 2).mul hPrad_cont).div_const _)
        have hftc : (∫ t in t₁..t₂, γdot t) = lorentzGamma P (p t₂) - lorentzGamma P (p t₁) := by
          refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hlt.le hγ_cont ?_
            (hγdot_cont.intervalIntegrable_of_Icc hlt.le)
          intro t ht'
          exact (model1_gamma_deriv P hsol (Set.Ioo_subset_Icc_self ht')).hasDerivAt
            (Icc_mem_nhds ht'.1 ht'.2)
        have hlhs_int : IntervalIntegrable
            (fun t => wEff P (E (x t) t) (B (x t) t) (p t) * (betaMag P (p t)) ^ 2 *
              hbarOmegaC P (E (x t) t) (B (x t) t) (p t)) MeasureTheory.volume t₁ t₂ :=
          ((hw_cont.mul (hβ_cont.pow 2)).mul hω_cont).intervalIntegrable_of_Icc hlt.le
        have hw_int : IntervalIntegrable (fun t => wEff P (E (x t) t) (B (x t) t) (p t))
            MeasureTheory.volume t₁ t₂ := hw_cont.intervalIntegrable_of_Icc hlt.le
        have hγdot_int : IntervalIntegrable γdot MeasureTheory.volume t₁ t₂ :=
          hγdot_cont.intervalIntegrable_of_Icc hlt.le
        have hmono := intervalIntegral.integral_mono_on hlt.le hlhs_int
          ((hw_int.const_mul (P.E_burn * Γ_fl * β_fl)).sub
            (hγdot_int.const_mul (P.E_burn * (P.m * P.c / |P.q|)))) hpt
        rw [intervalIntegral.integral_sub (hw_int.const_mul _) (hγdot_int.const_mul _),
            intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, hftc] at hmono
        have hcoeff : 0 ≤ P.E_burn * (P.m * P.c / |P.q|) := by
          have := P.E_burn_pos; have := P.hm; have := P.hc; have := P.q_abs_pos; positivity
        nlinarith
  · -- Part (c): exact subluminal attainment
    intro β_fl B hβ0 hβ1 hB Γ_fl E_c B_c
    have h1m : 0 < 1 - β_fl ^ 2 := by nlinarith
    have hsqrt_pos : 0 < Real.sqrt (1 - β_fl ^ 2) := Real.sqrt_pos.mpr h1m
    have hΓ_pos : 0 < Γ_fl := inv_pos.mpr hsqrt_pos
    have hΓ_sq : Γ_fl ^ 2 = (1 - β_fl ^ 2)⁻¹ := by
      dsimp only [Γ_fl]; rw [inv_pow, Real.sq_sqrt h1m.le]
    have hΓ_gt1 : 1 < Γ_fl := by
      dsimp only [Γ_fl]
      rw [one_lt_inv₀ hsqrt_pos, Real.sqrt_lt' one_pos]
      nlinarith
    have hεB_pos : 0 < eps_B P B := by
      unfold eps_B; have := P.τ₀_pos; have := P.q_abs_pos; have := P.hm; positivity
    -- Choose γ_eq = max (2 * Γ_fl) (1 + √(2 * β_fl * Γ_fl^3 / eps_B P B))
    let γ_eq : ℝ := max (2 * Γ_fl) (1 + Real.sqrt (2 * β_fl * Γ_fl ^ 3 / eps_B P B))
    refine ⟨γ_eq, lt_of_lt_of_le (by linarith) (le_max_left _ _), ?_⟩
    intro γ hγ
    have hγ_ge2Γ : 2 * Γ_fl ≤ γ := le_trans (le_max_left _ _) hγ
    have hγ_gt1 : 1 < γ := by linarith
    have hγ_pos : 0 < γ := by linarith
    have hγ2m1 : 0 < γ ^ 2 - 1 := by nlinarith
    -- Define β_x = β_fl, β_y = sgn(q) * β_fl * Γ_fl^2 / (ε_B * (γ^2 - 1)), β_z = √(Γ_fl^{-2} - γ^{-2} - β_y^2)
    let βy : ℝ := P.sgn_q * (β_fl * Γ_fl ^ 2 / (eps_B P B * (γ ^ 2 - 1)))
    have hβy_abs : |βy| = β_fl * Γ_fl ^ 2 / (eps_B P B * (γ ^ 2 - 1)) := by
      dsimp only [βy]
      rw [abs_mul, P.abs_sgn_q, one_mul, abs_of_pos (by positivity)]
    have hβy_sq : βy ^ 2 ≤ (2 * Γ_fl ^ 2)⁻¹ := by
      rw [← sq_abs, hβy_abs]
      have hge_rt : Real.sqrt (2 * β_fl * Γ_fl ^ 3 / eps_B P B) ≤ γ - 1 := by
        linarith [le_trans (le_max_right _ _) hγ]
      have hsq_rt : 2 * β_fl * Γ_fl ^ 3 / eps_B P B ≤ (γ - 1) ^ 2 := by
        calc 2 * β_fl * Γ_fl ^ 3 / eps_B P B
            = (Real.sqrt (2 * β_fl * Γ_fl ^ 3 / eps_B P B)) ^ 2 := (Real.sq_sqrt (by positivity)).symm
          _ ≤ (γ - 1) ^ 2 := sq_le_sq' (by linarith [Real.sqrt_nonneg (2 * β_fl * Γ_fl ^ 3 / eps_B P B)]) hge_rt
      have hγm1_le : (γ - 1) ^ 2 ≤ γ ^ 2 - 1 := by nlinarith
      -- So β_fl * Γ_fl^3 / (eps_B * (γ^2 - 1)) ≤ 1/2, hence |βy| ≤ 1/(2 Γ_fl), so βy^2 ≤ 1/(4 Γ_fl^2) ≤ 1/(2 Γ_fl^2)!
      have hle_half : β_fl * Γ_fl ^ 2 / (eps_B P B * (γ ^ 2 - 1)) ≤ (2 * Γ_fl)⁻¹ := by
        have h1 : 2 * β_fl * Γ_fl ^ 3 / eps_B P B ≤ γ ^ 2 - 1 := hsq_rt.trans hγm1_le
        rw [div_le_iff₀ hεB_pos] at h1
        rw [div_le_iff₀ (by positivity), inv_mul_eq_div, le_div_iff₀ (by positivity : (0 : ℝ) < 2 * Γ_fl)]
        nlinarith
      have hsq2 : (β_fl * Γ_fl ^ 2 / (eps_B P B * (γ ^ 2 - 1))) ^ 2 ≤ (2 * Γ_fl)⁻¹ ^ 2 :=
        sq_le_sq' (by linarith [show 0 ≤ β_fl * Γ_fl ^ 2 / (eps_B P B * (γ ^ 2 - 1)) by positivity]) hle_half
      have hle_2 : (2 * Γ_fl)⁻¹ ^ 2 ≤ (2 * Γ_fl ^ 2)⁻¹ := by
        rw [inv_pow, mul_pow]
        have : (2 * Γ_fl ^ 2) ≤ (2 ^ 2 * Γ_fl ^ 2) := by nlinarith [sq_nonneg Γ_fl]
        exact inv_anti₀ (by positivity) this
      exact hsq2.trans hle_2
    have hrem_nonneg : 0 ≤ Γ_fl⁻¹ ^ 2 - γ⁻¹ ^ 2 - βy ^ 2 := by
      have hγ_inv : γ⁻¹ ^ 2 ≤ (2 * Γ_fl)⁻¹ ^ 2 := by
        have hle : γ⁻¹ ≤ (2 * Γ_fl)⁻¹ := inv_anti₀ (by positivity) hγ_ge2Γ
        exact sq_le_sq' (by linarith [inv_nonneg.mpr hγ_pos.le, inv_nonneg.mpr (by positivity : (0 : ℝ) ≤ 2 * Γ_fl)]) hle
      have h1 : (2 * Γ_fl)⁻¹ ^ 2 = (4 * Γ_fl ^ 2)⁻¹ := by rw [inv_pow, mul_pow]; ring
      have h2 : Γ_fl⁻¹ ^ 2 - (4 * Γ_fl ^ 2)⁻¹ - (2 * Γ_fl ^ 2)⁻¹ = (4 * Γ_fl ^ 2)⁻¹ := by
        rw [inv_pow]; field_simp [hΓ_pos.ne']; ring
      have h3 : (0 : ℝ) ≤ (4 * Γ_fl ^ 2)⁻¹ := by positivity
      linarith
    let βz : ℝ := Real.sqrt (Γ_fl⁻¹ ^ 2 - γ⁻¹ ^ 2 - βy ^ 2)
    let βv : Vec3 := WithLp.toLp 2 ![β_fl, βy, βz]
    let p : Vec3 := (γ * P.m * P.c) • βv
    have hβv_sq : ‖βv‖ ^ 2 = 1 - γ⁻¹ ^ 2 := by
      rw [norm_sq_vec3]
      simp only [βv, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      have hβz_sq : βz ^ 2 = Γ_fl⁻¹ ^ 2 - γ⁻¹ ^ 2 - βy ^ 2 := Real.sq_sqrt hrem_nonneg
      have hΓinv_sq : Γ_fl⁻¹ ^ 2 = 1 - β_fl ^ 2 := by
        rw [inv_pow, hΓ_sq, inv_inv]
      linarith
    have hu_sq : ‖uVec P p‖ ^ 2 = γ ^ 2 - 1 := by
      have hu : uVec P p = γ • βv := by
        unfold uVec; dsimp only [p]; rw [smul_smul]; congr 1
        field_simp [P.hm.ne', P.hc.ne']
      rw [hu, norm_smul, Real.norm_eq_abs, abs_of_pos hγ_pos, mul_pow, hβv_sq]
      field_simp [hγ_pos.ne']
    have hγ_eq_p : lorentzGamma P p = γ := by
      unfold lorentzGamma; rw [hu_sq, show 1 + (γ ^ 2 - 1) = γ ^ 2 by ring, Real.sqrt_sq hγ_pos.le]
    have hβvec_p : betaVec P p = βv := by
      rw [betaVec_eq_uVec_div_gamma, hγ_eq_p]
      have hu : uVec P p = γ • βv := by
        unfold uVec; dsimp only [p]; rw [smul_smul]; congr 1
        field_simp [P.hm.ne', P.hc.ne']
      rw [hu, smul_smul, one_div_mul_cancel hγ_pos.ne', one_smul]
    have hβmag_pos : 0 < betaMag P p := (betaMag_pos_iff P p).mpr (by rw [hγ_eq_p]; exact hγ_gt1)
    have hβmag_sq : (betaMag P p) ^ 2 = 1 - γ⁻¹ ^ 2 := by rw [betaMag_sq, hγ_eq_p]
    -- Compute wEffSq P E_c B_c p = (c B |βy| / Γ_fl)^2
    have hwSq_eq : wEffSq P E_c B_c p = (P.c * B * |βy| / Γ_fl) ^ 2 := by
      unfold wEffSq lorentzField
      rw [hβvec_p, norm_sq_vec3, inner_vec3]
      simp only [E_c, B_c, βv, eY, eZ, cross3, PiLp.add_apply, PiLp.smul_apply,
        smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      rw [div_pow, mul_pow, mul_pow, sq_abs, hΓ_sq, div_inv_eq_mul]
      ring
    have hw_eq : wEff P E_c B_c p = P.c * B * |βy| / Γ_fl := by
      unfold wEff
      have hnn : 0 ≤ P.c * B * |βy| / Γ_fl := by
        have := P.hc; positivity
      rw [hwSq_eq, Real.sqrt_sq hnn]
    have hβy_abs_pos : 0 < |βy| := by rw [hβy_abs]; positivity
    have hw_pos : 0 < wEff P E_c B_c p := by rw [hw_eq]; have := P.hc; positivity
    have hEβ : inner ℝ E_c (betaVec P p) = β_fl * P.c * B * βy := by
      rw [hβvec_p, inner_vec3]
      simp [E_c, βv, eY]
    refine ⟨p, hγ_eq_p, hw_pos, hβmag_pos, ?_, ?_⟩
    · -- Balance: (q/(mc)) ⟪E_c, β⟫ - β^2 P_rad / (mc^2) = 0
      unfold P_rad
      rw [hEβ, hβmag_sq, hγ_eq_p, hwSq_eq]
      dsimp only [βy]
      rw [hβy_abs]
      unfold eps_B PhysParams.sgn_q
      have hq2 : P.q ^ 2 = |P.q| ^ 2 := (sq_abs P.q).symm
      rw [hq2]
      have hτ := P.τ₀_pos.ne'; have hm := P.hm.ne'; have hc := P.hc.ne'; have hq := P.q_abs_pos.ne'
      have hBne := hB.ne'; have hγne := hγ_pos.ne'; have hγ2ne := hγ2m1.ne'; have hΓne := hΓ_pos.ne'
      have hbal : P.q / (P.m * P.c) * (β_fl * P.c * B * (P.q / |P.q| * (β_fl * Γ_fl ^ 2 / (P.τ₀ * |P.q| * B / P.m * (γ ^ 2 - 1))))) =
          (1 - γ⁻¹ ^ 2) * (P.τ₀ * (|P.q| ^ 2 / P.m) * γ ^ 2 * (P.c * B * (β_fl * Γ_fl ^ 2 / (P.τ₀ * |P.q| * B / P.m * (γ ^ 2 - 1))) / Γ_fl) ^ 2) / (P.m * P.c ^ 2) := by
        field_simp
        rw [show P.q ^ 2 = |P.q| ^ 2 from (sq_abs P.q).symm]
      linarith
    · -- Attainment: β^2 hbarOmegaC = E_burn * Γ_fl * β_fl
      unfold hbarOmegaC PhysParams.E_burn
      rw [hβmag_sq, hγ_eq_p, hw_eq, hβy_abs]
      unfold eps_B
      have hτ : P.τ₀ = (2 / 3 : ℝ) * (P.α_q * P.lambda_C / P.c) := by
        rw [P.τ₀_eq_two_thirds_r_q_div_c, P.r_q_eq_alpha_mul_lambda_C]
      rw [hτ]
      unfold PhysParams.lambda_C
      have hα := P.α_q_pos.ne'; have hm := P.hm.ne'; have hc := P.hc.ne'; have hq := P.q_abs_pos.ne'
      have hℏ := P.hℏ.ne'; have hBne := hB.ne'; have hγne := hγ_pos.ne'; have hγ2ne := hγ2m1.ne'
      have hΓne := hΓ_pos.ne'
      field_simp
      ring
  · -- Endpoint β_fl = 0
    intro B p hw hβ
    rw [inner_zero_left, mul_zero, zero_sub, neg_lt_zero]
    unfold P_rad
    have hτ := P.τ₀_pos; have hq2 : 0 < P.q ^ 2 := sq_pos_of_ne_zero P.hq
    have hm := P.hm; have hc := P.hc; have hγ := lorentzGamma_pos P p
    have hwSq : 0 < wEffSq P 0 B p := by rw [← wEff_sq]; exact sq_pos_of_pos hw
    positivity

/-- Exact Model 2 energy balance when `dE/dt = 0` at a point:
`dγ/dt = (q/(mc)) ⟪E, β⟫ + τ₀ (q/(mc))² (⟪E, F_L⟫ - γ² wEffSq)`. -/
theorem model2_gamma_deriv_of_dE_zero (P : PhysParams) {Ω : Set Vec3} {E B : Vec3 → ℝ → Vec3}
    {t₁ t₂ : ℝ} {x p : ℝ → Vec3} (hsol : IsModel2Solution P Ω E B t₁ t₂ x p)
    {t : ℝ} (ht : t ∈ Set.Icc t₁ t₂) (hdE : totalDerivField E (x t) (vVec P (p t)) t = 0) :
    HasDerivWithinAt (fun τ => lorentzGamma P (p τ))
      ((P.q / (P.m * P.c)) * inner ℝ (E (x t) t) (betaVec P (p t)) +
        P.τ₀ * (P.q / (P.m * P.c)) ^ 2 *
          (inner ℝ (E (x t) t) (lorentzField P (E (x t) t) (B (x t) t) (p t)) -
            (lorentzGamma P (p t)) ^ 2 * wEffSq P (E (x t) t) (B (x t) t) (p t)))
      (Set.Icc t₁ t₂) t := by
  have h := hasDerivWithinAt_lorentzGamma P (hsol.hp_deriv t ht)
  refine h.congr_deriv ?_
  set Ev := E (x t) t
  set Bv := B (x t) t
  set β := betaVec P (p t)
  set γ := lorentzGamma P (p t)
  change inner ℝ β (P.q • lorentzField P Ev Bv (p t) +
      F_LL_deriv P E B (x t) (p t) t + F_LL_quad P Ev Bv (p t)) / (P.m * P.c) = _
  have h1 : inner ℝ β (lorentzField P Ev Bv (p t)) = inner ℝ Ev β := by
    unfold lorentzField
    rw [inner_add_right, inner_cross3_self_left, add_zero, real_inner_comm]
  have h2 : inner ℝ β (F_LL_deriv P E B (x t) (p t) t) = 0 := by
    unfold F_LL_deriv
    rw [hdE, zero_add, real_inner_smul_right, inner_cross3_self_left, mul_zero]
  have h3 : inner ℝ β (F_LL_quad P Ev Bv (p t)) =
      P.τ₀ * (P.q ^ 2 / (P.m * P.c)) *
        (inner ℝ Ev (lorentzField P Ev Bv (p t)) - γ ^ 2 * wEffSq P Ev Bv (p t)) := by
    unfold F_LL_quad
    rw [real_inner_smul_right, inner_sub_right, inner_add_right, real_inner_smul_right,
        real_inner_smul_right, real_inner_self_eq_norm_sq, real_inner_comm β Ev]
    -- Show ⟪β, F_L × cB⟫ = ⟪E, F_L⟫ - ‖E‖² - ... Wait:
    -- ⟪β, F_L × cB⟫ = ⟪F_L, cB × β⟫ = -⟪F_L, β × cB⟫ = -⟪F_L, F_L - E⟫ = ⟪E, F_L⟫ - ‖F_L‖²!
    have hcyc : inner ℝ β (cross3 (lorentzField P Ev Bv (p t)) (P.c • Bv)) =
        inner ℝ Ev (lorentzField P Ev Bv (p t)) - ‖lorentzField P Ev Bv (p t)‖ ^ 2 := by
      rw [inner_cross3_cycle, cross3_anticomm (P.c • Bv) β, inner_neg_right]
      have hcb : cross3 β (P.c • Bv) = lorentzField P Ev Bv (p t) - Ev := by
        unfold lorentzField; abel
      rw [hcb, inner_sub_right, real_inner_self_eq_norm_sq, real_inner_comm (lorentzField P Ev Bv (p t)) Ev]
      ring
    rw [hcyc, real_inner_comm Ev β]
    have hβ2 : ‖β‖ ^ 2 = 1 - γ⁻¹ ^ 2 := betaMag_sq P (p t)
    have hγne : γ ≠ 0 := (lorentzGamma_pos P (p t)).ne'
    have hγinv : γ ^ 2 * γ⁻¹ ^ 2 = 1 := by field_simp [hγne]
    unfold wEffSq
    rw [hβ2]
    dsimp only [β, γ]
    have hγinv' : lorentzGamma P (p t) ^ 2 * (lorentzGamma P (p t))⁻¹ ^ 2 = 1 := hγinv
    linear_combination
      (P.τ₀ * (P.q ^ 2 / (P.m * P.c)) * (‖lorentzField P Ev Bv (p t)‖ ^ 2 - (inner ℝ Ev (betaVec P (p t))) ^ 2)) * hγinv'
  rw [inner_add_right, inner_add_right, real_inner_smul_right, h1, h2, add_zero, h3]
  have hm := P.hm.ne'; have hc := P.hc.ne'
  field_simp

/-- Exact static uniform Model 2 Schott-renormalized energy identity (Eq. (10)/(schott_exact)):
`d(schottGamma)/dt = a h - τ₀ a² (1 - τ₀ a h) γ² W - τ₀² a³ (h (‖E‖² - ‖b‖²) + ⟪E, b⟫ ⟪β, b⟫)`. -/
theorem model2_schottGamma_deriv (P : PhysParams) {Ω : Set Vec3} {E_c B_c : Vec3}
    {t₁ t₂ : ℝ} {x p : ℝ → Vec3}
    (hsol : IsModel2Solution P Ω (fun _ _ => E_c) (fun _ _ => B_c) t₁ t₂ x p)
    {t : ℝ} (ht : t ∈ Set.Icc t₁ t₂) :
    let a := P.q / (P.m * P.c)
    let b := P.c • B_c
    let h := inner ℝ E_c (betaVec P (p t))
    let W := wEffSq P E_c B_c (p t)
    HasDerivWithinAt (fun τ => schottGamma P E_c (p τ))
      (a * h - P.τ₀ * a ^ 2 * (1 - P.τ₀ * a * h) * (lorentzGamma P (p t)) ^ 2 * W -
        P.τ₀ ^ 2 * a ^ 3 * (h * (‖E_c‖ ^ 2 - ‖b‖ ^ 2) + inner ℝ E_c b * inner ℝ (betaVec P (p t)) b))
      (Set.Icc t₁ t₂) t := by
  intro a b h W
  have hdE0 : totalDerivField (fun _ _ => E_c) (x t) (vVec P (p t)) t = 0 := by
    unfold totalDerivField; simp
  have hdB0 : totalDerivField (fun _ _ => B_c) (x t) (vVec P (p t)) t = 0 := by
    unfold totalDerivField; simp
  have hγd := model2_gamma_deriv_of_dE_zero P hsol ht hdE0
  have hud : HasDerivWithinAt (fun τ => inner ℝ E_c (uVec P (p τ)))
      (inner ℝ E_c ((1 / (P.m * P.c)) • (V_LL P (fun _ _ => E_c) (fun _ _ => B_c) (x t, p t) t).2))
      (Set.Icc t₁ t₂) t := by
    have hu : HasDerivWithinAt (fun τ => uVec P (p τ))
        ((1 / (P.m * P.c)) • (V_LL P (fun _ _ => E_c) (fun _ _ => B_c) (x t, p t) t).2)
        (Set.Icc t₁ t₂) t := (hsol.hp_deriv t ht).const_smul (1 / (P.m * P.c))
    have hinner := (hasDerivWithinAt_const t (Set.Icc t₁ t₂) E_c).inner ℝ hu
    simpa [inner_zero_left] using hinner
  have hsub := hγd.sub (hud.const_mul (P.τ₀ * a))
  refine hsub.congr_deriv ?_
  have hFd0 : F_LL_deriv P (fun _ _ => E_c) (fun _ _ => B_c) (x t) (p t) t = 0 := by
    unfold F_LL_deriv; rw [hdE0, hdB0, smul_zero, cross3_zero_right, add_zero, smul_zero]
  change (a * h + P.τ₀ * a ^ 2 * (inner ℝ E_c (lorentzField P E_c B_c (p t)) -
      (lorentzGamma P (p t)) ^ 2 * W)) -
    P.τ₀ * a * inner ℝ E_c ((1 / (P.m * P.c)) • (P.q • lorentzField P E_c B_c (p t) +
      F_LL_deriv P (fun _ _ => E_c) (fun _ _ => B_c) (x t) (p t) t +
      F_LL_quad P E_c B_c (p t))) = _
  rw [hFd0, add_zero, real_inner_smul_right, inner_add_right, real_inner_smul_right]
  unfold F_LL_quad
  rw [real_inner_smul_right, inner_sub_right, inner_add_right, real_inner_smul_right,
      real_inner_smul_right, real_inner_self_eq_norm_sq]
  -- Compute ⟪E_c, F_L × b⟫ = ⟪E_c, (E_c + β × b) × b⟫ = ⟪E_c, (β × b) × b⟫ = ⟪E_c, ⟪β, b⟫ • b - ‖b‖² • β⟫
  have hE_FL_b : inner ℝ E_c (cross3 (lorentzField P E_c B_c (p t)) b) =
      inner ℝ (betaVec P (p t)) b * inner ℝ E_c b - ‖b‖ ^ 2 * h := by
    unfold lorentzField
    change inner ℝ E_c (cross3 (E_c + cross3 (betaVec P (p t)) b) b) = _
    rw [cross3_add_left, inner_add_right, inner_cross3_self_left, zero_add,
        cross3_cross3_left, inner_sub_right, real_inner_smul_right, real_inner_smul_right,
        real_inner_self_eq_norm_sq, real_inner_smul_right, real_inner_smul_right]
  rw [hE_FL_b]
  dsimp only [a, h, W]
  have hm := P.hm.ne'; have hc := P.hc.ne'
  field_simp
  ring

/-- **Theorem 2(3) proof.** -/
theorem theorem_2_part3_full_ll_proof
    (P : PhysParams) :
    (∀ {t₁ t₂ β_fl : ℝ} {Ω : Set Vec3} {E B : Vec3 → ℝ → Vec3} {x p : ℝ → Vec3},
      t₁ < t₂ → IsModel2Solution P Ω E B t₁ t₂ x p →
      0 ≤ β_fl → β_fl < 1 →
      (∀ t ∈ Set.Icc t₁ t₂, totalDerivField E (x t) (vVec P (p t)) t = 0) →
      (∀ t ∈ Set.Icc t₁ t₂, inner ℝ (E (x t) t) (B (x t) t) = 0 ∧
        ‖E (x t) t‖ ≤ β_fl * P.c * ‖B (x t) t‖) →
      let Γ_fl := (Real.sqrt (1 - β_fl ^ 2))⁻¹
      (∀ t ∈ Set.Icc t₁ t₂, ∀ γdot : ℝ,
        HasDerivWithinAt (fun s => lorentzGamma P (p s)) γdot (Set.Icc t₁ t₂) t →
        0 ≤ γdot →
        wEff P (E (x t) t) (B (x t) t) (p t) * hbarOmegaC P (E (x t) t) (B (x t) t) (p t) ≤
          (P.E_burn * Γ_fl * β_fl + (3 / 2 : ℝ) * P.m * P.c ^ 2 * ‖E (x t) t‖ / P.E_S) *
            wEff P (E (x t) t) (B (x t) t) (p t)) ∧
      (lorentzGamma P (p t₁) ≤ lorentzGamma P (p t₂) →
        (∫ t in t₁..t₂, wEff P (E (x t) t) (B (x t) t) (p t) *
          hbarOmegaC P (E (x t) t) (B (x t) t) (p t)) ≤
        ∫ t in t₁..t₂,
          (P.E_burn * Γ_fl * β_fl + (3 / 2 : ℝ) * P.m * P.c ^ 2 * ‖E (x t) t‖ / P.E_S) *
            wEff P (E (x t) t) (B (x t) t) (p t))) ∧
    (∀ {t₁ t₂ β_fl E₀ B₀ : ℝ} {Ω : Set Vec3} {E_c B_c : Vec3} {x p : ℝ → Vec3},
      t₁ < t₂ → IsModel2Solution P Ω (fun _ _ => E_c) (fun _ _ => B_c) t₁ t₂ x p →
      0 ≤ β_fl → β_fl < 1 → 0 ≤ E₀ → 0 ≤ B₀ → eps_E P E₀ < 1 →
      ‖E_c‖ ≤ E₀ → ‖B_c‖ ≤ B₀ →
      inner ℝ E_c B_c = 0 → ‖E_c‖ ≤ β_fl * P.c * ‖B_c‖ →
      let Γ_fl := (Real.sqrt (1 - β_fl ^ 2))⁻¹
      (∀ t ∈ Set.Icc t₁ t₂, ∀ gammaTildeDot : ℝ,
        HasDerivWithinAt (fun s => schottGamma P E_c (p s)) gammaTildeDot (Set.Icc t₁ t₂) t →
        0 ≤ gammaTildeDot →
        wEff P E_c B_c (p t) * hbarOmegaC P E_c B_c (p t) ≤
          P.E_burn * Γ_fl * β_fl * ((1 + (eps_B P B₀) ^ 2) / (1 - eps_E P E₀)) *
            wEff P E_c B_c (p t)) ∧
      (schottGamma P E_c (p t₁) ≤ schottGamma P E_c (p t₂) →
        (∫ t in t₁..t₂, wEff P E_c B_c (p t) * hbarOmegaC P E_c B_c (p t)) ≤
        P.E_burn * Γ_fl * β_fl * ((1 + (eps_B P B₀) ^ 2) / (1 - eps_E P E₀)) *
          ∫ t in t₁..t₂, wEff P E_c B_c (p t))) := by
  constructor
  · -- Part (3a)
    intro t₁ t₂ β_fl Ω E B x p hlt hsol hβ0 hβ1 hdE hmhd Γ_fl
    let γdot_fn : ℝ → ℝ := fun t =>
      (P.q / (P.m * P.c)) * inner ℝ (E (x t) t) (betaVec P (p t)) +
        P.τ₀ * (P.q / (P.m * P.c)) ^ 2 *
          (inner ℝ (E (x t) t) (lorentzField P (E (x t) t) (B (x t) t) (p t)) -
            (lorentzGamma P (p t)) ^ 2 * wEffSq P (E (x t) t) (B (x t) t) (p t))
    have hpt : ∀ t ∈ Set.Icc t₁ t₂,
        wEff P (E (x t) t) (B (x t) t) (p t) * hbarOmegaC P (E (x t) t) (B (x t) t) (p t) ≤
          (P.E_burn * Γ_fl * β_fl + (3 / 2 : ℝ) * P.m * P.c ^ 2 * ‖E (x t) t‖ / P.E_S) *
            wEff P (E (x t) t) (B (x t) t) (p t) -
          P.E_burn * (P.m * P.c / |P.q|) * γdot_fn t := by
      intro t ht
      have h1 := wEff_mul_hbarOmegaC_eq P (E (x t) t) (B (x t) t) (p t)
      have hbal : wEff P (E (x t) t) (B (x t) t) (p t) * hbarOmegaC P (E (x t) t) (B (x t) t) (p t) =
          P.E_burn * (P.sgn_q * inner ℝ (E (x t) t) (betaVec P (p t)) - (P.m * P.c / |P.q|) * γdot_fn t) +
          ((3 / 2 : ℝ) * P.m * P.c ^ 2 / P.E_S) *
            inner ℝ (E (x t) t) (lorentzField P (E (x t) t) (B (x t) t) (p t)) := by
        rw [h1]
        dsimp only [γdot_fn]
        unfold P_rad PhysParams.E_burn PhysParams.sgn_q PhysParams.E_S
        have hτ : P.τ₀ = (2 / 3 : ℝ) * (P.α_q * P.lambda_C / P.c) := by
          rw [P.τ₀_eq_two_thirds_r_q_div_c, P.r_q_eq_alpha_mul_lambda_C]
        rw [hτ]; unfold PhysParams.lambda_C
        have hq2 : P.q ^ 2 = |P.q| ^ 2 := (sq_abs P.q).symm
        have hα := P.α_q_pos.ne'; have hm := P.hm.ne'; have hc := P.hc.ne'
        have hq := P.q_abs_pos.ne'; have hℏ := P.hℏ.ne'
        field_simp
        rw [hq2]
        have h1 : P.q ^ 2 = |P.q| ^ 2 := hq2
        ring_nf
        rw [show P.q ^ 2 = |P.q| ^ 2 from h1]
        ring
      rw [hbal]
      have hinner := ideal_mhd_inner_le P hβ0 hβ1 (E (x t) t) (B (x t) t) (p t)
        (hmhd t ht).1 (hmhd t ht).2
      have hsgn : P.sgn_q * inner ℝ (E (x t) t) (betaVec P (p t)) ≤
          Γ_fl * β_fl * wEff P (E (x t) t) (B (x t) t) (p t) := by
        calc P.sgn_q * inner ℝ (E (x t) t) (betaVec P (p t))
            ≤ |P.sgn_q * inner ℝ (E (x t) t) (betaVec P (p t))| := le_abs_self _
          _ = |inner ℝ (E (x t) t) (betaVec P (p t))| := by rw [abs_mul, P.abs_sgn_q, one_mul]
          _ ≤ Γ_fl * β_fl * wEff P (E (x t) t) (B (x t) t) (p t) := hinner
      have hE_le_cB : ‖E (x t) t‖ ≤ P.c * ‖B (x t) t‖ := by
        have hcb_nn : 0 ≤ P.c * ‖B (x t) t‖ := mul_nonneg P.hc.le (norm_nonneg _)
        calc ‖E (x t) t‖ ≤ β_fl * P.c * ‖B (x t) t‖ := (hmhd t ht).2
          _ = β_fl * (P.c * ‖B (x t) t‖) := by ring
          _ ≤ 1 * (P.c * ‖B (x t) t‖) := mul_le_mul_of_nonneg_right hβ1.le hcb_nn
          _ = P.c * ‖B (x t) t‖ := one_mul _
      have hFL := (le_abs_self _).trans
        (ideal_mhd_E_dot_FL_le P (E (x t) t) (B (x t) t) (p t) (hmhd t ht).1 hE_le_cB)
      have hc1 : 0 < P.E_burn := P.E_burn_pos
      have hc2 : 0 < (3 / 2 : ℝ) * P.m * P.c ^ 2 / P.E_S := by
        have := P.hm; have := P.hc; have := P.E_S_pos; positivity
      have hterm1 : P.E_burn * (P.sgn_q * inner ℝ (E (x t) t) (betaVec P (p t))) ≤
          P.E_burn * (Γ_fl * β_fl * wEff P (E (x t) t) (B (x t) t) (p t)) :=
        mul_le_mul_of_nonneg_left hsgn hc1.le
      have hterm2 : ((3 / 2 : ℝ) * P.m * P.c ^ 2 / P.E_S) *
            inner ℝ (E (x t) t) (lorentzField P (E (x t) t) (B (x t) t) (p t)) ≤
          ((3 / 2 : ℝ) * P.m * P.c ^ 2 / P.E_S) *
            (‖E (x t) t‖ * wEff P (E (x t) t) (B (x t) t) (p t)) :=
        mul_le_mul_of_nonneg_left hFL hc2.le
      have hring : ((3 / 2 : ℝ) * P.m * P.c ^ 2 / P.E_S) *
            (‖E (x t) t‖ * wEff P (E (x t) t) (B (x t) t) (p t)) =
          ((3 / 2 : ℝ) * P.m * P.c ^ 2 * ‖E (x t) t‖ / P.E_S) *
            wEff P (E (x t) t) (B (x t) t) (p t) := by ring
      linarith
    constructor
    · intro t ht γdot hderiv hγnn
      have huniq : γdot = γdot_fn t := (uniqueDiffOn_Icc hlt t ht).eq_deriv _ hderiv
        (model2_gamma_deriv_of_dE_zero P hsol ht (hdE t ht))
      have h := hpt t ht
      rw [← huniq] at h
      have hcoeff : 0 ≤ P.E_burn * (P.m * P.c / |P.q|) := by
        have := P.E_burn_pos; have := P.hm; have := P.hc; have := P.q_abs_pos; positivity
      nlinarith
    · intro hgain
      have hx_cont : ContinuousOn x (Set.Icc t₁ t₂) := fun t ht => (hsol.hx_deriv t ht).continuousWithinAt
      have hp_cont : ContinuousOn p (Set.Icc t₁ t₂) := fun t ht => (hsol.hp_deriv t ht).continuousWithinAt
      have hE_cont : ContinuousOn (fun t => E (x t) t) (Set.Icc t₁ t₂) := by
        intro t ht
        have hc : ContinuousAt (fun z : Vec3 × ℝ => E z.1 z.2) (x t, t) :=
          (hsol.hE_c1 (x t) (hsol.hx_mem t ht) t ht).continuousAt
        have hpair : ContinuousWithinAt (fun s : ℝ => (x s, s)) (Set.Icc t₁ t₂) t :=
          (hx_cont t ht).prodMk continuousWithinAt_id
        exact ContinuousAt.comp_continuousWithinAt (f := fun s => (x s, s)) hc hpair
      have hB_cont : ContinuousOn (fun t => B (x t) t) (Set.Icc t₁ t₂) := by
        intro t ht
        have hc : ContinuousAt (fun z : Vec3 × ℝ => B z.1 z.2) (x t, t) :=
          (hsol.hB_c1 (x t) (hsol.hx_mem t ht) t ht).continuousAt
        have hpair : ContinuousWithinAt (fun s : ℝ => (x s, s)) (Set.Icc t₁ t₂) t :=
          (hx_cont t ht).prodMk continuousWithinAt_id
        exact ContinuousAt.comp_continuousWithinAt (f := fun s => (x s, s)) hc hpair
      have hγ_cont : ContinuousOn (fun t => lorentzGamma P (p t)) (Set.Icc t₁ t₂) := by
        have h1 : ContinuousOn (fun t => ‖uVec P (p t)‖) (Set.Icc t₁ t₂) :=
          continuous_norm.comp_continuousOn (hp_cont.const_smul (1 / (P.m * P.c)))
        exact Continuous.comp_continuousOn Real.continuous_sqrt (continuousOn_const.add (h1.pow 2))
      have hβvec_cont : ContinuousOn (fun t => betaVec P (p t)) (Set.Icc t₁ t₂) := by
        have hcoeff : ContinuousOn (fun t => (1 : ℝ) / (lorentzGamma P (p t) * P.m)) (Set.Icc t₁ t₂) :=
          continuousOn_const.div (hγ_cont.mul continuousOn_const) fun t _ =>
            mul_ne_zero (lorentzGamma_pos P (p t)).ne' P.hm.ne'
        exact (hcoeff.smul hp_cont).const_smul (1 / P.c)
      have hcross_cont : ContinuousOn (fun t => cross3 (betaVec P (p t)) (P.c • B (x t) t)) (Set.Icc t₁ t₂) := by
        have hB_c := hB_cont.const_smul P.c
        have hc0 := (EuclideanSpace.proj (0 : Fin 3)).continuous.comp_continuousOn hβvec_cont
        have hc1 := (EuclideanSpace.proj (1 : Fin 3)).continuous.comp_continuousOn hβvec_cont
        have hc2 := (EuclideanSpace.proj (2 : Fin 3)).continuous.comp_continuousOn hβvec_cont
        have hb0 := (EuclideanSpace.proj (0 : Fin 3)).continuous.comp_continuousOn hB_c
        have hb1 := (EuclideanSpace.proj (1 : Fin 3)).continuous.comp_continuousOn hB_c
        have hb2 := (EuclideanSpace.proj (2 : Fin 3)).continuous.comp_continuousOn hB_c
        have heq : (fun t => cross3 (betaVec P (p t)) (P.c • B (x t) t)) =
            fun t => ((betaVec P (p t)) 1 * (P.c • B (x t) t) 2 - (betaVec P (p t)) 2 * (P.c • B (x t) t) 1) • eX +
                     ((betaVec P (p t)) 2 * (P.c • B (x t) t) 0 - (betaVec P (p t)) 0 * (P.c • B (x t) t) 2) • eY +
                     ((betaVec P (p t)) 0 * (P.c • B (x t) t) 1 - (betaVec P (p t)) 1 * (P.c • B (x t) t) 0) • eZ := by
          ext t i; fin_cases i <;> simp [cross3, eX, eY, eZ, PiLp.toLp_apply]
        rw [heq]
        exact ((((hc1.mul hb2).sub (hc2.mul hb1)).smul continuousOn_const).add
          (((hc2.mul hb0).sub (hc0.mul hb2)).smul continuousOn_const)).add
          (((hc0.mul hb1).sub (hc1.mul hb0)).smul continuousOn_const)
      have hFL_cont : ContinuousOn (fun t => lorentzField P (E (x t) t) (B (x t) t) (p t)) (Set.Icc t₁ t₂) :=
        hE_cont.add hcross_cont
      have hwSq_cont : ContinuousOn (fun t => wEffSq P (E (x t) t) (B (x t) t) (p t)) (Set.Icc t₁ t₂) :=
        ((continuous_norm.comp_continuousOn hFL_cont).pow 2).sub ((hE_cont.inner hβvec_cont).pow 2)
      have hw_cont : ContinuousOn (fun t => wEff P (E (x t) t) (B (x t) t) (p t)) (Set.Icc t₁ t₂) :=
        Continuous.comp_continuousOn Real.continuous_sqrt hwSq_cont
      have hω_cont : ContinuousOn (fun t => hbarOmegaC P (E (x t) t) (B (x t) t) (p t)) (Set.Icc t₁ t₂) :=
        (continuousOn_const.mul (hγ_cont.pow 2)).mul hw_cont
      have hγdot_cont : ContinuousOn γdot_fn (Set.Icc t₁ t₂) :=
        (continuousOn_const.mul (hE_cont.inner hβvec_cont)).add
          (continuousOn_const.mul ((hE_cont.inner hFL_cont).sub ((hγ_cont.pow 2).mul hwSq_cont)))
      have hftc : (∫ t in t₁..t₂, γdot_fn t) = lorentzGamma P (p t₂) - lorentzGamma P (p t₁) := by
        refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hlt.le hγ_cont ?_
          (hγdot_cont.intervalIntegrable_of_Icc hlt.le)
        intro t ht'
        exact (model2_gamma_deriv_of_dE_zero P hsol (Set.Ioo_subset_Icc_self ht')
          (hdE t (Set.Ioo_subset_Icc_self ht'))).hasDerivAt (Icc_mem_nhds ht'.1 ht'.2)
      have hlhs_int : IntervalIntegrable
          (fun t => wEff P (E (x t) t) (B (x t) t) (p t) *
            hbarOmegaC P (E (x t) t) (B (x t) t) (p t)) MeasureTheory.volume t₁ t₂ :=
        (hw_cont.mul hω_cont).intervalIntegrable_of_Icc hlt.le
      have hrhs_cont : ContinuousOn (fun t =>
          (P.E_burn * Γ_fl * β_fl + (3 / 2 : ℝ) * P.m * P.c ^ 2 * ‖E (x t) t‖ / P.E_S) *
            wEff P (E (x t) t) (B (x t) t) (p t)) (Set.Icc t₁ t₂) :=
        (continuousOn_const.add
          ((continuousOn_const.mul (continuous_norm.comp_continuousOn hE_cont)).div_const _)).mul hw_cont
      have hrhs_int : IntervalIntegrable (fun t =>
          (P.E_burn * Γ_fl * β_fl + (3 / 2 : ℝ) * P.m * P.c ^ 2 * ‖E (x t) t‖ / P.E_S) *
            wEff P (E (x t) t) (B (x t) t) (p t)) MeasureTheory.volume t₁ t₂ :=
        hrhs_cont.intervalIntegrable_of_Icc hlt.le
      have hγdot_int : IntervalIntegrable γdot_fn MeasureTheory.volume t₁ t₂ :=
        hγdot_cont.intervalIntegrable_of_Icc hlt.le
      have hmono := intervalIntegral.integral_mono_on hlt.le hlhs_int
        (hrhs_int.sub (hγdot_int.const_mul (P.E_burn * (P.m * P.c / |P.q|)))) hpt
      rw [intervalIntegral.integral_sub hrhs_int (hγdot_int.const_mul _),
          intervalIntegral.integral_const_mul, hftc] at hmono
      have hcoeff : 0 ≤ P.E_burn * (P.m * P.c / |P.q|) := by
        have := P.E_burn_pos; have := P.hm; have := P.hc; have := P.q_abs_pos; positivity
      nlinarith
  · -- Part (3b): static uniform ideal-MHD fields with ε_E < 1
    intro t₁ t₂ β_fl E₀ B₀ Ω E_c B_c x p hlt hsol hβ0 hβ1 hE₀ hB₀ hepsE hEc hBc hEB hEmhd Γ_fl
    let a := P.q / (P.m * P.c)
    let b := P.c • B_c
    let sdot : ℝ → ℝ := fun t =>
      a * inner ℝ E_c (betaVec P (p t)) -
        P.τ₀ * a ^ 2 * (1 - P.τ₀ * a * inner ℝ E_c (betaVec P (p t))) *
          (lorentzGamma P (p t)) ^ 2 * wEffSq P E_c B_c (p t) -
        P.τ₀ ^ 2 * a ^ 3 * (inner ℝ E_c (betaVec P (p t)) * (‖E_c‖ ^ 2 - ‖b‖ ^ 2) +
          inner ℝ E_c b * inner ℝ (betaVec P (p t)) b)
    have h1me_pos : 0 < 1 - eps_E P E₀ := by linarith
    have hpt : ∀ t ∈ Set.Icc t₁ t₂,
        wEff P E_c B_c (p t) * hbarOmegaC P E_c B_c (p t) ≤
          P.E_burn * Γ_fl * β_fl * ((1 + (eps_B P B₀) ^ 2) / (1 - eps_E P E₀)) *
            wEff P E_c B_c (p t) -
          (P.E_burn * (P.m * P.c / |P.q|) / (1 - eps_E P E₀)) * sdot t := by
      intro t ht
      have hEb0 : inner ℝ E_c b = 0 := by
        dsimp only [b]; rw [real_inner_smul_right, hEB, mul_zero]
      have h1mah : 1 - eps_E P E₀ ≤ 1 - P.τ₀ * a * inner ℝ E_c (betaVec P (p t)) := by
        have hcs : |inner ℝ E_c (betaVec P (p t))| ≤ E₀ := by
          calc |inner ℝ E_c (betaVec P (p t))|
              ≤ ‖E_c‖ * ‖betaVec P (p t)‖ := abs_real_inner_le_norm _ _
            _ ≤ E₀ * 1 := mul_le_mul hEc (le_of_lt (betaMag_lt_one P (p t))) (norm_nonneg _) hE₀
            _ = E₀ := mul_one _
        have htau : |P.τ₀ * a * inner ℝ E_c (betaVec P (p t))| ≤ eps_E P E₀ := by
          dsimp only [a]; unfold eps_E
          rw [abs_mul, abs_mul, abs_div, abs_of_pos P.τ₀_pos, abs_of_pos (mul_pos P.hm P.hc)]
          have hc : 0 ≤ P.τ₀ * (|P.q| / (P.m * P.c)) := by
            have := P.τ₀_pos; have := P.q_abs_pos; have := P.hm; have := P.hc; positivity
          have := mul_le_mul_of_nonneg_left hcs hc
          linarith [show P.τ₀ * (|P.q| / (P.m * P.c)) * E₀ = P.τ₀ * |P.q| * E₀ / (P.m * P.c) by ring]
        linarith [(abs_le.mp htau).2]
      have hrad_nn : 0 ≤ P.τ₀ * a ^ 2 * (lorentzGamma P (p t)) ^ 2 * wEffSq P E_c B_c (p t) := by
        have := P.τ₀_pos; have := wEffSq_nonneg P E_c B_c (p t); positivity
      have hsdot_eq : sdot t =
          a * inner ℝ E_c (betaVec P (p t)) * (1 + P.τ₀ ^ 2 * a ^ 2 * (‖b‖ ^ 2 - ‖E_c‖ ^ 2)) -
          (1 - P.τ₀ * a * inner ℝ E_c (betaVec P (p t))) *
            (P.τ₀ * a ^ 2 * (lorentzGamma P (p t)) ^ 2 * wEffSq P E_c B_c (p t)) := by
        dsimp only [sdot]; rw [hEb0, zero_mul, add_zero]; ring
      have hb_sq : ‖b‖ ^ 2 = P.c ^ 2 * ‖B_c‖ ^ 2 := by
        dsimp only [b]; rw [norm_smul, Real.norm_eq_abs, abs_of_pos P.hc, mul_pow]
      have hdiff_nn : 0 ≤ ‖b‖ ^ 2 - ‖E_c‖ ^ 2 := by
        rw [hb_sq]
        have hcb_nn : 0 ≤ P.c * ‖B_c‖ := mul_nonneg P.hc.le (norm_nonneg _)
        have hE_le : ‖E_c‖ ≤ P.c * ‖B_c‖ := by
          calc ‖E_c‖ ≤ β_fl * P.c * ‖B_c‖ := hEmhd
            _ = β_fl * (P.c * ‖B_c‖) := by ring
            _ ≤ 1 * (P.c * ‖B_c‖) := mul_le_mul_of_nonneg_right hβ1.le hcb_nn
            _ = P.c * ‖B_c‖ := one_mul _
        have hsq := sq_le_sq' (by linarith [norm_nonneg E_c, hcb_nn]) hE_le
        linarith [show (P.c * ‖B_c‖) ^ 2 = P.c ^ 2 * ‖B_c‖ ^ 2 by ring]
      have hfac_le : 0 ≤ 1 + P.τ₀ ^ 2 * a ^ 2 * (‖b‖ ^ 2 - ‖E_c‖ ^ 2) ∧
          1 + P.τ₀ ^ 2 * a ^ 2 * (‖b‖ ^ 2 - ‖E_c‖ ^ 2) ≤ 1 + (eps_B P B₀) ^ 2 := by
        constructor
        · positivity
        · have hB_sq : ‖B_c‖ ^ 2 ≤ B₀ ^ 2 := sq_le_sq' (by linarith [norm_nonneg B_c]) hBc
          have h1 : ‖b‖ ^ 2 - ‖E_c‖ ^ 2 ≤ P.c ^ 2 * B₀ ^ 2 := by
            rw [hb_sq]; nlinarith [sq_nonneg ‖E_c‖, sq_nonneg P.c]
          have h2 : P.τ₀ ^ 2 * a ^ 2 * (P.c ^ 2 * B₀ ^ 2) = (eps_B P B₀) ^ 2 := by
            dsimp only [a]; unfold eps_B
            have hq2 : P.q ^ 2 = |P.q| ^ 2 := (sq_abs P.q).symm
            have hm := P.hm.ne'; have hc := P.hc.ne'
            field_simp; rw [hq2]; ring
          have h3 : P.τ₀ ^ 2 * a ^ 2 * (‖b‖ ^ 2 - ‖E_c‖ ^ 2) ≤ P.τ₀ ^ 2 * a ^ 2 * (P.c ^ 2 * B₀ ^ 2) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
          linarith
      have hinner := ideal_mhd_inner_le P hβ0 hβ1 E_c B_c (p t) hEB hEmhd
      have ha_abs : |a| = |P.q| / (P.m * P.c) := by
        dsimp only [a]; rw [abs_div, abs_of_pos (mul_pos P.hm P.hc)]
      have hterm_le : a * inner ℝ E_c (betaVec P (p t)) * (1 + P.τ₀ ^ 2 * a ^ 2 * (‖b‖ ^ 2 - ‖E_c‖ ^ 2)) ≤
          (|P.q| / (P.m * P.c)) * (Γ_fl * β_fl * wEff P E_c B_c (p t)) * (1 + (eps_B P B₀) ^ 2) := by
        calc a * inner ℝ E_c (betaVec P (p t)) * (1 + P.τ₀ ^ 2 * a ^ 2 * (‖b‖ ^ 2 - ‖E_c‖ ^ 2))
            ≤ |a * inner ℝ E_c (betaVec P (p t))| * (1 + P.τ₀ ^ 2 * a ^ 2 * (‖b‖ ^ 2 - ‖E_c‖ ^ 2)) :=
              mul_le_mul_of_nonneg_right (le_abs_self _) hfac_le.1
          _ ≤ (|P.q| / (P.m * P.c) * (Γ_fl * β_fl * wEff P E_c B_c (p t))) * (1 + (eps_B P B₀) ^ 2) := by
              rw [abs_mul, ha_abs]
              refine mul_le_mul (mul_le_mul_of_nonneg_left hinner (by have := P.q_abs_pos; have := P.hm; have := P.hc; positivity))
                hfac_le.2 hfac_le.1 (by have := P.q_abs_pos; have := P.hm; have := P.hc; have := wEff_nonneg P E_c B_c (p t); positivity)
      have hbound_rad : (1 - eps_E P E₀) * (P.τ₀ * a ^ 2 * (lorentzGamma P (p t)) ^ 2 * wEffSq P E_c B_c (p t)) ≤
          (|P.q| / (P.m * P.c)) * (Γ_fl * β_fl * wEff P E_c B_c (p t)) * (1 + (eps_B P B₀) ^ 2) - sdot t := by
        have hstep := mul_le_mul_of_nonneg_right h1mah hrad_nn
        linarith [hsdot_eq]
      have hrad_conv : wEff P E_c B_c (p t) * hbarOmegaC P E_c B_c (p t) =
          P.E_burn * (P.m * P.c / |P.q|) *
            (P.τ₀ * a ^ 2 * (lorentzGamma P (p t)) ^ 2 * wEffSq P E_c B_c (p t)) := by
        rw [wEff_mul_hbarOmegaC_eq]
        dsimp only [a]; unfold P_rad PhysParams.E_burn
        have hα := P.α_q_pos.ne'; have hm := P.hm.ne'; have hc := P.hc.ne'; have hq := P.q_abs_pos.ne'
        field_simp
      rw [hrad_conv]
      have hmul_pos : 0 < P.E_burn * (P.m * P.c / |P.q|) / (1 - eps_E P E₀) := by
        have := P.E_burn_pos; have := P.hm; have := P.hc; have := P.q_abs_pos; positivity
      have hscaled := mul_le_mul_of_nonneg_left hbound_rad hmul_pos.le
      have hlhs_eq : (P.E_burn * (P.m * P.c / |P.q|) / (1 - eps_E P E₀)) *
            ((1 - eps_E P E₀) * (P.τ₀ * a ^ 2 * (lorentzGamma P (p t)) ^ 2 * wEffSq P E_c B_c (p t))) =
          P.E_burn * (P.m * P.c / |P.q|) *
            (P.τ₀ * a ^ 2 * (lorentzGamma P (p t)) ^ 2 * wEffSq P E_c B_c (p t)) := by
        field_simp [h1me_pos.ne']
      have hrhs_eq : (P.E_burn * (P.m * P.c / |P.q|) / (1 - eps_E P E₀)) *
            ((|P.q| / (P.m * P.c)) * (Γ_fl * β_fl * wEff P E_c B_c (p t)) * (1 + (eps_B P B₀) ^ 2) - sdot t) =
          P.E_burn * Γ_fl * β_fl * ((1 + (eps_B P B₀) ^ 2) / (1 - eps_E P E₀)) * wEff P E_c B_c (p t) -
          (P.E_burn * (P.m * P.c / |P.q|) / (1 - eps_E P E₀)) * sdot t := by
        have hm := P.hm.ne'; have hc := P.hc.ne'; have hq := P.q_abs_pos.ne'
        field_simp [h1me_pos.ne']
      linarith
    constructor
    · intro t ht gtd hderiv hgtd_nn
      have huniq : gtd = sdot t := (uniqueDiffOn_Icc hlt t ht).eq_deriv _ hderiv (model2_schottGamma_deriv P hsol ht)
      have h := hpt t ht
      rw [← huniq] at h
      have hcoeff : 0 ≤ P.E_burn * (P.m * P.c / |P.q|) / (1 - eps_E P E₀) := by
        have := P.E_burn_pos; have := P.hm; have := P.hc; have := P.q_abs_pos; positivity
      nlinarith
    · intro hgain
      have hp_cont : ContinuousOn p (Set.Icc t₁ t₂) := fun t ht => (hsol.hp_deriv t ht).continuousWithinAt
      have hγ_cont : ContinuousOn (fun t => lorentzGamma P (p t)) (Set.Icc t₁ t₂) := by
        have h1 : ContinuousOn (fun t => ‖uVec P (p t)‖) (Set.Icc t₁ t₂) :=
          continuous_norm.comp_continuousOn (hp_cont.const_smul (1 / (P.m * P.c)))
        exact Continuous.comp_continuousOn Real.continuous_sqrt (continuousOn_const.add (h1.pow 2))
      have hschott_cont : ContinuousOn (fun t => schottGamma P E_c (p t)) (Set.Icc t₁ t₂) := by
        unfold schottGamma uVec
        exact hγ_cont.sub (continuousOn_const.mul (continuousOn_const.inner (hp_cont.const_smul (1 / (P.m * P.c)))))
      have hβvec_cont : ContinuousOn (fun t => betaVec P (p t)) (Set.Icc t₁ t₂) := by
        have hcoeff : ContinuousOn (fun t => (1 : ℝ) / (lorentzGamma P (p t) * P.m)) (Set.Icc t₁ t₂) :=
          continuousOn_const.div (hγ_cont.mul continuousOn_const) fun t _ =>
            mul_ne_zero (lorentzGamma_pos P (p t)).ne' P.hm.ne'
        exact (hcoeff.smul hp_cont).const_smul (1 / P.c)
      have hcross_cont : ContinuousOn (fun t => cross3 (betaVec P (p t)) (P.c • B_c)) (Set.Icc t₁ t₂) := by
        have hc0 := (EuclideanSpace.proj (0 : Fin 3)).continuous.comp_continuousOn hβvec_cont
        have hc1 := (EuclideanSpace.proj (1 : Fin 3)).continuous.comp_continuousOn hβvec_cont
        have hc2 := (EuclideanSpace.proj (2 : Fin 3)).continuous.comp_continuousOn hβvec_cont
        have heq : (fun t => cross3 (betaVec P (p t)) (P.c • B_c)) =
            fun t => ((betaVec P (p t)) 1 * (P.c • B_c) 2 - (betaVec P (p t)) 2 * (P.c • B_c) 1) • eX +
                     ((betaVec P (p t)) 2 * (P.c • B_c) 0 - (betaVec P (p t)) 0 * (P.c • B_c) 2) • eY +
                     ((betaVec P (p t)) 0 * (P.c • B_c) 1 - (betaVec P (p t)) 1 * (P.c • B_c) 0) • eZ := by
          ext t i; fin_cases i <;> simp [cross3, eX, eY, eZ, PiLp.toLp_apply]
        rw [heq]
        exact ((((hc1.mul continuousOn_const).sub (hc2.mul continuousOn_const)).smul continuousOn_const).add
          (((hc2.mul continuousOn_const).sub (hc0.mul continuousOn_const)).smul continuousOn_const)).add
          (((hc0.mul continuousOn_const).sub (hc1.mul continuousOn_const)).smul continuousOn_const)
      have hFL_cont : ContinuousOn (fun t => lorentzField P E_c B_c (p t)) (Set.Icc t₁ t₂) :=
        continuousOn_const.add hcross_cont
      have hwSq_cont : ContinuousOn (fun t => wEffSq P E_c B_c (p t)) (Set.Icc t₁ t₂) :=
        ((continuous_norm.comp_continuousOn hFL_cont).pow 2).sub ((continuousOn_const.inner hβvec_cont).pow 2)
      have hw_cont : ContinuousOn (fun t => wEff P E_c B_c (p t)) (Set.Icc t₁ t₂) :=
        Continuous.comp_continuousOn Real.continuous_sqrt hwSq_cont
      have hω_cont : ContinuousOn (fun t => hbarOmegaC P E_c B_c (p t)) (Set.Icc t₁ t₂) :=
        (continuousOn_const.mul (hγ_cont.pow 2)).mul hw_cont
      have hsdot_cont : ContinuousOn sdot (Set.Icc t₁ t₂) :=
        ((continuousOn_const.mul (continuousOn_const.inner hβvec_cont)).sub
          (((continuousOn_const.mul (continuousOn_const.sub (continuousOn_const.mul (continuousOn_const.inner hβvec_cont)))).mul
            (hγ_cont.pow 2)).mul hwSq_cont)).sub
          (continuousOn_const.mul (((continuousOn_const.inner hβvec_cont).mul continuousOn_const).add
            (continuousOn_const.mul (hβvec_cont.inner continuousOn_const))))
      have hftc : (∫ t in t₁..t₂, sdot t) = schottGamma P E_c (p t₂) - schottGamma P E_c (p t₁) := by
        refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hlt.le hschott_cont ?_
          (hsdot_cont.intervalIntegrable_of_Icc hlt.le)
        intro t ht'
        exact (model2_schottGamma_deriv P hsol (Set.Ioo_subset_Icc_self ht')).hasDerivAt
          (Icc_mem_nhds ht'.1 ht'.2)
      have hlhs_int : IntervalIntegrable
          (fun t => wEff P E_c B_c (p t) * hbarOmegaC P E_c B_c (p t)) MeasureTheory.volume t₁ t₂ :=
        (hw_cont.mul hω_cont).intervalIntegrable_of_Icc hlt.le
      have hw_int : IntervalIntegrable (fun t => wEff P E_c B_c (p t)) MeasureTheory.volume t₁ t₂ :=
        hw_cont.intervalIntegrable_of_Icc hlt.le
      have hsdot_int : IntervalIntegrable sdot MeasureTheory.volume t₁ t₂ :=
        hsdot_cont.intervalIntegrable_of_Icc hlt.le
      have hmono := intervalIntegral.integral_mono_on hlt.le hlhs_int
        ((hw_int.const_mul (P.E_burn * Γ_fl * β_fl * ((1 + (eps_B P B₀) ^ 2) / (1 - eps_E P E₀)))).sub
          (hsdot_int.const_mul (P.E_burn * (P.m * P.c / |P.q|) / (1 - eps_E P E₀)))) hpt
      rw [intervalIntegral.integral_sub (hw_int.const_mul _) (hsdot_int.const_mul _),
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, hftc] at hmono
      have hcoeff : 0 ≤ P.E_burn * (P.m * P.c / |P.q|) / (1 - eps_E P E₀) := by
        have := P.E_burn_pos; have := P.hm; have := P.hc; have := P.q_abs_pos; positivity
      nlinarith

/-- **Theorem 2(4) proof.** -/
theorem theorem_2_part4_escape_alternatives_proof
    (P : PhysParams) :
    (∀ (E B p : Vec3),
      let F := P.c ^ 2 * ‖B‖ ^ 2 - ‖E‖ ^ 2
      let G := inner ℝ E (P.c • B)
      let E_star := Real.sqrt ((Real.sqrt (F ^ 2 + 4 * G ^ 2) - F) / 2)
      E_star / lorentzGamma P p ≤ wEff P E B p) ∧
    (∀ {t₁ t₂ : ℝ} {E B : Vec3 → ℝ → Vec3} {x p : ℝ → Vec3},
      t₁ < t₂ → IsModel1Solution P E B t₁ t₂ x p →
      ∀ t ∈ Set.Icc t₁ t₂, ∀ γdot : ℝ,
        HasDerivWithinAt (fun s => lorentzGamma P (p s)) γdot (Set.Icc t₁ t₂) t →
        0 ≤ γdot →
        let F := P.c ^ 2 * ‖B (x t) t‖ ^ 2 - ‖E (x t) t‖ ^ 2
        let G := inner ℝ (E (x t) t) (P.c • B (x t) t)
        let E_star := Real.sqrt ((Real.sqrt (F ^ 2 + 4 * G ^ 2) - F) / 2)
        0 < E_star →
        (betaMag P (p t)) ^ 2 * hbarOmegaC P (E (x t) t) (B (x t) t) (p t) ≤
          lorentzGamma P (p t) * betaMag P (p t) * (‖E (x t) t‖ / E_star) * P.E_burn) ∧
    (∀ {t₁ t₂ β₀ : ℝ} {E B : Vec3 → ℝ → Vec3} {x p : ℝ → Vec3},
      t₁ < t₂ → IsModel1Solution P E B t₁ t₂ x p →
      0 ≤ β₀ → β₀ < 1 →
      let Γ₀ := (Real.sqrt (1 - β₀ ^ 2))⁻¹
      (∀ t ∈ Set.Icc t₁ t₂, ∀ γdot : ℝ,
        HasDerivWithinAt (fun s => lorentzGamma P (p s)) γdot (Set.Icc t₁ t₂) t →
        0 < wEff P (E (x t) t) (B (x t) t) (p t) → 0 < betaMag P (p t) →
        P.E_burn * Γ₀ * β₀ < (betaMag P (p t)) ^ 2 * hbarOmegaC P (E (x t) t) (B (x t) t) (p t) →
        (inner ℝ (E (x t) t) (B (x t) t) ≠ 0 ∨ P.c * ‖B (x t) t‖ ≤ ‖E (x t) t‖) ∨
        (inner ℝ (E (x t) t) (B (x t) t) = 0 ∧ β₀ * P.c * ‖B (x t) t‖ < ‖E (x t) t‖ ∧
          ‖E (x t) t‖ < P.c * ‖B (x t) t‖) ∨
        γdot < 0) ∧
      ((0 < ∫ t in t₁..t₂, wEff P (E (x t) t) (B (x t) t) (p t)) →
        P.E_burn * Γ₀ * β₀ * (∫ t in t₁..t₂, wEff P (E (x t) t) (B (x t) t) (p t)) <
          (∫ t in t₁..t₂, wEff P (E (x t) t) (B (x t) t) (p t) * (betaMag P (p t)) ^ 2 *
            hbarOmegaC P (E (x t) t) (B (x t) t) (p t)) →
        (∃ t ∈ Set.Icc t₁ t₂, inner ℝ (E (x t) t) (B (x t) t) ≠ 0 ∨
          P.c * ‖B (x t) t‖ ≤ ‖E (x t) t‖) ∨
        (∃ t ∈ Set.Icc t₁ t₂, inner ℝ (E (x t) t) (B (x t) t) = 0 ∧
          β₀ * P.c * ‖B (x t) t‖ < ‖E (x t) t‖ ∧ ‖E (x t) t‖ < P.c * ‖B (x t) t‖) ∨
        lorentzGamma P (p t₂) < lorentzGamma P (p t₁))) := by
  -- Part (4a)(i): Lorentz-invariant floor E_*/γ ≤ wEff via exact explicit rest-frame boost!
  have hfloor : ∀ (E B p : Vec3),
      let F := P.c ^ 2 * ‖B‖ ^ 2 - ‖E‖ ^ 2
      let G := inner ℝ E (P.c • B)
      let E_star := Real.sqrt ((Real.sqrt (F ^ 2 + 4 * G ^ 2) - F) / 2)
      E_star / lorentzGamma P p ≤ wEff P E B p := by
    intro E B p F G E_star
    set γ := lorentzGamma P p
    set u := uVec P p
    set b := P.c • B
    have hγ_ge1 : 1 ≤ γ := one_le_lorentzGamma P p
    have hγ_pos : 0 < γ := lorentzGamma_pos P p
    have hγp1 : 0 < γ + 1 := by linarith
    have hu_sq : ‖u‖ ^ 2 = γ ^ 2 - 1 := norm_uVec_sq P p
    have hb_sq : ‖b‖ ^ 2 = P.c ^ 2 * ‖B‖ ^ 2 := by
      dsimp only [b]; rw [norm_smul, Real.norm_eq_abs, abs_of_pos P.hc, mul_pow]
    -- Rest-frame electric and magnetic fields E', B'
    let VE := γ • E + cross3 u b
    let SE := inner ℝ E u
    let VB := γ • b - cross3 u E
    let SB := inner ℝ b u
    let E' := VE - (SE / (γ + 1)) • u
    let B' := VB - (SB / (γ + 1)) • u
    have hVE_u : inner ℝ VE u = γ * SE := by
      dsimp only [VE, SE]
      rw [inner_add_left, real_inner_smul_left, inner_cross3_left_self, add_zero]
    have hVB_u : inner ℝ VB u = γ * SB := by
      dsimp only [VB, SB]
      rw [inner_sub_left, real_inner_smul_left, inner_cross3_left_self, sub_zero]
    have hE'_sq : ‖E'‖ ^ 2 = ‖VE‖ ^ 2 - SE ^ 2 := by
      dsimp only [E']
      rw [norm_sub_sq_real, real_inner_smul_right, hVE_u, norm_smul, Real.norm_eq_abs, mul_pow,
          sq_abs, hu_sq]
      field_simp [hγp1.ne']; ring
    have hB'_sq : ‖B'‖ ^ 2 = ‖VB‖ ^ 2 - SB ^ 2 := by
      dsimp only [B']
      rw [norm_sub_sq_real, real_inner_smul_right, hVB_u, norm_smul, Real.norm_eq_abs, mul_pow,
          sq_abs, hu_sq]
      field_simp [hγp1.ne']; ring
    have hE'B' : inner ℝ E' B' = inner ℝ VE VB - SE * SB := by
      have h1 : inner ℝ VE ((SB / (γ + 1)) • u) = SB / (γ + 1) * (γ * SE) := by
        rw [real_inner_smul_right, hVE_u]
      have h2 : inner ℝ ((SE / (γ + 1)) • u) VB = SE / (γ + 1) * (γ * SB) := by
        rw [real_inner_smul_left, real_inner_comm, hVB_u]
      have h3 : inner ℝ ((SE / (γ + 1)) • u) ((SB / (γ + 1)) • u) =
          (SE / (γ + 1)) * (SB / (γ + 1)) * (γ ^ 2 - 1) := by
        rw [real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq, hu_sq]; ring
      dsimp only [E', B']
      rw [inner_sub_left, inner_sub_right VE VB ((SB / (γ + 1)) • u),
          inner_sub_right ((SE / (γ + 1)) • u) VB ((SB / (γ + 1)) • u), h1, h2, h3]
      field_simp [hγp1.ne']; ring
    -- Relate ‖E'‖², ‖B'‖², ⟪E', B'⟫ to W = γ² wEffSq, F, G
    set W := γ ^ 2 * wEffSq P E B p
    have hW_eq : ‖E'‖ ^ 2 = W := by
      rw [hE'_sq]
      have hβ : betaVec P p = (1 / γ) • u := betaVec_eq_uVec_div_gamma P p
      have hVE_eq : VE = γ • lorentzField P E B p := by
        unfold lorentzField; dsimp only [VE]
        rw [hβ, cross3_smul_left, smul_add, smul_smul, mul_one_div_cancel hγ_pos.ne', one_smul]
      have hSE_eq : SE = γ * inner ℝ E (betaVec P p) := by
        rw [hβ, real_inner_smul_right]; dsimp only [SE]; field_simp [hγ_pos.ne']
      rw [hVE_eq, norm_smul, Real.norm_eq_abs, abs_of_pos hγ_pos, mul_pow, hSE_eq, mul_pow]
      dsimp only [W]; unfold wEffSq; ring
    have hB'_eq : ‖B'‖ ^ 2 = W + F := by
      rw [hB'_sq, ← hW_eq, hE'_sq]
      have h1 : ‖VB‖ ^ 2 = γ ^ 2 * ‖b‖ ^ 2 - 2 * γ * inner ℝ b (cross3 u E) + ‖cross3 u E‖ ^ 2 := by
        dsimp only [VB]
        rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, abs_of_pos hγ_pos, mul_pow,
            real_inner_smul_left]
        ring
      have h2 : ‖VE‖ ^ 2 = γ ^ 2 * ‖E‖ ^ 2 + 2 * γ * inner ℝ E (cross3 u b) + ‖cross3 u b‖ ^ 2 := by
        dsimp only [VE]
        rw [norm_add_sq_real, norm_smul, Real.norm_eq_abs, abs_of_pos hγ_pos, mul_pow,
            real_inner_smul_left]
        ring
      have hcyc : inner ℝ b (cross3 u E) = -inner ℝ E (cross3 u b) := by
        rw [inner_vec3, inner_vec3]; simp [cross3, PiLp.toLp_apply]; ring
      have hl1 := norm_cross3_sq_add_inner_sq u b
      have hl2 := norm_cross3_sq_add_inner_sq u E
      rw [real_inner_comm b u] at hl1; rw [real_inner_comm E u] at hl2
      rw [h1, h2]
      dsimp only [SE, SB, F]
      rw [← hb_sq]
      nlinarith [hu_sq, hcyc, hl1, hl2]
    have hG_eq : inner ℝ E' B' = G := by
      rw [hE'B']
      have hvv : inner ℝ VE VB = γ ^ 2 * inner ℝ E b - inner ℝ (cross3 u b) (cross3 u E) := by
        have h1 : inner ℝ (γ • E) (γ • b) = γ ^ 2 * inner ℝ E b := by
          rw [real_inner_smul_left, real_inner_smul_right]; ring
        have h2 : inner ℝ (γ • E) (cross3 u E) = 0 := by
          rw [real_inner_smul_left, inner_cross3_self_right, mul_zero]
        have h3 : inner ℝ (cross3 u b) (γ • b) = 0 := by
          rw [real_inner_smul_right, inner_cross3_right_self, mul_zero]
        dsimp only [VE, VB]
        rw [inner_add_left, inner_sub_right, inner_sub_right, h1, h2, h3]
        ring
      have hcc : inner ℝ (cross3 u b) (cross3 u E) =
          ‖u‖ ^ 2 * inner ℝ E b - inner ℝ b u * inner ℝ E u := by
        rw [inner_vec3, inner_vec3, inner_vec3, inner_vec3, norm_sq_vec3]
        simp [cross3, PiLp.toLp_apply]; ring
      rw [hvv, hcc, hu_sq]
      dsimp only [SE, SB, G]
      ring
    -- Cauchy-Schwarz: G^2 = ⟪E', B'⟫^2 ≤ ‖E'‖^2 ‖B'‖^2 = W (W + F)!
    have hcs : G ^ 2 ≤ W * (W + F) := by
      rw [← hG_eq, ← hB'_eq, ← hW_eq]
      have := abs_real_inner_le_norm E' B'
      have hsq := sq_le_sq' (by linarith [abs_nonneg (inner ℝ E' B'), mul_nonneg (norm_nonneg E') (norm_nonneg B')]) this
      rw [sq_abs, mul_pow] at hsq
      exact hsq
    have hW_nn : 0 ≤ W := by rw [← hW_eq]; exact sq_nonneg _
    have hWF_nn : 0 ≤ W + F := by rw [← hB'_eq]; exact sq_nonneg _
    have h2WF_nn : 0 ≤ 2 * W + F := by linarith
    have hrt_le : Real.sqrt (F ^ 2 + 4 * G ^ 2) ≤ 2 * W + F := by
      rw [Real.sqrt_le_left h2WF_nn]
      nlinarith
    have hEstar_sq : E_star ^ 2 ≤ W := by
      dsimp only [E_star]
      have hnum_nn : 0 ≤ (Real.sqrt (F ^ 2 + 4 * G ^ 2) - F) / 2 := by
        have hF_le : F ≤ Real.sqrt (F ^ 2 + 4 * G ^ 2) := by
          calc F ≤ |F| := le_abs_self F
            _ = Real.sqrt (F ^ 2) := (Real.sqrt_sq_eq_abs F).symm
            _ ≤ Real.sqrt (F ^ 2 + 4 * G ^ 2) := Real.sqrt_le_sqrt (by linarith [sq_nonneg G])
        linarith
      rw [Real.sq_sqrt hnum_nn]
      linarith
    rw [div_le_iff₀ hγ_pos]
    have hsq : E_star ^ 2 ≤ (wEff P E B p * γ) ^ 2 := by
      rw [mul_pow, wEff_sq]; dsimp only [W] at hEstar_sq; linarith
    exact le_of_sq_le_sq hsq (mul_nonneg (wEff_nonneg P E B p) hγ_pos.le)
  refine ⟨hfloor, ?_, ?_⟩
  · -- Part (4a)(ii): β² ħω_c ≤ γ β (‖E‖ / E_*) E_burn when E_* > 0 and γ̇ ≥ 0
    intro t₁ t₂ E B x p hlt hsol t ht γdot hderiv hγnn F G E_star hEstar
    have hfl := hfloor (E (x t) t) (B (x t) t) (p t)
    have hw_pos : 0 < wEff P (E (x t) t) (B (x t) t) (p t) :=
      lt_of_lt_of_le (div_pos hEstar (lorentzGamma_pos P (p t))) hfl
    obtain ⟨γd, hd, heq1, heq2⟩ := theorem_2_part1_gamma_cancellation_proof P hsol t ht
    have huniq := (uniqueDiffOn_Icc hlt t ht).eq_deriv _ hderiv hd
    rw [← huniq] at heq2
    have hcoeff : 0 ≤ P.E_burn * (P.m * P.c / |P.q|) := by
      have := P.E_burn_pos; have := P.hm; have := P.hc; have := P.q_abs_pos; positivity
    have hcs : P.sgn_q * inner ℝ (E (x t) t) (betaVec P (p t)) ≤ ‖E (x t) t‖ * betaMag P (p t) := by
      calc P.sgn_q * inner ℝ (E (x t) t) (betaVec P (p t))
          ≤ |P.sgn_q * inner ℝ (E (x t) t) (betaVec P (p t))| := le_abs_self _
        _ = |inner ℝ (E (x t) t) (betaVec P (p t))| := by rw [abs_mul, P.abs_sgn_q, one_mul]
        _ ≤ ‖E (x t) t‖ * ‖betaVec P (p t)‖ := abs_real_inner_le_norm _ _
        _ = ‖E (x t) t‖ * betaMag P (p t) := rfl
    have hbd : wEff P (E (x t) t) (B (x t) t) (p t) * ((betaMag P (p t)) ^ 2 *
          hbarOmegaC P (E (x t) t) (B (x t) t) (p t)) ≤
        P.E_burn * (‖E (x t) t‖ * betaMag P (p t)) := by
      have hEb := P.E_burn_pos
      nlinarith [mul_le_mul_of_nonneg_left hcs hEb.le]
    have hdiv := (le_div_iff₀' hw_pos).mpr hbd
    calc (betaMag P (p t)) ^ 2 * hbarOmegaC P (E (x t) t) (B (x t) t) (p t)
        ≤ P.E_burn * (‖E (x t) t‖ * betaMag P (p t)) / wEff P (E (x t) t) (B (x t) t) (p t) := hdiv
      _ ≤ P.E_burn * (‖E (x t) t‖ * betaMag P (p t)) / (E_star / lorentzGamma P (p t)) := by
          refine div_le_div_of_nonneg_left ?_ (div_pos hEstar (lorentzGamma_pos P (p t))) hfl
          exact mul_nonneg P.E_burn_pos.le (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      _ = lorentzGamma P (p t) * betaMag P (p t) * (‖E (x t) t‖ / E_star) * P.E_burn := by
          have hγne := (lorentzGamma_pos P (p t)).ne'
          field_simp [hEstar.ne', hγne]
  · -- Part (4b): Three escape alternatives = exact contrapositive of Theorem 2(2)!
    intro t₁ t₂ β₀ E B x p hlt hsol hβ0 hβ1 Γ₀
    constructor
    · -- Instantaneous contrapositive
      intro t ht γdot hderiv hw hβ hgt
      by_contra hnone
      push Not at hnone
      obtain ⟨⟨hEB, hElt⟩, h2, hγnn⟩ := hnone
      have hEle : ‖E (x t) t‖ ≤ β₀ * P.c * ‖B (x t) t‖ := by
        by_contra hlt_e; push Not at hlt_e
        exact not_le_of_gt hElt (h2 hEB hlt_e)
      obtain ⟨γd, hd, heq1, heq2⟩ := theorem_2_part1_gamma_cancellation_proof P hsol t ht
      have huniq := (uniqueDiffOn_Icc hlt t ht).eq_deriv _ hderiv hd
      rw [← huniq] at heq2
      have hinner := ideal_mhd_inner_le P hβ0 hβ1 (E (x t) t) (B (x t) t) (p t) hEB hEle
      have hsgn : P.sgn_q * inner ℝ (E (x t) t) (betaVec P (p t)) ≤
          Γ₀ * β₀ * wEff P (E (x t) t) (B (x t) t) (p t) := by
        calc P.sgn_q * inner ℝ (E (x t) t) (betaVec P (p t))
            ≤ |P.sgn_q * inner ℝ (E (x t) t) (betaVec P (p t))| := le_abs_self _
          _ = |inner ℝ (E (x t) t) (betaVec P (p t))| := by rw [abs_mul, P.abs_sgn_q, one_mul]
          _ ≤ Γ₀ * β₀ * wEff P (E (x t) t) (B (x t) t) (p t) := hinner
      have hcoeff : 0 ≤ P.E_burn * (P.m * P.c / |P.q|) := by
        have := P.E_burn_pos; have := P.hm; have := P.hc; have := P.q_abs_pos; positivity
      have hEb := P.E_burn_pos
      have hle : wEff P (E (x t) t) (B (x t) t) (p t) * (betaMag P (p t)) ^ 2 *
            hbarOmegaC P (E (x t) t) (B (x t) t) (p t) ≤
          P.E_burn * Γ₀ * β₀ * wEff P (E (x t) t) (B (x t) t) (p t) := by nlinarith
      nlinarith
    · -- Interval contrapositive directly from Theorem 2(2)(b)!
      intro _hint_pos hint_gt
      by_contra hnone
      push Not at hnone
      obtain ⟨h1, h2, hgain⟩ := hnone
      have hmhd : ∀ t ∈ Set.Icc t₁ t₂, inner ℝ (E (x t) t) (B (x t) t) = 0 ∧
          ‖E (x t) t‖ ≤ β₀ * P.c * ‖B (x t) t‖ := fun t ht =>
        ⟨(h1 t ht).1, by
          by_contra hlt_e; push Not at hlt_e
          exact not_le_of_gt (h1 t ht).2 (h2 t ht (h1 t ht).1 hlt_e)⟩
      have h2b := ((theorem_2_part2_ideal_mhd_proof P).1 hlt hsol hβ0 hβ1 hmhd).2 hgain
      linarith

end RadiationReaction
