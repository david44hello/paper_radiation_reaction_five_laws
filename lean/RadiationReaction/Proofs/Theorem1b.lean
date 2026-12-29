-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import RadiationReaction.Defs
public import RadiationReaction.Witnesses
public import RadiationReaction.Proofs.LemmaBallCurv
public import RadiationReaction.Proofs.Kinematics
public import RadiationReaction.Proofs.Theorem2

open scoped ContDiff RealInnerProductSpace
open Filter Topology

@[expose] public section

namespace RadiationReaction

/-!
# Proof of Theorem 1(b): Model 2 Exact Non-Asymptotic Full-LL Ceiling in Static Uniform Fields
-/

/-- Scaling inequality for `Phi`: for `s ≥ 1` and `x ≥ 1`, `s^4 * Phi x ≤ Phi (s * x)`. -/
theorem Phi_scale_ge {s x : ℝ} (hs : 1 ≤ s) (hx : 1 ≤ x) :
    s ^ 4 * Phi x ≤ Phi (s * x) := by
  unfold Phi
  have hs0 : 0 ≤ s := by linarith
  have hx0 : 0 ≤ x := by linarith
  have h1 : s ^ 2 * (x ^ 2 - 1) ≤ (s * x) ^ 2 - 1 := by
    have : (s * x) ^ 2 - 1 - s ^ 2 * (x ^ 2 - 1) = s ^ 2 - 1 := by ring
    nlinarith
  have h2 : (s ^ 2 * (x ^ 2 - 1)) ^ ((3 : ℝ) / 2) ≤ ((s * x) ^ 2 - 1) ^ ((3 : ℝ) / 2) :=
    Real.rpow_le_rpow (mul_nonneg (sq_nonneg s) (by nlinarith)) h1 (by norm_num)
  have h3 : (s ^ 2 * (x ^ 2 - 1)) ^ ((3 : ℝ) / 2) = s ^ 3 * (x ^ 2 - 1) ^ ((3 : ℝ) / 2) := by
    rw [Real.mul_rpow (sq_nonneg s) (by nlinarith)]
    congr 1
    rw [← Real.rpow_natCast s 2, ← Real.rpow_mul hs0]
    norm_num
  rw [h3] at h2
  have hmul := mul_le_mul_of_nonneg_left h2 (mul_nonneg hs0 hx0)
  linarith [show s * x * (s ^ 3 * (x ^ 2 - 1) ^ ((3 : ℝ) / 2)) = s ^ 4 * (x * (x ^ 2 - 1) ^ ((3 : ℝ) / 2)) by ring]

/-- Static uniform Model 2 transverse-force projection identity onto `bhat^⊥`:
for `β > 0`, `p'_perp = q • w_perp + τ₀ (q^2/(mc)) • ((c B_∥) • (w_perp × bhat) + (β E_∥) • w_perp + γ⁻² E_∥ • (bhat × cB))`. -/
theorem model2_static_perp_proj (P : PhysParams) (E_c B_c p : Vec3) (hβ : 0 < betaMag P p) :
    let bhat := (betaMag P p)⁻¹ • betaVec P p
    let w_perp := E_c - (inner ℝ E_c bhat) • bhat + cross3 (betaVec P p) (P.c • B_c)
    let p' := P.q • lorentzField P E_c B_c p + F_LL_quad P E_c B_c p
    let E_par := inner ℝ E_c bhat
    let B_par := inner ℝ B_c bhat
    p' - (inner ℝ p' bhat) • bhat =
      P.q • w_perp +
      (P.τ₀ * (P.q ^ 2 / (P.m * P.c))) •
        ((P.c * B_par) • cross3 w_perp bhat +
          (betaMag P p * E_par) • w_perp +
          ((lorentzGamma P p)⁻¹ ^ 2 * E_par) • cross3 bhat (P.c • B_c)) := by
  intro bhat w_perp p' E_par B_par
  set β := betaMag P p
  set b := P.c • B_c
  set proj : Vec3 → Vec3 := fun v => v - (inner ℝ v bhat) • bhat
  have hβne : β ≠ 0 := hβ.ne'
  have hβ_eq : betaVec P p = β • bhat := by
    dsimp only [bhat, β]; rw [smul_smul, mul_inv_cancel₀ hβne, one_smul]
  have hbhat_norm : ‖bhat‖ = 1 := by
    dsimp only [bhat, β]; rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hβ)]
    change (betaMag P p)⁻¹ * betaMag P p = 1
    exact inv_mul_cancel₀ hβne
  have hbhat_sq : inner ℝ bhat bhat = 1 := by
    rw [real_inner_self_eq_norm_sq, hbhat_norm, one_pow]
  have hproj_add : ∀ u v : Vec3, proj (u + v) = proj u + proj v := fun u v => by
    dsimp only [proj]; rw [inner_add_left, add_smul]; abel
  have hproj_sub : ∀ u v : Vec3, proj (u - v) = proj u - proj v := fun u v => by
    dsimp only [proj]; rw [inner_sub_left, sub_smul]; abel
  have hproj_smul : ∀ (a : ℝ) (u : Vec3), proj (a • u) = a • proj u := fun a u => by
    dsimp only [proj]; rw [real_inner_smul_left, smul_sub, ← smul_smul]
  have hproj_bhat : proj bhat = 0 := by
    dsimp only [proj]; rw [hbhat_sq, one_smul, sub_self]
  have hproj_of_orth : ∀ u : Vec3, inner ℝ u bhat = 0 → proj u = u := fun u hu => by
    dsimp only [proj]; rw [hu, zero_smul, sub_zero]
  have hproj_cross_orth : ∀ u v : Vec3, inner ℝ u bhat = 0 → inner ℝ v bhat = 0 →
      proj (cross3 u v) = 0 := fun u v hu hv => by
    have h1 : cross3 (cross3 u v) bhat = 0 := by
      rw [cross3_cross3_left, hu, hv, zero_smul, zero_smul, sub_self]
    have h2 : cross3 (cross3 (cross3 u v) bhat) bhat = -proj (cross3 u v) := by
      rw [cross3_cross3_left, hbhat_sq, one_smul]; dsimp only [proj]; abel
    rw [h1, cross3_zero_left] at h2
    exact neg_eq_zero.mp h2.symm
  have hEperp_orth : inner ℝ (proj E_c) bhat = 0 := by
    dsimp only [proj]; rw [inner_sub_left, real_inner_smul_left, hbhat_sq, mul_one, sub_self]
  have hbperp_orth : inner ℝ (proj b) bhat = 0 := by
    dsimp only [proj]; rw [inner_sub_left, real_inner_smul_left, real_inner_smul_left, hbhat_sq, mul_one, sub_self]
  have hw_eq : w_perp = proj E_c + β • cross3 bhat b := by
    dsimp only [w_perp, proj, b]; rw [hβ_eq, cross3_smul_left]
  have hw_orth : inner ℝ w_perp bhat = 0 := by
    rw [hw_eq, inner_add_left, hEperp_orth, real_inner_smul_left, inner_cross3_left_self, mul_zero, add_zero]
  have hFL_eq : lorentzField P E_c B_c p = E_par • bhat + w_perp := by
    unfold lorentzField; dsimp only [w_perp, E_par, b]; abel
  have hproj_FL : proj (lorentzField P E_c B_c p) = w_perp := by
    rw [hFL_eq, hproj_add, hproj_smul, hproj_bhat, smul_zero, zero_add, hproj_of_orth _ hw_orth]
  have hb_split : b = (P.c * B_par) • bhat + proj b := by
    have hbp : inner ℝ b bhat = P.c * B_par := by
      dsimp only [b, B_par]; rw [real_inner_smul_left]
    dsimp only [proj]; rw [hbp]; abel
  have hproj_FLxb : proj (cross3 (lorentzField P E_c B_c p) b) =
      E_par • cross3 bhat b + (P.c * B_par) • cross3 w_perp bhat := by
    rw [hFL_eq, cross3_add_left, cross3_smul_left, hproj_add, hproj_smul,
        hproj_of_orth _ (inner_cross3_left_self bhat b)]
    conv_lhs => rhs; rw [hb_split, cross3_add_right, cross3_smul_right, hproj_add, hproj_smul]
    rw [hproj_of_orth _ (inner_cross3_right_self w_perp bhat),
        hproj_cross_orth _ _ hw_orth hbperp_orth, add_zero]
  have hproj_FLL : proj (F_LL_quad P E_c B_c p) =
      (P.τ₀ * (P.q ^ 2 / (P.m * P.c))) •
        ((P.c * B_par) • cross3 w_perp bhat +
          (β * E_par) • w_perp +
          ((lorentzGamma P p)⁻¹ ^ 2 * E_par) • cross3 bhat b) := by
    unfold F_LL_quad
    rw [hproj_smul, hproj_sub, hproj_add, hproj_smul, hproj_smul, hβ_eq, hproj_smul,
        hproj_bhat, smul_zero, smul_zero, sub_zero, hproj_FLxb]
    congr 1
    have hEβ : inner ℝ E_c (β • bhat) = β * E_par := by
      rw [real_inner_smul_right]
    have hEperp_sub : proj E_c = w_perp - β • cross3 bhat b := by rw [hw_eq]; abel
    have hβ2_eq : 1 - β ^ 2 = (lorentzGamma P p)⁻¹ ^ 2 := by
      dsimp only [β]; linarith [betaMag_sq P p]
    rw [hEβ, hEperp_sub, smul_sub, smul_smul, ← hβ2_eq]
    module
  change proj p' = _
  dsimp only [p']
  rw [hproj_add, hproj_smul, hproj_FL, hproj_FLL]

/-- Continuity of `t ↦ cross3 (f t) c` on `s`. -/
private theorem continuousOn_cross3_const_right {f : ℝ → Vec3} {s : Set ℝ}
    (hf : ContinuousOn f s) (c : Vec3) :
    ContinuousOn (fun t => cross3 (f t) c) s := by
  have hc0 := (EuclideanSpace.proj (0 : Fin 3)).continuous.comp_continuousOn hf
  have hc1 := (EuclideanSpace.proj (1 : Fin 3)).continuous.comp_continuousOn hf
  have hc2 := (EuclideanSpace.proj (2 : Fin 3)).continuous.comp_continuousOn hf
  have heq : (fun t => cross3 (f t) c) =
      fun t => ((f t) 1 * c 2 - (f t) 2 * c 1) • eX +
               ((f t) 2 * c 0 - (f t) 0 * c 2) • eY +
               ((f t) 0 * c 1 - (f t) 1 * c 0) • eZ := by
    ext t i; fin_cases i <;> simp [cross3, eX, eY, eZ, PiLp.toLp_apply]
  rw [heq]
  exact ((((hc1.mul continuousOn_const).sub (hc2.mul continuousOn_const)).smul continuousOn_const).add
    (((hc2.mul continuousOn_const).sub (hc0.mul continuousOn_const)).smul continuousOn_const)).add
    (((hc0.mul continuousOn_const).sub (hc1.mul continuousOn_const)).smul continuousOn_const)

/-- Part (1) of Theorem 1(b): Schott energy equivalence bounds. -/
private theorem theorem_1b_part1 (P : PhysParams) {E₀ : ℝ} (hE₀ : 0 ≤ E₀)
    {E_c : Vec3} (hEc : ‖E_c‖ ≤ E₀) (qvec : Vec3) :
    (1 - eps_E P E₀) * lorentzGamma P qvec ≤ schottGamma P E_c qvec ∧
    schottGamma P E_c qvec ≤ (1 + eps_E P E₀) * lorentzGamma P qvec := by
  have hu_le : ‖uVec P qvec‖ ≤ lorentzGamma P qvec := by
    rw [norm_uVec_eq]
    exact mul_le_of_le_one_right (lorentzGamma_pos P qvec).le (le_of_lt (betaMag_lt_one P qvec))
  have hcs : |inner ℝ E_c (uVec P qvec)| ≤ E₀ * lorentzGamma P qvec :=
    (abs_real_inner_le_norm _ _).trans
      (mul_le_mul hEc hu_le (norm_nonneg _) hE₀)
  have hbd : |P.τ₀ * (P.q / (P.m * P.c)) * inner ℝ E_c (uVec P qvec)| ≤
      eps_E P E₀ * lorentzGamma P qvec := by
    rw [abs_mul, abs_mul, abs_div, abs_of_pos P.τ₀_pos, abs_of_pos (mul_pos P.hm P.hc)]
    unfold eps_E
    have hc : 0 ≤ P.τ₀ * (|P.q| / (P.m * P.c)) := by
      have := P.τ₀_pos; have := P.q_abs_pos; have := P.hm; have := P.hc; positivity
    have := mul_le_mul_of_nonneg_left hcs hc
    linarith [show P.τ₀ * (|P.q| / (P.m * P.c)) * (E₀ * lorentzGamma P qvec) =
      P.τ₀ * |P.q| * E₀ / (P.m * P.c) * lorentzGamma P qvec by ring]
  unfold schottGamma
  have h1 := (abs_le.mp hbd).1
  have h2 := (abs_le.mp hbd).2
  constructor <;> linarith

/-- Part (2) of Theorem 1(b): Pure magnetic (`E₀ = 0`) monotonicity. -/
private theorem theorem_1b_part2 (P : PhysParams) {E₀ t₀ t₁ : ℝ}
    {E_c B_c : Vec3} (hEc : ‖E_c‖ ≤ E₀)
    {Ω : Set Vec3} {x p : ℝ → Vec3}
    (hsol : IsModel2Solution P Ω (fun _ _ => E_c) (fun _ _ => B_c) t₀ t₁ x p)
    (hEzero : E₀ = 0) :
    ∀ t ∈ Set.Icc t₀ t₁, lorentzGamma P (p t) ≤ lorentzGamma P (p t₀) := by
  have hp_cont : ContinuousOn p (Set.Icc t₀ t₁) := fun t ht => (hsol.hp_deriv t ht).continuousWithinAt
  have hγ_cont : ContinuousOn (fun t => lorentzGamma P (p t)) (Set.Icc t₀ t₁) := by
    have h1 : ContinuousOn (fun t => ‖uVec P (p t)‖) (Set.Icc t₀ t₁) :=
      continuous_norm.comp_continuousOn (hp_cont.const_smul (1 / (P.m * P.c)))
    exact Continuous.comp_continuousOn Real.continuous_sqrt (continuousOn_const.add (h1.pow 2))
  have hEc0 : E_c = 0 := norm_eq_zero.mp (le_antisymm (hEzero ▸ hEc) (norm_nonneg _))
  have hanti : AntitoneOn (fun t => lorentzGamma P (p t)) (Set.Icc t₀ t₁) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc t₀ t₁) hγ_cont ?_ ?_
    · intro t ht
      have ht_ioo : t ∈ Set.Ioo t₀ t₁ := by rwa [interior_Icc] at ht
      have hd := model2_schottGamma_deriv P hsol (interior_subset ht)
      have hcongr : (fun τ => schottGamma P E_c (p τ)) = (fun τ => lorentzGamma P (p τ)) := by
        ext τ; unfold schottGamma; rw [hEc0, inner_zero_left, mul_zero, sub_zero]
      rw [hcongr] at hd
      exact (hd.hasDerivAt (Icc_mem_nhds ht_ioo.1 ht_ioo.2)).differentiableAt.differentiableWithinAt
    · intro t ht
      have ht_ioo : t ∈ Set.Ioo t₀ t₁ := by rwa [interior_Icc] at ht
      have hd := model2_schottGamma_deriv P hsol (interior_subset ht)
      have hcongr : (fun τ => schottGamma P E_c (p τ)) = (fun τ => lorentzGamma P (p τ)) := by
        ext τ; unfold schottGamma; rw [hEc0, inner_zero_left, mul_zero, sub_zero]
      rw [hcongr] at hd
      rw [(hd.hasDerivAt (Icc_mem_nhds ht_ioo.1 ht_ioo.2)).deriv]
      rw [hEc0, inner_zero_left, inner_zero_left]
      simp only [mul_zero, zero_mul, sub_zero, zero_add, zero_sub]
      have hτ := P.τ₀_pos; have hw := wEffSq_nonneg P 0 B_c (p t)
      have : 0 ≤ P.τ₀ * (P.q / (P.m * P.c)) ^ 2 * lorentzGamma P (p t) ^ 2 * wEffSq P 0 B_c (p t) := by positivity
      linarith
  intro t ht
  exact hanti ⟨le_rfl, hsol.ht⟩ ht ht.1

/-- Pointwise curvature and Schott-derivative inequalities for Part (3) of Theorem 1(b). -/
private theorem theorem_1b_part3_pointwise
    (P : PhysParams) {R E₀ B₀ : ℝ} (hR : 0 < R) (hE₀ : 0 ≤ E₀) (hB₀ : 0 ≤ B₀)
    (hepsE : eps_E P E₀ < 1) (hEpos : 0 < E₀)
    {E_c B_c p_val : Vec3} (hEc : ‖E_c‖ ≤ E₀) (hBc : ‖B_c‖ ≤ B₀)
    {γ_star : ℝ} (hγstar_gt1 : 1 < γ_star) (hγ_ge : γ_star ≤ lorentzGamma P p_val)
    (hη_pos : 0 < 1 - (eps_E P E₀ * |P.q| * P.c * B₀ /
      (γ_star ^ 3 * P.m * P.c ^ 2 * (1 - γ_star⁻¹ ^ 2))) * R) :
    let A := 1 + eps_E P E₀ + eps_B P B₀
    let E_eff := (|P.q| * E₀ / (P.m * P.c ^ 2)) * (1 + (eps_E P E₀) ^ 2 + (eps_B P B₀) ^ 2)
    let κ_D : ℝ → ℝ := fun γ =>
      eps_E P E₀ * |P.q| * P.c * B₀ / (γ ^ 3 * P.m * P.c ^ 2 * (1 - γ⁻¹ ^ 2))
    let Λ_eff : ℝ → ℝ := fun γ =>
      2 * P.r_q * (1 - eps_E P E₀) * (1 - κ_D γ * R) ^ 2 * Phi γ / (3 * A ^ 2 * E_eff * R ^ 2)
    let η_star := 1 - κ_D γ_star * R
    let p'_val := P.q • lorentzField P E_c B_c p_val + F_LL_quad P E_c B_c p_val
    let u_val := ‖p_val‖⁻¹ • p_val
    let u'_val := ‖p_val‖⁻¹ • (p'_val - (inner ℝ p'_val u_val) • u_val)
    let κ_val := ‖u'_val‖ / ‖vVec P p_val‖
    let a := P.q / (P.m * P.c)
    let b := P.c • B_c
    let h := inner ℝ E_c (betaVec P p_val)
    let W := wEffSq P E_c B_c p_val
    a * h - P.τ₀ * a ^ 2 * (1 - P.τ₀ * a * h) * (lorentzGamma P p_val) ^ 2 * W -
        P.τ₀ ^ 2 * a ^ 3 * (h * (‖E_c‖ ^ 2 - ‖b‖ ^ 2) + inner ℝ E_c b * inner ℝ (betaVec P p_val) b) ≤
      E_eff * ‖vVec P p_val‖ -
        (Λ_eff γ_star * E_eff * R ^ 2 / η_star ^ 2) * (max (κ_val - κ_D γ_star) 0) ^ 2 * ‖vVec P p_val‖ := by
  intro A E_eff κ_D Λ_eff η_star p'_val u_val u'_val κ_val a b h W
  have h1me_pos : 0 < 1 - eps_E P E₀ := by linarith
  have hepsE_nn : 0 ≤ eps_E P E₀ := P.eps_E_nonneg hE₀
  have hepsB_nn : 0 ≤ eps_B P B₀ := P.eps_B_nonneg hB₀
  have hA_pos : 0 < A := by dsimp only [A]; linarith
  have hE_eff_pos : 0 < E_eff := by
    dsimp only [E_eff]; have := P.q_abs_pos; have := P.hm; have := P.hc; positivity
  have hβ : 0 < betaMag P p_val := (betaMag_pos_iff P p_val).mpr (lt_of_lt_of_le hγstar_gt1 hγ_ge)
  set β := betaVec P p_val
  let bhat := (betaMag P p_val)⁻¹ • β
  let w_perp := E_c - (inner ℝ E_c bhat) • bhat + cross3 β b
  -- Step 3 bound: max (κ_val - κ_D γ_star) 0 ≤ (|q| A / (γ m c² β²)) ‖w_perp‖
  have hκ_le : max (κ_val - κ_D γ_star) 0 ≤
      (|P.q| * A / (lorentzGamma P p_val * P.m * P.c ^ 2 * (betaMag P p_val) ^ 2)) * ‖w_perp‖ := by
    have hpnz : p_val ≠ 0 := (p_ne_zero_iff P p_val).mpr hβ
    have hu_eq : u_val = bhat := unit_p_eq_unit_beta P p_val hpnz
    have hproj := model2_static_perp_proj P E_c B_c p_val hβ
    have hbhat_norm : ‖bhat‖ = 1 := by
      dsimp only [bhat, β]; rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hβ)]
      change (betaMag P p_val)⁻¹ * betaMag P p_val = 1
      exact inv_mul_cancel₀ hβ.ne'
    have hEpar_le : |inner ℝ E_c bhat| ≤ E₀ := by
      calc |inner ℝ E_c bhat| ≤ ‖E_c‖ * ‖bhat‖ := abs_real_inner_le_norm _ _
        _ = ‖E_c‖ := by rw [hbhat_norm, mul_one]
        _ ≤ E₀ := hEc
    have hBpar_le : |inner ℝ B_c bhat| ≤ B₀ := by
      calc |inner ℝ B_c bhat| ≤ ‖B_c‖ * ‖bhat‖ := abs_real_inner_le_norm _ _
        _ = ‖B_c‖ := by rw [hbhat_norm, mul_one]
        _ ≤ B₀ := hBc
    have hnorm_proj : ‖p'_val - (inner ℝ p'_val u_val) • u_val‖ ≤
        |P.q| * (A * ‖w_perp‖ + eps_E P E₀ * (lorentzGamma P p_val)⁻¹ ^ 2 * P.c * B₀) := by
      rw [hu_eq]
      dsimp only [p'_val]
      rw [hproj]
      have ht1 : ‖P.q • w_perp‖ = |P.q| * ‖w_perp‖ := by rw [norm_smul, Real.norm_eq_abs]
      have hcoeff_nn : 0 ≤ P.τ₀ * (P.q ^ 2 / (P.m * P.c)) := by
        have := P.τ₀_pos; have := P.hm; have := P.hc; positivity
      have ht2 : ‖(P.c * inner ℝ B_c bhat) • cross3 w_perp bhat‖ ≤ P.c * B₀ * ‖w_perp‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos P.hc]
        calc P.c * |inner ℝ B_c bhat| * ‖cross3 w_perp bhat‖
            ≤ P.c * B₀ * (‖w_perp‖ * ‖bhat‖) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hBpar_le P.hc.le) (norm_cross3_le _ _)
                (norm_nonneg _) (mul_nonneg P.hc.le hB₀)
          _ = P.c * B₀ * ‖w_perp‖ := by rw [hbhat_norm, mul_one]
      have ht3 : ‖(betaMag P p_val * inner ℝ E_c bhat) • w_perp‖ ≤ E₀ * ‖w_perp‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos hβ]
        have h1 : betaMag P p_val * |inner ℝ E_c bhat| ≤ 1 * E₀ :=
          mul_le_mul (le_of_lt (betaMag_lt_one P p_val)) hEpar_le (abs_nonneg _) zero_le_one
        nlinarith [norm_nonneg w_perp]
      have ht4 : ‖((lorentzGamma P p_val)⁻¹ ^ 2 * inner ℝ E_c bhat) • cross3 bhat (P.c • B_c)‖ ≤
          (lorentzGamma P p_val)⁻¹ ^ 2 * E₀ * (P.c * B₀) := by
        rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _)]
        have hc1 : ‖cross3 bhat (P.c • B_c)‖ ≤ P.c * B₀ := by
          calc ‖cross3 bhat (P.c • B_c)‖ ≤ ‖bhat‖ * ‖P.c • B_c‖ := norm_cross3_le _ _
            _ = P.c * ‖B_c‖ := by rw [hbhat_norm, one_mul, norm_smul, Real.norm_eq_abs, abs_of_pos P.hc]
            _ ≤ P.c * B₀ := mul_le_mul_of_nonneg_left hBc P.hc.le
        exact mul_le_mul (mul_le_mul_of_nonneg_left hEpar_le (sq_nonneg _)) hc1 (norm_nonneg _) (by positivity)
      set rest : Vec3 :=
        (P.c * inner ℝ B_c bhat) • cross3 w_perp bhat +
          (betaMag P p_val * inner ℝ E_c bhat) • w_perp +
          ((lorentzGamma P p_val)⁻¹ ^ 2 * inner ℝ E_c bhat) • cross3 bhat (P.c • B_c)
      have hrest : ‖rest‖ ≤ P.c * B₀ * ‖w_perp‖ + E₀ * ‖w_perp‖ +
          (lorentzGamma P p_val)⁻¹ ^ 2 * E₀ * (P.c * B₀) :=
        (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ht2 ht3)) ht4)
      have htri : ‖P.q • w_perp + (P.τ₀ * (P.q ^ 2 / (P.m * P.c))) • rest‖ ≤
          |P.q| * ‖w_perp‖ + P.τ₀ * (P.q ^ 2 / (P.m * P.c)) *
            (P.c * B₀ * ‖w_perp‖ + E₀ * ‖w_perp‖ + (lorentzGamma P p_val)⁻¹ ^ 2 * E₀ * (P.c * B₀)) := by
        calc ‖P.q • w_perp + (P.τ₀ * (P.q ^ 2 / (P.m * P.c))) • rest‖
            ≤ ‖P.q • w_perp‖ + ‖(P.τ₀ * (P.q ^ 2 / (P.m * P.c))) • rest‖ := norm_add_le _ _
          _ = |P.q| * ‖w_perp‖ + P.τ₀ * (P.q ^ 2 / (P.m * P.c)) * ‖rest‖ := by
              rw [ht1, norm_smul, Real.norm_eq_abs, abs_of_nonneg hcoeff_nn]
          _ ≤ |P.q| * ‖w_perp‖ + P.τ₀ * (P.q ^ 2 / (P.m * P.c)) *
                (P.c * B₀ * ‖w_perp‖ + E₀ * ‖w_perp‖ + (lorentzGamma P p_val)⁻¹ ^ 2 * E₀ * (P.c * B₀)) :=
              add_le_add le_rfl (mul_le_mul_of_nonneg_left hrest hcoeff_nn)
      have halg : |P.q| * ‖w_perp‖ + P.τ₀ * (P.q ^ 2 / (P.m * P.c)) *
            (P.c * B₀ * ‖w_perp‖ + E₀ * ‖w_perp‖ + (lorentzGamma P p_val)⁻¹ ^ 2 * E₀ * (P.c * B₀)) =
          |P.q| * (A * ‖w_perp‖ + eps_E P E₀ * (lorentzGamma P p_val)⁻¹ ^ 2 * P.c * B₀) := by
        dsimp only [A]; unfold eps_E eps_B
        have hq2 : P.q ^ 2 = |P.q| ^ 2 := (sq_abs P.q).symm
        rw [hq2]; field_simp [P.hm.ne', P.hc.ne']; ring
      linarith
    have hκ_raw : κ_val ≤
        (|P.q| * A / (lorentzGamma P p_val * P.m * P.c ^ 2 * (betaMag P p_val) ^ 2)) * ‖w_perp‖ +
        κ_D (lorentzGamma P p_val) := by
      dsimp only [κ_val, u'_val]
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
          inv_mul_eq_div, div_div, norm_p_eq P p_val, norm_vVec_eq P p_val]
      have hden_pos : 0 < lorentzGamma P p_val * P.m * P.c ^ 2 * (betaMag P p_val) ^ 2 := by
        have := lorentzGamma_pos P p_val; have := P.hm; have := P.hc; positivity
      have hden_eq : lorentzGamma P p_val * P.m * P.c * betaMag P p_val * (P.c * betaMag P p_val) =
          lorentzGamma P p_val * P.m * P.c ^ 2 * (betaMag P p_val) ^ 2 := by ring
      rw [hden_eq]
      have hdiv := div_le_div_of_nonneg_right hnorm_proj hden_pos.le
      have hrhs_eq : |P.q| * (A * ‖w_perp‖ + eps_E P E₀ * (lorentzGamma P p_val)⁻¹ ^ 2 * P.c * B₀) /
            (lorentzGamma P p_val * P.m * P.c ^ 2 * (betaMag P p_val) ^ 2) =
          (|P.q| * A / (lorentzGamma P p_val * P.m * P.c ^ 2 * (betaMag P p_val) ^ 2)) * ‖w_perp‖ +
          κ_D (lorentzGamma P p_val) := by
        dsimp only [κ_D]
        rw [← betaMag_sq P p_val]
        have hγne := (lorentzGamma_pos P p_val).ne'
        have hβne := hβ.ne'
        field_simp [hγne, P.hm.ne', P.hc.ne', hβne]
      linarith
    have hκD_le : κ_D (lorentzGamma P p_val) ≤ κ_D γ_star := by
      dsimp only [κ_D]
      have hγt_gt1 : 1 < lorentzGamma P p_val := lt_of_lt_of_le hγstar_gt1 hγ_ge
      have hnum_nn : 0 ≤ eps_E P E₀ * |P.q| * P.c * B₀ := by
        have := P.q_abs_pos; have := P.hc; positivity
      have hd1 : 0 < γ_star ^ 3 * P.m * P.c ^ 2 * (1 - γ_star⁻¹ ^ 2) := by
        have h1 : 0 < 1 - γ_star⁻¹ ^ 2 := by
          have : γ_star⁻¹ < 1 := inv_lt_one_of_one_lt₀ hγstar_gt1
          nlinarith [inv_nonneg.mpr (by linarith : 0 ≤ γ_star)]
        have := P.hm; have := P.hc; positivity
      have hd_le : γ_star ^ 3 * P.m * P.c ^ 2 * (1 - γ_star⁻¹ ^ 2) ≤
          lorentzGamma P p_val ^ 3 * P.m * P.c ^ 2 * (1 - (lorentzGamma P p_val)⁻¹ ^ 2) := by
        have hsimp1 : ∀ g : ℝ, 0 < g → g ^ 3 * P.m * P.c ^ 2 * (1 - g⁻¹ ^ 2) =
            P.m * P.c ^ 2 * (g * (g ^ 2 - 1)) := fun g hg => by field_simp [hg.ne']
        rw [hsimp1 γ_star (by linarith), hsimp1 (lorentzGamma P p_val) (by linarith)]
        refine mul_le_mul_of_nonneg_left ?_ (by have := P.hm; have := P.hc; positivity)
        exact mul_le_mul hγ_ge (by nlinarith) (by nlinarith) (by linarith)
      exact div_le_div_of_nonneg_left hnum_nn hd1 hd_le
    refine max_le (by linarith) ?_
    have := P.q_abs_pos; have := lorentzGamma_pos P p_val; have := P.hm; have := P.hc; have := norm_nonneg w_perp
    positivity
  have hcs_h : |h| ≤ E₀ * betaMag P p_val :=
    (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hEc (norm_nonneg _))
  have h1mah : 1 - eps_E P E₀ ≤ 1 - P.τ₀ * a * h := by
    have hbd : |P.τ₀ * a * h| ≤ eps_E P E₀ := by
      rw [abs_mul, abs_mul]
      dsimp only [a]; unfold eps_E
      rw [abs_div, abs_of_pos P.τ₀_pos, abs_of_pos (mul_pos P.hm P.hc)]
      have h1 : |h| ≤ E₀ := hcs_h.trans (mul_le_of_le_one_right hE₀ (le_of_lt (betaMag_lt_one P p_val)))
      have hc : 0 ≤ P.τ₀ * (|P.q| / (P.m * P.c)) := by
        have := P.τ₀_pos; have := P.q_abs_pos; have := P.hm; have := P.hc; positivity
      have := mul_le_mul_of_nonneg_left h1 hc
      linarith [show P.τ₀ * (|P.q| / (P.m * P.c)) * E₀ = P.τ₀ * |P.q| * E₀ / (P.m * P.c) by ring]
    linarith [(abs_le.mp hbd).2]
  have hcubic : |h * (‖E_c‖ ^ 2 - ‖b‖ ^ 2) + inner ℝ E_c b * inner ℝ β b| ≤
      betaMag P p_val * E₀ * (E₀ ^ 2 + P.c ^ 2 * B₀ ^ 2) := by
    have hvec : h * (‖E_c‖ ^ 2 - ‖b‖ ^ 2) + inner ℝ E_c b * inner ℝ β b =
        inner ℝ E_c (h • E_c + cross3 (cross3 β b) b) := by
      rw [inner_add_right, real_inner_smul_right E_c E_c h, real_inner_self_eq_norm_sq,
          cross3_cross3_left, inner_sub_right, real_inner_smul_right E_c b,
          real_inner_smul_right E_c β, real_inner_self_eq_norm_sq]
      dsimp only [h]; ring
    rw [hvec]
    have hnorm_sum : ‖h • E_c + cross3 (cross3 β b) b‖ ≤
        betaMag P p_val * (E₀ ^ 2 + P.c ^ 2 * B₀ ^ 2) := by
      have hb_le : ‖b‖ ≤ P.c * B₀ := by
        dsimp only [b]; rw [norm_smul, Real.norm_eq_abs, abs_of_pos P.hc]
        exact mul_le_mul_of_nonneg_left hBc P.hc.le
      have h1 : ‖h • E_c‖ ≤ betaMag P p_val * E₀ ^ 2 := by
        rw [norm_smul, Real.norm_eq_abs]
        calc |h| * ‖E_c‖ ≤ (E₀ * betaMag P p_val) * E₀ :=
              mul_le_mul hcs_h hEc (norm_nonneg _) (mul_nonneg hE₀ (norm_nonneg _))
          _ = betaMag P p_val * E₀ ^ 2 := by ring
      have h2 : ‖cross3 (cross3 β b) b‖ ≤ betaMag P p_val * (P.c ^ 2 * B₀ ^ 2) := by
        calc ‖cross3 (cross3 β b) b‖ ≤ ‖cross3 β b‖ * ‖b‖ := norm_cross3_le _ _
          _ ≤ (‖β‖ * ‖b‖) * ‖b‖ := mul_le_mul_of_nonneg_right (norm_cross3_le _ _) (norm_nonneg _)
          _ = betaMag P p_val * ‖b‖ ^ 2 := by change ‖β‖ * ‖b‖ * ‖b‖ = ‖β‖ * ‖b‖ ^ 2; ring
          _ ≤ betaMag P p_val * (P.c * B₀) ^ 2 :=
              mul_le_mul_of_nonneg_left
                (sq_le_sq' (by linarith [norm_nonneg b, mul_nonneg P.hc.le hB₀]) hb_le) hβ.le
          _ = betaMag P p_val * (P.c ^ 2 * B₀ ^ 2) := by ring
      linarith [norm_add_le (h • E_c) (cross3 (cross3 β b) b)]
    calc |inner ℝ E_c (h • E_c + cross3 (cross3 β b) b)|
        ≤ ‖E_c‖ * ‖h • E_c + cross3 (cross3 β b) b‖ := abs_real_inner_le_norm _ _
      _ ≤ E₀ * (betaMag P p_val * (E₀ ^ 2 + P.c ^ 2 * B₀ ^ 2)) :=
          mul_le_mul hEc hnorm_sum (norm_nonneg _) hE₀
      _ = betaMag P p_val * E₀ * (E₀ ^ 2 + P.c ^ 2 * B₀ ^ 2) := by ring
  have ha_abs : |a| = |P.q| / (P.m * P.c) := by
    dsimp only [a]; rw [abs_div, abs_of_pos (mul_pos P.hm P.hc)]
  have hlin_cub : a * h - P.τ₀ ^ 2 * a ^ 3 * (h * (‖E_c‖ ^ 2 - ‖b‖ ^ 2) + inner ℝ E_c b * inner ℝ β b) ≤
      E_eff * ‖vVec P p_val‖ := by
    have h1 : a * h ≤ |a| * (E₀ * betaMag P p_val) := by
      calc a * h ≤ |a * h| := le_abs_self _
        _ = |a| * |h| := abs_mul _ _
        _ ≤ |a| * (E₀ * betaMag P p_val) := mul_le_mul_of_nonneg_left hcs_h (abs_nonneg _)
    have h2 : -(P.τ₀ ^ 2 * a ^ 3 * (h * (‖E_c‖ ^ 2 - ‖b‖ ^ 2) + inner ℝ E_c b * inner ℝ β b)) ≤
        P.τ₀ ^ 2 * |a| ^ 3 * (betaMag P p_val * E₀ * (E₀ ^ 2 + P.c ^ 2 * B₀ ^ 2)) := by
      have hneg := neg_le_abs (P.τ₀ ^ 2 * a ^ 3 * (h * (‖E_c‖ ^ 2 - ‖b‖ ^ 2) + inner ℝ E_c b * inner ℝ β b))
      rw [abs_mul, abs_mul, abs_pow, abs_pow, abs_of_pos P.τ₀_pos] at hneg
      exact hneg.trans (mul_le_mul_of_nonneg_left hcubic (by positivity))
    have hsum_eq : |a| * (E₀ * betaMag P p_val) +
          P.τ₀ ^ 2 * |a| ^ 3 * (betaMag P p_val * E₀ * (E₀ ^ 2 + P.c ^ 2 * B₀ ^ 2)) =
        E_eff * ‖vVec P p_val‖ := by
      rw [ha_abs, norm_vVec_eq]; dsimp only [E_eff]; unfold eps_E eps_B
      field_simp [P.hm.ne', P.hc.ne']; ring
    linarith
  have hW_ge : ‖w_perp‖ ^ 2 ≤ W := wEffSq_ge_wPerp_sq P E_c B_c p_val hβ
  have hκ_sq : (max (κ_val - κ_D γ_star) 0) ^ 2 ≤
      (|P.q| * A / (lorentzGamma P p_val * P.m * P.c ^ 2 * (betaMag P p_val) ^ 2)) ^ 2 * ‖w_perp‖ ^ 2 := by
    have hsq := sq_le_sq' (by linarith [le_max_right (κ_val - κ_D γ_star) 0]) hκ_le
    rwa [mul_pow] at hsq
  have hrad_ge : (Λ_eff γ_star * E_eff * R ^ 2 / η_star ^ 2) * (max (κ_val - κ_D γ_star) 0) ^ 2 * ‖vVec P p_val‖ ≤
      P.τ₀ * a ^ 2 * (1 - P.τ₀ * a * h) * (lorentzGamma P p_val) ^ 2 * W := by
    have hPhi_le : Phi γ_star ≤ Phi (lorentzGamma P p_val) :=
      Phi_strictMonoOn.monotoneOn hγstar_gt1.le (one_le_lorentzGamma P p_val) hγ_ge
    have hcoeff_eq : Λ_eff γ_star * E_eff * R ^ 2 / η_star ^ 2 =
        2 * P.r_q * (1 - eps_E P E₀) * Phi γ_star / (3 * A ^ 2) := by
      have hηne : 1 - κ_D γ_star * R ≠ 0 := hη_pos.ne'
      dsimp only [Λ_eff, η_star]
      field_simp [hηne, hE_eff_pos.ne', hR.ne', hA_pos.ne']
    rw [hcoeff_eq]
    have hstep1 : (2 * P.r_q * (1 - eps_E P E₀) * Phi γ_star / (3 * A ^ 2)) *
          (max (κ_val - κ_D γ_star) 0) ^ 2 * ‖vVec P p_val‖ ≤
        (2 * P.r_q * (1 - eps_E P E₀) * Phi (lorentzGamma P p_val) / (3 * A ^ 2)) *
          ((|P.q| * A / (lorentzGamma P p_val * P.m * P.c ^ 2 * (betaMag P p_val) ^ 2)) ^ 2 * ‖w_perp‖ ^ 2) *
          ‖vVec P p_val‖ := by
      have hc2 : 2 * P.r_q * (1 - eps_E P E₀) * Phi γ_star / (3 * A ^ 2) ≤
          2 * P.r_q * (1 - eps_E P E₀) * Phi (lorentzGamma P p_val) / (3 * A ^ 2) := by
        refine div_le_div_of_nonneg_right ?_ (by positivity)
        have := P.r_q_pos
        exact mul_le_mul_of_nonneg_left hPhi_le (by positivity)
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul hc2 hκ_sq (sq_nonneg _) (by
          have := P.r_q_pos
          have : 0 ≤ Phi (lorentzGamma P p_val) := by
            rw [← Phi_one]; exact Phi_strictMonoOn.monotoneOn le_rfl (one_le_lorentzGamma P p_val) (one_le_lorentzGamma P p_val)
          positivity))
        (norm_nonneg _)
    have hstep2 : (2 * P.r_q * (1 - eps_E P E₀) * Phi (lorentzGamma P p_val) / (3 * A ^ 2)) *
          ((|P.q| * A / (lorentzGamma P p_val * P.m * P.c ^ 2 * (betaMag P p_val) ^ 2)) ^ 2 * ‖w_perp‖ ^ 2) *
          ‖vVec P p_val‖ =
        P.τ₀ * a ^ 2 * (1 - eps_E P E₀) * (lorentzGamma P p_val) ^ 2 * ‖w_perp‖ ^ 2 := by
      rw [Phi_eq_gamma_pow_four_mul_beta_pow_three P p_val, norm_vVec_eq, P.τ₀_eq_two_thirds_r_q_div_c]
      dsimp only [a]
      have hq2 : P.q ^ 2 = |P.q| ^ 2 := (sq_abs P.q).symm
      rw [div_pow P.q, hq2]
      have hγne := (lorentzGamma_pos P p_val).ne'
      field_simp [hA_pos.ne', hγne, P.hm.ne', P.hc.ne', hβ.ne']
    have hstep3 : P.τ₀ * a ^ 2 * (1 - eps_E P E₀) * (lorentzGamma P p_val) ^ 2 * ‖w_perp‖ ^ 2 ≤
        P.τ₀ * a ^ 2 * (1 - P.τ₀ * a * h) * (lorentzGamma P p_val) ^ 2 * W := by
      have hnn : 0 ≤ P.τ₀ * a ^ 2 * (lorentzGamma P p_val) ^ 2 := by
        have := P.τ₀_pos; positivity
      calc P.τ₀ * a ^ 2 * (1 - eps_E P E₀) * (lorentzGamma P p_val) ^ 2 * ‖w_perp‖ ^ 2
          = (P.τ₀ * a ^ 2 * (lorentzGamma P p_val) ^ 2) * ((1 - eps_E P E₀) * ‖w_perp‖ ^ 2) := by ring
        _ ≤ (P.τ₀ * a ^ 2 * (lorentzGamma P p_val) ^ 2) * ((1 - P.τ₀ * a * h) * W) :=
            mul_le_mul_of_nonneg_left (mul_le_mul h1mah hW_ge (sq_nonneg _) (by linarith)) hnn
        _ = P.τ₀ * a ^ 2 * (1 - P.τ₀ * a * h) * (lorentzGamma P p_val) ^ 2 * W := by ring
    linarith
  linarith

/-- Part (3) of Theorem 1(b): Exact non-asymptotic full-LL ceiling for every admissible `gammaTilde_star`. -/
private theorem theorem_1b_part3
    (P : PhysParams) {R E₀ B₀ t₀ t₁ : ℝ} (hR : 0 < R) (hE₀ : 0 ≤ E₀) (hB₀ : 0 ≤ B₀)
    (hepsE : eps_E P E₀ < 1)
    {E_c B_c : Vec3} (hEc : ‖E_c‖ ≤ E₀) (hBc : ‖B_c‖ ≤ B₀)
    {Ω : Set Vec3} {x p : ℝ → Vec3}
    (hsol : IsModel2Solution P Ω (fun _ _ => E_c) (fun _ _ => B_c) t₀ t₁ x p)
    (hball : ∀ t ∈ Set.Icc t₀ t₁, ‖x t‖ ≤ R)
    (hEpos : 0 < E₀) :
    let A := 1 + eps_E P E₀ + eps_B P B₀
    let E_eff := (|P.q| * E₀ / (P.m * P.c ^ 2)) * (1 + (eps_E P E₀) ^ 2 + (eps_B P B₀) ^ 2)
    let κ_D : ℝ → ℝ := fun γ =>
      eps_E P E₀ * |P.q| * P.c * B₀ / (γ ^ 3 * P.m * P.c ^ 2 * (1 - γ⁻¹ ^ 2))
    let Λ_eff : ℝ → ℝ := fun γ =>
      2 * P.r_q * (1 - eps_E P E₀) * (1 - κ_D γ * R) ^ 2 * Phi γ / (3 * A ^ 2 * E_eff * R ^ 2)
    ∀ gammaTilde_star : ℝ,
      max (schottGamma P E_c (p t₀)) (1 + eps_E P E₀) < gammaTilde_star →
      let γ_star := gammaTilde_star / (1 + eps_E P E₀)
      let η_star := 1 - κ_D γ_star * R
      0 < η_star → 1 < Λ_eff γ_star →
      ∀ t ∈ Set.Icc t₀ t₁,
        (1 - eps_E P E₀) * lorentzGamma P (p t) ≤ schottGamma P E_c (p t) ∧
        schottGamma P E_c (p t) ≤
          gammaTilde_star + (2 * E_eff * R / η_star) * hillasFactor (Λ_eff γ_star) := by
  intro A E_eff κ_D Λ_eff gammaTilde_star hgt_max γ_star η_star hη_pos hΛ_gt t₂ ht₂
  have h1me_pos : 0 < 1 - eps_E P E₀ := by linarith
  have hepsE_nn : 0 ≤ eps_E P E₀ := P.eps_E_nonneg hE₀
  have hepsB_nn : 0 ≤ eps_B P B₀ := P.eps_B_nonneg hB₀
  have hpart1 := theorem_1b_part1 P hE₀ hEc
  have hp_cont : ContinuousOn p (Set.Icc t₀ t₁) := fun t ht => (hsol.hp_deriv t ht).continuousWithinAt
  have hγ_cont : ContinuousOn (fun t => lorentzGamma P (p t)) (Set.Icc t₀ t₁) := by
    have h1 : ContinuousOn (fun t => ‖uVec P (p t)‖) (Set.Icc t₀ t₁) :=
      continuous_norm.comp_continuousOn (hp_cont.const_smul (1 / (P.m * P.c)))
    exact Continuous.comp_continuousOn Real.continuous_sqrt (continuousOn_const.add (h1.pow 2))
  have hschott_cont : ContinuousOn (fun t => schottGamma P E_c (p t)) (Set.Icc t₀ t₁) := by
    unfold schottGamma uVec
    exact hγ_cont.sub (continuousOn_const.mul (continuousOn_const.inner (hp_cont.const_smul (1 / (P.m * P.c)))))
  refine ⟨(hpart1 (p t₂)).1, ?_⟩
  have hE_eff_pos : 0 < E_eff := by
    dsimp only [E_eff]; have := P.q_abs_pos; have := P.hm; have := P.hc; positivity
  have hγstar_gt1 : 1 < γ_star := by
    dsimp only [γ_star]
    rw [one_lt_div (by linarith)]
    exact lt_of_le_of_lt (le_max_right _ _) hgt_max
  rcases le_or_gt (schottGamma P E_c (p t₂)) gammaTilde_star with hle | hgt
  · have hrhs_pos : 0 < (2 * E_eff * R / η_star) * hillasFactor (Λ_eff γ_star) :=
      mul_pos (div_pos (by positivity) hη_pos) (hillasFactor_pos hΛ_gt)
    linarith
  · have hs0_lt : schottGamma P E_c (p t₀) < gammaTilde_star :=
      lt_of_le_of_lt (le_max_left _ _) hgt_max
    let S := {t ∈ Set.Icc t₀ t₂ | schottGamma P E_c (p t) ≤ gammaTilde_star}
    have hS_ne : S.Nonempty := ⟨t₀, ⟨le_rfl, ht₂.1⟩, hs0_lt.le⟩
    have hS_bdd : BddAbove S := ⟨t₂, fun t ht => ht.1.2⟩
    set t₁s := sSup S
    have ht₁s_ge : t₀ ≤ t₁s := le_csSup hS_bdd ⟨⟨le_rfl, ht₂.1⟩, hs0_lt.le⟩
    have ht₁s_le : t₁s ≤ t₂ := csSup_le hS_ne fun t ht => ht.1.2
    have hS_closed : IsClosed S := by
      have hc : ContinuousOn (fun t => schottGamma P E_c (p t)) (Set.Icc t₀ t₂) :=
        hschott_cont.mono (Set.Icc_subset_Icc_right ht₂.2)
      exact hc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
    have ht₁s_in_S : t₁s ∈ S := hS_closed.csSup_mem hS_ne hS_bdd
    have ht₁s_lt : t₁s < t₂ := lt_of_le_of_ne ht₁s_le (fun heq => by
      rw [heq] at ht₁s_in_S; linarith [ht₁s_in_S.2])
    have hstay : ∀ t ∈ Set.Icc t₁s t₂, gammaTilde_star ≤ schottGamma P E_c (p t) := by
      intro t ht
      rcases eq_or_lt_of_le ht.1 with rfl | hlt_t
      · by_contra hlt_g
        have hopen : ∀ᶠ τ in 𝓝[Set.Icc t₀ t₂] t₁s, schottGamma P E_c (p τ) < gammaTilde_star :=
          (hschott_cont.mono (Set.Icc_subset_Icc_right ht₂.2) t₁s ⟨ht₁s_ge, ht₁s_le⟩).eventually
            (Iio_mem_nhds (not_le.mp hlt_g))
        rw [Filter.Eventually, Metric.mem_nhdsWithin_iff] at hopen
        obtain ⟨δ, hδ, hball_δ⟩ := hopen
        let τ := min t₂ (t₁s + δ / 2)
        have hτ_gt : t₁s < τ := lt_min ht₁s_lt (by linarith)
        have hτ_mem : τ ∈ Set.Icc t₀ t₂ := ⟨ht₁s_ge.trans hτ_gt.le, min_le_left _ _⟩
        have hτ_ball : τ ∈ Metric.ball t₁s δ := by
          rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr hτ_gt)]
          linarith [min_le_right t₂ (t₁s + δ / 2)]
        have hτ_in_S : τ ∈ S := ⟨hτ_mem, (hball_δ ⟨hτ_ball, hτ_mem⟩).le⟩
        linarith [le_csSup hS_bdd hτ_in_S]
      · by_contra hlt_g
        have htinS : t ∈ S := ⟨⟨ht₁s_ge.trans ht.1, ht.2⟩, (not_le.mp hlt_g).le⟩
        linarith [le_csSup hS_bdd htinS]
    have ht₁s_eq : schottGamma P E_c (p t₁s) = gammaTilde_star :=
      le_antisymm ht₁s_in_S.2 (hstay t₁s ⟨le_rfl, ht₁s_lt.le⟩)
    have hγ_ge : ∀ t ∈ Set.Icc t₁s t₂, γ_star ≤ lorentzGamma P (p t) := by
      intro t ht
      have h1 := hstay t ht
      have h2 := (hpart1 (p t)).2
      dsimp only [γ_star]
      rw [div_le_iff₀ (by linarith)]
      linarith
    have hβ_pos : ∀ t ∈ Set.Icc t₁s t₂, 0 < betaMag P (p t) := fun t ht =>
      (betaMag_pos_iff P (p t)).mpr (lt_of_lt_of_le hγstar_gt1 (hγ_ge t ht))
    let p'_fn : ℝ → Vec3 := fun t => (V_LL P (fun _ _ => E_c) (fun _ _ => B_c) (x t, p t) t).2
    let u_fn : ℝ → Vec3 := fun t => ‖p t‖⁻¹ • p t
    let u'_fn : ℝ → Vec3 := fun t => ‖p t‖⁻¹ • (p'_fn t - (inner ℝ (p'_fn t) (u_fn t)) • u_fn t)
    let κ_fn : ℝ → ℝ := fun t => ‖u'_fn t‖ / ‖vVec P (p t)‖
    have hp'_eq : ∀ t ∈ Set.Icc t₁s t₂, p'_fn t = P.q • lorentzField P E_c B_c (p t) + F_LL_quad P E_c B_c (p t) := by
      intro t _
      have hFd0 : F_LL_deriv P (fun _ _ => E_c) (fun _ _ => B_c) (x t) (p t) t = 0 := by
        unfold F_LL_deriv totalDerivField; simp [cross3_zero_right]
      dsimp only [p'_fn]; unfold V_LL; rw [hFd0, add_zero]
    let sdot_fn : ℝ → ℝ := fun t =>
      let a := P.q / (P.m * P.c)
      let b := P.c • B_c
      let h := inner ℝ E_c (betaVec P (p t))
      let W := wEffSq P E_c B_c (p t)
      a * h - P.τ₀ * a ^ 2 * (1 - P.τ₀ * a * h) * (lorentzGamma P (p t)) ^ 2 * W -
        P.τ₀ ^ 2 * a ^ 3 * (h * (‖E_c‖ ^ 2 - ‖b‖ ^ 2) + inner ℝ E_c b * inner ℝ (betaVec P (p t)) b)
    have hsdot_le : ∀ t ∈ Set.Icc t₁s t₂,
        sdot_fn t ≤ E_eff * ‖vVec P (p t)‖ -
          (Λ_eff γ_star * E_eff * R ^ 2 / η_star ^ 2) * (max (κ_fn t - κ_D γ_star) 0) ^ 2 * ‖vVec P (p t)‖ := by
      intro t ht
      have hpt := theorem_1b_part3_pointwise P hR hE₀ hB₀ hepsE hEpos hEc hBc hγstar_gt1 (hγ_ge t ht) hη_pos
      have hκeq : κ_fn t = ‖‖p t‖⁻¹ • ((P.q • lorentzField P E_c B_c (p t) + F_LL_quad P E_c B_c (p t)) -
          (inner ℝ (P.q • lorentzField P E_c B_c (p t) + F_LL_quad P E_c B_c (p t)) (‖p t‖⁻¹ • p t)) • (‖p t‖⁻¹ • p t))‖ /
          ‖vVec P (p t)‖ := by
        dsimp only [κ_fn, u'_fn, u_fn]; rw [hp'_eq t ht]
      rw [hκeq]
      exact hpt
    have hsub_icc : Set.Icc t₁s t₂ ⊆ Set.Icc t₀ t₁ := Set.Icc_subset_Icc ht₁s_ge ht₂.2
    have hp_cont' : ContinuousOn p (Set.Icc t₁s t₂) := hp_cont.mono hsub_icc
    have hγ_cont' : ContinuousOn (fun t => lorentzGamma P (p t)) (Set.Icc t₁s t₂) := hγ_cont.mono hsub_icc
    have hβvec_cont' : ContinuousOn (fun t => betaVec P (p t)) (Set.Icc t₁s t₂) := by
      have hcoeff : ContinuousOn (fun t => (1 : ℝ) / (lorentzGamma P (p t) * P.m)) (Set.Icc t₁s t₂) :=
        continuousOn_const.div (hγ_cont'.mul continuousOn_const) fun t _ =>
          mul_ne_zero (lorentzGamma_pos P (p t)).ne' P.hm.ne'
      exact (hcoeff.smul hp_cont').const_smul (1 / P.c)
    have hcross_cont' : ContinuousOn (fun t => cross3 (betaVec P (p t)) (P.c • B_c)) (Set.Icc t₁s t₂) :=
      continuousOn_cross3_const_right hβvec_cont' (P.c • B_c)
    have hFL_cont' : ContinuousOn (fun t => lorentzField P E_c B_c (p t)) (Set.Icc t₁s t₂) :=
      continuousOn_const.add hcross_cont'
    have hwSq_cont' : ContinuousOn (fun t => wEffSq P E_c B_c (p t)) (Set.Icc t₁s t₂) :=
      ((continuous_norm.comp_continuousOn hFL_cont').pow 2).sub ((continuousOn_const.inner hβvec_cont').pow 2)
    have hFLxB_cont' : ContinuousOn (fun t => cross3 (lorentzField P E_c B_c (p t)) (P.c • B_c)) (Set.Icc t₁s t₂) :=
      continuousOn_cross3_const_right hFL_cont' (P.c • B_c)
    have hp'_cont' : ContinuousOn p'_fn (Set.Icc t₁s t₂) := by
      refine ContinuousOn.congr ?_ hp'_eq
      have h1 : ContinuousOn (fun t => P.q • lorentzField P E_c B_c (p t)) (Set.Icc t₁s t₂) :=
        hFL_cont'.const_smul P.q
      have hEβ_cont' : ContinuousOn (fun t => inner ℝ E_c (betaVec P (p t))) (Set.Icc t₁s t₂) :=
        continuousOn_const.inner hβvec_cont'
      have h2a : ContinuousOn (fun t => (inner ℝ E_c (betaVec P (p t))) • E_c) (Set.Icc t₁s t₂) :=
        hEβ_cont'.smul continuousOn_const
      have h2b : ContinuousOn (fun t => ((lorentzGamma P (p t)) ^ 2 * wEffSq P E_c B_c (p t)) • betaVec P (p t))
          (Set.Icc t₁s t₂) :=
        ((hγ_cont'.pow 2).mul hwSq_cont').smul hβvec_cont'
      have h2 : ContinuousOn (fun t => F_LL_quad P E_c B_c (p t)) (Set.Icc t₁s t₂) :=
        ((h2a.add hFLxB_cont').sub h2b).const_smul (P.τ₀ * (P.q ^ 2 / (P.m * P.c)))
      exact h1.add h2
    have hsdot_cont' : ContinuousOn sdot_fn (Set.Icc t₁s t₂) :=
      ((continuousOn_const.mul (continuousOn_const.inner hβvec_cont')).sub
        (((continuousOn_const.mul (continuousOn_const.sub (continuousOn_const.mul (continuousOn_const.inner hβvec_cont')))).mul
          (hγ_cont'.pow 2)).mul hwSq_cont')).sub
        (continuousOn_const.mul (((continuousOn_const.inner hβvec_cont').mul continuousOn_const).add
          (continuousOn_const.mul (hβvec_cont'.inner continuousOn_const))))
    have hspd_cont' : ContinuousOn (fun t => ‖vVec P (p t)‖) (Set.Icc t₁s t₂) :=
      (continuous_norm.comp_continuousOn (hβvec_cont'.const_smul P.c)).congr fun t _ => by
        simp [vVec_eq_c_smul_betaVec]
    have hu_cont' : ContinuousOn u_fn (Set.Icc t₁s t₂) :=
      ((continuous_norm.comp_continuousOn hp_cont').inv₀ fun t ht =>
        norm_ne_zero_iff.mpr ((p_ne_zero_iff P (p t)).mpr (hβ_pos t ht))).smul hp_cont'
    have hu'_cont' : ContinuousOn u'_fn (Set.Icc t₁s t₂) := by
      have hinv : ContinuousOn (fun t => ‖p t‖⁻¹) (Set.Icc t₁s t₂) :=
        (continuous_norm.comp_continuousOn hp_cont').inv₀ fun t ht =>
          norm_ne_zero_iff.mpr ((p_ne_zero_iff P (p t)).mpr (hβ_pos t ht))
      have hsc : ContinuousOn (fun t => inner ℝ (p'_fn t) (u_fn t)) (Set.Icc t₁s t₂) :=
        hp'_cont'.inner hu_cont'
      exact hinv.smul (hp'_cont'.sub (hsc.smul hu_cont'))
    have hκ_cont' : ContinuousOn κ_fn (Set.Icc t₁s t₂) :=
      (continuous_norm.comp_continuousOn hu'_cont').div hspd_cont' fun t ht => by
        rw [norm_vVec_eq]; exact (mul_pos P.hc (hβ_pos t ht)).ne'
    have hf2v_cont' : ContinuousOn (fun t => (max (κ_fn t - κ_D γ_star) 0) ^ 2 * ‖vVec P (p t)‖) (Set.Icc t₁s t₂) :=
      (((hκ_cont'.sub continuousOn_const).sup continuousOn_const).pow 2).mul hspd_cont'
    have hftc : (∫ t in t₁s..t₂, sdot_fn t) = schottGamma P E_c (p t₂) - gammaTilde_star := by
      rw [← ht₁s_eq]
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht₁s_lt.le
        (hschott_cont.mono hsub_icc) ?_ (hsdot_cont'.intervalIntegrable_of_Icc ht₁s_lt.le)
      intro t ht
      exact (model2_schottGamma_deriv P hsol (hsub_icc (Set.Ioo_subset_Icc_self ht))).hasDerivAt
        (Icc_mem_nhds (ht₁s_ge.trans_lt ht.1) (ht.2.trans_le ht₂.2))
    set L := ∫ t in t₁s..t₂, ‖vVec P (p t)‖
    have hreparam := arclength_reparam_ball_curv_shifted P hR ht₁s_lt
      (fun t ht => hball t (hsub_icc ht))
      (fun t ht => (hsol.hx_deriv t (hsub_icc ht)).mono hsub_icc)
      (fun t ht => (hsol.hp_deriv t (hsub_icc ht)).mono hsub_icc)
      hp'_cont' hβ_pos
    have hκD_nn : 0 ≤ κ_D γ_star := by
      dsimp only [κ_D]
      have h1 : 0 < 1 - γ_star⁻¹ ^ 2 := by
        have : γ_star⁻¹ < 1 := inv_lt_one_of_one_lt₀ hγstar_gt1
        nlinarith [inv_nonneg.mpr (by linarith : 0 ≤ γ_star)]
      have := P.q_abs_pos; have := P.hm; have := P.hc; positivity
    have hL_pos : 0 < L := hreparam.1
    have hcurv_bd : (max (η_star * L - 2 * R) 0) ^ 2 / (L * R ^ 2) ≤
        ∫ t in t₁s..t₂, (max (κ_fn t - κ_D γ_star) 0) ^ 2 * ‖vVec P (p t)‖ :=
      hreparam.2 (κ_D γ_star) hκD_nn hη_pos
    have hint_le : schottGamma P E_c (p t₂) - gammaTilde_star ≤
        E_eff * L - (Λ_eff γ_star * E_eff * R ^ 2 / η_star ^ 2) *
          ∫ t in t₁s..t₂, (max (κ_fn t - κ_D γ_star) 0) ^ 2 * ‖vVec P (p t)‖ := by
      rw [← hftc]
      have h1 : (∫ t in t₁s..t₂, sdot_fn t) ≤
          ∫ t in t₁s..t₂, (E_eff * ‖vVec P (p t)‖ -
            (Λ_eff γ_star * E_eff * R ^ 2 / η_star ^ 2) *
              ((max (κ_fn t - κ_D γ_star) 0) ^ 2 * ‖vVec P (p t)‖)) :=
        intervalIntegral.integral_mono_on ht₁s_lt.le
          (hsdot_cont'.intervalIntegrable_of_Icc ht₁s_lt.le)
          ((hspd_cont'.intervalIntegrable_of_Icc ht₁s_lt.le).const_mul E_eff |>.sub
            ((hf2v_cont'.intervalIntegrable_of_Icc ht₁s_lt.le).const_mul
              (Λ_eff γ_star * E_eff * R ^ 2 / η_star ^ 2)))
          (fun t ht => by
            have := hsdot_le t ht
            linarith [show Λ_eff γ_star * E_eff * R ^ 2 / η_star ^ 2 * (max (κ_fn t - κ_D γ_star) 0) ^ 2 * ‖vVec P (p t)‖ =
              (Λ_eff γ_star * E_eff * R ^ 2 / η_star ^ 2) * ((max (κ_fn t - κ_D γ_star) 0) ^ 2 * ‖vVec P (p t)‖) by ring])
      rw [intervalIntegral.integral_sub ((hspd_cont'.intervalIntegrable_of_Icc ht₁s_lt.le).const_mul _)
            ((hf2v_cont'.intervalIntegrable_of_Icc ht₁s_lt.le).const_mul _),
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at h1
      exact h1
    have hopt := hillas_length_opt hΛ_gt hR (mul_nonneg hη_pos.le hL_pos.le)
    have hcomb : E_eff * L - (Λ_eff γ_star * E_eff * R ^ 2 / η_star ^ 2) *
          ((max (η_star * L - 2 * R) 0) ^ 2 / (L * R ^ 2)) =
        (E_eff / η_star) * (η_star * L - Λ_eff γ_star * (max (η_star * L - 2 * R) 0) ^ 2 / (η_star * L)) := by
      field_simp [hη_pos.ne', hL_pos.ne', hR.ne']
    have hc_nn : 0 ≤ Λ_eff γ_star * E_eff * R ^ 2 / η_star ^ 2 := by positivity
    have hstep_a := mul_le_mul_of_nonneg_left hcurv_bd hc_nn
    have hstep_b := mul_le_mul_of_nonneg_left hopt (div_nonneg hE_eff_pos.le hη_pos.le)
    have hfinal_eq : (E_eff / η_star) * (2 * R * hillasFactor (Λ_eff γ_star)) =
        (2 * E_eff * R / η_star) * hillasFactor (Λ_eff γ_star) := by ring
    linarith

/-- Helper for Part (4): `κ_D γ * R ≤ d` whenever `1 < γ` and `G^4 < Phi γ`. -/
private theorem theorem_1b_part4_κDR_le
    (P : PhysParams) {R E₀ B₀ γ : ℝ} (hR : 0 < R) (hEpos : 0 < E₀) (hB₀ : 0 ≤ B₀)
    (hγ1 : 1 < γ) (hPhi_gt : (gamma_curv P E₀ R) ^ 4 < Phi γ) :
    (eps_E P E₀ * |P.q| * P.c * B₀ / (γ ^ 3 * P.m * P.c ^ 2 * (1 - γ⁻¹ ^ 2))) * R ≤
      eps_B P B₀ * Real.sqrt (eps_E P E₀) / gamma_curv P E₀ R := by
  set G := gamma_curv P E₀ R
  have hG_pos : 0 < G := P.gamma_curv_pos hEpos hR
  have hDlin_pos : 0 < Delta_lin P E₀ R := P.Delta_lin_pos hEpos hR
  have hepsB_nn : 0 ≤ eps_B P B₀ := P.eps_B_nonneg hB₀
  have hγ_pos : 0 < γ := by linarith
  have hγ2m1 : 0 < γ ^ 2 - 1 := by nlinarith
  have hκDR_eq : (eps_E P E₀ * |P.q| * P.c * B₀ / (γ ^ 3 * P.m * P.c ^ 2 * (1 - γ⁻¹ ^ 2))) * R =
      eps_B P B₀ * Real.sqrt (eps_E P E₀) * G ^ 2 / (γ * (γ ^ 2 - 1)) := by
    have hsqrt_e : Real.sqrt (eps_E P E₀) = Delta_lin P E₀ R / (2 * G ^ 2) := by
      rw [P.eps_E_eq_ratio hEpos hR]
      dsimp only [G]
      have hsq : (Delta_lin P E₀ R / (2 * (gamma_curv P E₀ R) ^ 2)) ^ 2 =
          (Delta_lin P E₀ R) ^ 2 / (4 * (gamma_curv P E₀ R) ^ 4) := by ring
      rw [← hsq, Real.sqrt_sq (by positivity)]
    rw [hsqrt_e]
    unfold eps_B eps_E Delta_lin
    have h1 : γ ^ 3 * P.m * P.c ^ 2 * (1 - γ⁻¹ ^ 2) = P.m * P.c ^ 2 * (γ * (γ ^ 2 - 1)) := by
      field_simp [hγ_pos.ne']
    rw [h1]
    have := P.hm.ne'; have := P.hc.ne'; have := P.q_abs_pos.ne'
    field_simp [hγ_pos.ne', hγ2m1.ne', hG_pos.ne']
  have hG3_lt : G ^ 3 < γ * (γ ^ 2 - 1) := by
    have hPhi6 : (Phi γ) ^ 6 = γ ^ 6 * (γ ^ 2 - 1) ^ 9 := by
      unfold Phi
      rw [mul_pow, ← Real.rpow_natCast ((γ ^ 2 - 1) ^ ((3 : ℝ) / 2)) 6,
          ← Real.rpow_mul hγ2m1.le]
      norm_num
    have hpow_lt : (G ^ 3) ^ 8 < (γ * (γ ^ 2 - 1)) ^ 8 := by
      have h1 : (G ^ 4) ^ 6 < (Phi γ) ^ 6 :=
        pow_lt_pow_left₀ hPhi_gt (by positivity) (by norm_num)
      have h2 : γ ^ 6 * (γ ^ 2 - 1) ^ 9 < γ ^ 8 * (γ ^ 2 - 1) ^ 8 := by
        have hlt : γ ^ 2 - 1 < γ ^ 2 := by linarith
        have hpos : 0 < γ ^ 6 * (γ ^ 2 - 1) ^ 8 := by positivity
        have h1' : γ ^ 6 * (γ ^ 2 - 1) ^ 9 = (γ ^ 6 * (γ ^ 2 - 1) ^ 8) * (γ ^ 2 - 1) := by ring
        have h2' : γ ^ 8 * (γ ^ 2 - 1) ^ 8 = (γ ^ 6 * (γ ^ 2 - 1) ^ 8) * γ ^ 2 := by ring
        rw [h1', h2']
        exact mul_lt_mul_of_pos_left hlt hpos
      have heq1 : (G ^ 3) ^ 8 = (G ^ 4) ^ 6 := by ring
      have heq2 : (γ * (γ ^ 2 - 1)) ^ 8 = γ ^ 8 * (γ ^ 2 - 1) ^ 8 := by ring
      linarith [h1, hPhi6, h2, heq1, heq2]
    by_contra hle; push Not at hle
    have := pow_le_pow_left₀ (mul_pos hγ_pos hγ2m1).le hle 8
    linarith
  rw [hκDR_eq]
  have hnum_nn : 0 ≤ eps_B P B₀ * Real.sqrt (eps_E P E₀) := by positivity
  rw [div_le_div_iff₀ (mul_pos hγ_pos hγ2m1) hG_pos]
  have : eps_B P B₀ * Real.sqrt (eps_E P E₀) * G ^ 2 * G =
      eps_B P B₀ * Real.sqrt (eps_E P E₀) * G ^ 3 := by ring
  rw [this]
  exact mul_le_mul_of_nonneg_left hG3_lt.le hnum_nn

/-- Helper for Part (4): every element `v ∈ S_1b` satisfies `B_Phi ≤ v`. -/
private theorem theorem_1b_part4_lower
    (P : PhysParams) {R E₀ B₀ : ℝ} (hR : 0 < R) (hE₀ : 0 ≤ E₀) (hB₀ : 0 ≤ B₀)
    (hepsE : eps_E P E₀ < 1) {E_c : Vec3} (hEc : ‖E_c‖ ≤ E₀) (p₀ : Vec3) (hEpos : 0 < E₀)
    {gts : ℝ}
    (hgts : max (schottGamma P E_c p₀) (1 + eps_E P E₀) < gts)
    (hηs : 0 < 1 - (eps_E P E₀ * |P.q| * P.c * B₀ /
      ((gts / (1 + eps_E P E₀)) ^ 3 * P.m * P.c ^ 2 * (1 - (gts / (1 + eps_E P E₀))⁻¹ ^ 2))) * R)
    (hΛs : 1 < 2 * P.r_q * (1 - eps_E P E₀) *
      (1 - (eps_E P E₀ * |P.q| * P.c * B₀ /
        ((gts / (1 + eps_E P E₀)) ^ 3 * P.m * P.c ^ 2 * (1 - (gts / (1 + eps_E P E₀))⁻¹ ^ 2))) * R) ^ 2 *
      Phi (gts / (1 + eps_E P E₀)) /
      (3 * (1 + eps_E P E₀ + eps_B P B₀) ^ 2 *
        ((|P.q| * E₀ / (P.m * P.c ^ 2)) * (1 + (eps_E P E₀) ^ 2 + (eps_B P B₀) ^ 2)) * R ^ 2)) :
    let A := 1 + eps_E P E₀ + eps_B P B₀
    let E_eff := (|P.q| * E₀ / (P.m * P.c ^ 2)) * (1 + (eps_E P E₀) ^ 2 + (eps_B P B₀) ^ 2)
    let κ_D : ℝ → ℝ := fun γ =>
      eps_E P E₀ * |P.q| * P.c * B₀ / (γ ^ 3 * P.m * P.c ^ 2 * (1 - γ⁻¹ ^ 2))
    let Λ_eff : ℝ → ℝ := fun γ =>
      2 * P.r_q * (1 - eps_E P E₀) * (1 - κ_D γ * R) ^ 2 * Phi γ / (3 * A ^ 2 * E_eff * R ^ 2)
    hillasCeiling Phi (lorentzGamma P p₀) (gamma_curv P E₀ R) (Delta_lin P E₀ R) ≤
      (gts + (2 * E_eff * R / (1 - κ_D (gts / (1 + eps_E P E₀)) * R)) *
        hillasFactor (Λ_eff (gts / (1 + eps_E P E₀)))) / (1 - eps_E P E₀) := by
  intro A E_eff κ_D Λ_eff
  set G := gamma_curv P E₀ R
  set D := 1 + (eps_E P E₀) ^ 2 + (eps_B P B₀) ^ 2
  have h1me_pos : 0 < 1 - eps_E P E₀ := by linarith
  have hepsE_nn : 0 ≤ eps_E P E₀ := P.eps_E_nonneg hE₀
  have hepsB_nn : 0 ≤ eps_B P B₀ := P.eps_B_nonneg hB₀
  have hA_ge1 : 1 ≤ A := by dsimp only [A]; linarith
  have hA_pos : 0 < A := by linarith
  have hG_pos : 0 < G := P.gamma_curv_pos hEpos hR
  have hD_ge1 : 1 ≤ D := by dsimp only [D]; nlinarith [sq_nonneg (eps_E P E₀), sq_nonneg (eps_B P B₀)]
  have hD_pos : 0 < D := by linarith
  have hDlin_pos : 0 < Delta_lin P E₀ R := P.Delta_lin_pos hEpos hR
  have h2EeffR : 2 * E_eff * R = D * Delta_lin P E₀ R := by
    dsimp only [E_eff, D]; unfold Delta_lin; ring
  have hΛ_eq : ∀ γ : ℝ, Λ_eff γ =
      ((1 - eps_E P E₀) * (1 - κ_D γ * R) ^ 2 / (A ^ 2 * D)) * (Phi γ / G ^ 4) := by
    intro γ
    dsimp only [Λ_eff, E_eff, D, G]
    rw [P.γ_curv_pow_four_eq_calE hEpos.le hR.le]
    have := P.r_q_pos.ne'; have := P.q_abs_pos.ne'; have := P.hm.ne'; have := P.hc.ne'
    field_simp [hA_pos.ne', hD_pos.ne', hR.ne', hEpos.ne']
  have hSPhi_bdd : BddBelow ((fun Λ : ℝ => max (lorentzGamma P p₀) (invOnIci Phi (Λ * G ^ 4)) +
      Delta_lin P E₀ R * hillasFactor Λ) '' Set.Ioi 1) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨Λ, hΛ, rfl⟩
    have h1 : 0 ≤ max (lorentzGamma P p₀) (invOnIci Phi (Λ * G ^ 4)) :=
      le_trans (lorentzGamma_pos P p₀).le (le_max_left _ _)
    have h2 : 0 ≤ Delta_lin P E₀ R * hillasFactor Λ :=
      mul_nonneg hDlin_pos.le (hillasFactor_pos hΛ).le
    linarith
  obtain ⟨_, _, hPhi_left, _, _⟩ := Phi_inv_spec
  set γs := gts / (1 + eps_E P E₀)
  set x := gts / (1 - eps_E P E₀)
  have hγs_gt1 : 1 < γs := by
    dsimp only [γs]; rw [one_lt_div (by linarith)]; exact lt_of_le_of_lt (le_max_right _ _) hgts
  have hx_gt_γ0 : lorentzGamma P p₀ < x := by
    dsimp only [x]; rw [lt_div_iff₀ h1me_pos]
    calc lorentzGamma P p₀ * (1 - eps_E P E₀)
        = (1 - eps_E P E₀) * lorentzGamma P p₀ := mul_comm _ _
      _ ≤ schottGamma P E_c p₀ := (theorem_1b_part1 P hE₀ hEc p₀).1
      _ < gts := lt_of_le_of_lt (le_max_left _ _) hgts
  have hγs_le_x : γs ≤ x := by
    dsimp only [γs, x]
    exact div_le_div_of_nonneg_left (by linarith [lt_of_le_of_lt (le_max_right _ _) hgts]) h1me_pos (by linarith)
  have hηs_le1 : 1 - κ_D γs * R ≤ 1 := by
    have hκD_nn : 0 ≤ κ_D γs := by
      dsimp only [κ_D]
      have h1 : 0 < 1 - γs⁻¹ ^ 2 := by
        have : γs⁻¹ < 1 := inv_lt_one_of_one_lt₀ hγs_gt1
        nlinarith [inv_nonneg.mpr (by linarith : 0 ≤ γs)]
      have := P.q_abs_pos; have := P.hm; have := P.hc; positivity
    linarith [mul_nonneg hκD_nn hR.le]
  have hΛ_le_Phix : Λ_eff γs ≤ Phi x / G ^ 4 := by
    rw [hΛ_eq γs]
    have hc_le1 : (1 - eps_E P E₀) * (1 - κ_D γs * R) ^ 2 / (A ^ 2 * D) ≤ 1 := by
      rw [div_le_one (by positivity)]
      have h1 : (1 - κ_D γs * R) ^ 2 ≤ 1 := by nlinarith
      have h2 : 1 - eps_E P E₀ ≤ 1 := by linarith
      have h3 : 1 ≤ A ^ 2 * D := by nlinarith
      nlinarith
    have hPhi_le : Phi γs ≤ Phi x :=
      Phi_strictMonoOn.monotoneOn hγs_gt1.le (hγs_gt1.le.trans hγs_le_x) hγs_le_x
    have hPhi_nn : 0 ≤ Phi γs / G ^ 4 := by
      have : 0 ≤ Phi γs := by rw [← Phi_one]; exact Phi_strictMonoOn.monotoneOn le_rfl hγs_gt1.le hγs_gt1.le
      positivity
    calc ((1 - eps_E P E₀) * (1 - κ_D γs * R) ^ 2 / (A ^ 2 * D)) * (Phi γs / G ^ 4)
        ≤ 1 * (Phi γs / G ^ 4) := mul_le_mul_of_nonneg_right hc_le1 hPhi_nn
      _ = Phi γs / G ^ 4 := one_mul _
      _ ≤ Phi x / G ^ 4 := div_le_div_of_nonneg_right hPhi_le (by positivity)
  set Λx := Phi x / G ^ 4
  have hΛx_gt1 : 1 < Λx := lt_of_lt_of_le hΛs hΛ_le_Phix
  have hinv_x : invOnIci Phi (Λx * G ^ 4) = x := by
    dsimp only [Λx]; rw [div_mul_cancel₀ _ (by positivity)]
    exact hPhi_left x (hγs_gt1.le.trans hγs_le_x)
  have hBPhi_le : hillasCeiling Phi (lorentzGamma P p₀) G (Delta_lin P E₀ R) ≤
      x + Delta_lin P E₀ R * hillasFactor Λx := by
    unfold hillasCeiling
    have hmem : max (lorentzGamma P p₀) (invOnIci Phi (Λx * G ^ 4)) +
        Delta_lin P E₀ R * hillasFactor Λx ∈
        (fun Λ : ℝ => max (lorentzGamma P p₀) (invOnIci Phi (Λ * G ^ 4)) +
          Delta_lin P E₀ R * hillasFactor Λ) '' Set.Ioi 1 := ⟨Λx, hΛx_gt1, rfl⟩
    have hle := csInf_le hSPhi_bdd hmem
    rw [hinv_x, max_eq_right hx_gt_γ0.le] at hle
    exact hle
  have hf_le : hillasFactor Λx ≤ hillasFactor (Λ_eff γs) :=
    hillasFactor_strictAnti.antitoneOn hΛs hΛx_gt1 hΛ_le_Phix
  have hcoeff_ge1 : Delta_lin P E₀ R ≤ 2 * E_eff * R / (1 - κ_D γs * R) / (1 - eps_E P E₀) := by
    rw [h2EeffR, div_div]
    have hden_le : (1 - κ_D γs * R) * (1 - eps_E P E₀) ≤ 1 := by nlinarith
    have hden_pos : 0 < (1 - κ_D γs * R) * (1 - eps_E P E₀) := mul_pos hηs h1me_pos
    rw [le_div_iff₀ hden_pos]
    nlinarith
  have hterm2 : Delta_lin P E₀ R * hillasFactor Λx ≤
      (2 * E_eff * R / (1 - κ_D γs * R)) * hillasFactor (Λ_eff γs) / (1 - eps_E P E₀) := by
    rw [mul_div_right_comm]
    exact mul_le_mul hcoeff_ge1 hf_le (hillasFactor_pos hΛx_gt1).le (hDlin_pos.le.trans hcoeff_ge1)
  calc hillasCeiling Phi (lorentzGamma P p₀) G (Delta_lin P E₀ R)
      ≤ x + Delta_lin P E₀ R * hillasFactor Λx := hBPhi_le
    _ ≤ gts / (1 - eps_E P E₀) +
        (2 * E_eff * R / (1 - κ_D γs * R)) * hillasFactor (Λ_eff γs) / (1 - eps_E P E₀) :=
        add_le_add le_rfl hterm2
    _ = (gts + (2 * E_eff * R / (1 - κ_D γs * R)) * hillasFactor (Λ_eff γs)) / (1 - eps_E P E₀) :=
        (add_div _ _ _).symm

/-- Part (4) of Theorem 1(b): Two-sided uniform relative comparison `B_Phi ≤ B_1b ≤ C_plus * B_Phi`. -/
private theorem theorem_1b_part4
    (P : PhysParams) {R E₀ B₀ : ℝ} (hR : 0 < R) (hE₀ : 0 ≤ E₀) (hB₀ : 0 ≤ B₀)
    (hepsE : eps_E P E₀ < 1)
    {E_c : Vec3} (hEc : ‖E_c‖ ≤ E₀) (p₀ : Vec3)
    (hEpos : 0 < E₀) :
    let A := 1 + eps_E P E₀ + eps_B P B₀
    let E_eff := (|P.q| * E₀ / (P.m * P.c ^ 2)) * (1 + (eps_E P E₀) ^ 2 + (eps_B P B₀) ^ 2)
    let κ_D : ℝ → ℝ := fun γ =>
      eps_E P E₀ * |P.q| * P.c * B₀ / (γ ^ 3 * P.m * P.c ^ 2 * (1 - γ⁻¹ ^ 2))
    let Λ_eff : ℝ → ℝ := fun γ =>
      2 * P.r_q * (1 - eps_E P E₀) * (1 - κ_D γ * R) ^ 2 * Phi γ / (3 * A ^ 2 * E_eff * R ^ 2)
    let G := gamma_curv P E₀ R
    let d := eps_B P B₀ * Real.sqrt (eps_E P E₀) / G
    let D := 1 + (eps_E P E₀) ^ 2 + (eps_B P B₀) ^ 2
    d < 1 →
    let K := A ^ 2 * D / ((1 - eps_E P E₀) * (1 - d) ^ 2)
    let C_plus := (1 - eps_E P E₀)⁻¹ * max ((1 + eps_E P E₀) * K ^ ((1 : ℝ) / 4)) (D / (1 - d))
    let B_Phi := hillasCeiling Phi (lorentzGamma P p₀) G (Delta_lin P E₀ R)
    let B_1b := sInf {v : ℝ | ∃ gammaTilde_star : ℝ,
      max (schottGamma P E_c p₀) (1 + eps_E P E₀) < gammaTilde_star ∧
      0 < 1 - κ_D (gammaTilde_star / (1 + eps_E P E₀)) * R ∧
      1 < Λ_eff (gammaTilde_star / (1 + eps_E P E₀)) ∧
      v = (gammaTilde_star + (2 * E_eff * R / (1 - κ_D (gammaTilde_star / (1 + eps_E P E₀)) * R)) *
        hillasFactor (Λ_eff (gammaTilde_star / (1 + eps_E P E₀)))) / (1 - eps_E P E₀)}
    B_Phi ≤ B_1b ∧ B_1b ≤ C_plus * B_Phi := by
  intro A E_eff κ_D Λ_eff G d D hd_lt K C_plus B_Phi B_1b
  have h1me_pos : 0 < 1 - eps_E P E₀ := by linarith
  have hepsE_nn : 0 ≤ eps_E P E₀ := P.eps_E_nonneg hE₀
  have hepsB_nn : 0 ≤ eps_B P B₀ := P.eps_B_nonneg hB₀
  have hA_ge1 : 1 ≤ A := by dsimp only [A]; linarith
  have hA_pos : 0 < A := by linarith
  have hpart1 := theorem_1b_part1 P hE₀ hEc
  have hG_pos : 0 < G := P.gamma_curv_pos hEpos hR
  have hD_ge1 : 1 ≤ D := by dsimp only [D]; nlinarith [sq_nonneg (eps_E P E₀), sq_nonneg (eps_B P B₀)]
  have hD_pos : 0 < D := by linarith
  have hDlin_pos : 0 < Delta_lin P E₀ R := P.Delta_lin_pos hEpos hR
  have h1md_pos : 0 < 1 - d := by linarith
  have hK_ge1 : 1 ≤ K := by
    dsimp only [K]
    rw [one_le_div (by positivity)]
    have h1 : (1 - eps_E P E₀) ≤ 1 := by linarith
    have hd_nn : 0 ≤ d := by dsimp only [d]; positivity
    have h2 : (1 - d) ^ 2 ≤ 1 := by nlinarith
    have h3 : 1 ≤ A ^ 2 * D := by nlinarith
    nlinarith
  have hK_pos : 0 < K := by linarith
  have hK14_ge1 : 1 ≤ K ^ ((1 : ℝ) / 4) := Real.one_le_rpow hK_ge1 (by norm_num)
  have h2EeffR : 2 * E_eff * R = D * Delta_lin P E₀ R := by
    dsimp only [E_eff, D]; unfold Delta_lin; ring
  have hΛ_eq : ∀ γ : ℝ, Λ_eff γ =
      ((1 - eps_E P E₀) * (1 - κ_D γ * R) ^ 2 / (A ^ 2 * D)) * (Phi γ / G ^ 4) := by
    intro γ
    dsimp only [Λ_eff, E_eff, D, G]
    rw [P.γ_curv_pow_four_eq_calE hEpos.le hR.le]
    have := P.r_q_pos.ne'; have := P.q_abs_pos.ne'; have := P.hm.ne'; have := P.hc.ne'
    field_simp [hA_pos.ne', hD_pos.ne', hR.ne', hEpos.ne']
  have hκDR_le : ∀ γ : ℝ, 1 < γ → G ^ 4 < Phi γ → κ_D γ * R ≤ d := fun γ hγ1 hPhi_gt =>
    theorem_1b_part4_κDR_le P hR hEpos hB₀ hγ1 hPhi_gt
  set S_Phi := (fun Λ : ℝ => max (lorentzGamma P p₀) (invOnIci Phi (Λ * G ^ 4)) +
      Delta_lin P E₀ R * hillasFactor Λ) '' Set.Ioi 1
  set S_1b := {v : ℝ | ∃ gammaTilde_star : ℝ,
      max (schottGamma P E_c p₀) (1 + eps_E P E₀) < gammaTilde_star ∧
      0 < 1 - κ_D (gammaTilde_star / (1 + eps_E P E₀)) * R ∧
      1 < Λ_eff (gammaTilde_star / (1 + eps_E P E₀)) ∧
      v = (gammaTilde_star + (2 * E_eff * R / (1 - κ_D (gammaTilde_star / (1 + eps_E P E₀)) * R)) *
        hillasFactor (Λ_eff (gammaTilde_star / (1 + eps_E P E₀)))) / (1 - eps_E P E₀)}
  have hSPhi_bdd : BddBelow S_Phi := by
    refine ⟨0, ?_⟩
    rintro _ ⟨Λ, hΛ, rfl⟩
    have h1 : 0 ≤ max (lorentzGamma P p₀) (invOnIci Phi (Λ * G ^ 4)) :=
      le_trans (lorentzGamma_pos P p₀).le (le_max_left _ _)
    have h2 : 0 ≤ Delta_lin P E₀ R * hillasFactor Λ :=
      mul_nonneg hDlin_pos.le (hillasFactor_pos hΛ).le
    linarith
  have hSPhi_ne : S_Phi.Nonempty := ⟨_, 2, by norm_num, rfl⟩
  have hS1b_upper : ∀ Λ : ℝ, 1 < Λ →
      ∃ v ∈ S_1b, v ≤ C_plus * (max (lorentzGamma P p₀) (invOnIci Phi (Λ * G ^ 4)) +
        Delta_lin P E₀ R * hillasFactor Λ) := by
    intro Λ hΛ
    obtain ⟨_, hPhi_right, _, _, _⟩ := Phi_inv_spec
    set y := max (lorentzGamma P p₀) (invOnIci Phi (Λ * G ^ 4))
    have hepsE_pos : 0 < eps_E P E₀ := by
      unfold eps_E; have := P.τ₀_pos; have := P.q_abs_pos; have := P.hm; have := P.hc; positivity
    have hK_gt1 : 1 < K := by
      dsimp only [K]
      rw [one_lt_div (by positivity)]
      have h1 : 1 - eps_E P E₀ < 1 := by linarith
      have hd_nn : 0 ≤ d := by dsimp only [d]; positivity
      have h2 : (1 - d) ^ 2 ≤ 1 := by nlinarith
      have h3 : 1 ≤ A ^ 2 * D := by nlinarith
      nlinarith
    have hK14_gt1 : 1 < K ^ ((1 : ℝ) / 4) := Real.one_lt_rpow hK_gt1 (by norm_num)
    have hΛG4_mem : Λ * G ^ 4 ∈ Set.Ici (0 : ℝ) := Set.mem_Ici.mpr (by positivity)
    have hy_gt1 : 1 < y := by
      have h1 := (hPhi_right (Λ * G ^ 4) hΛG4_mem).1
      have h2 := (hPhi_right (Λ * G ^ 4) hΛG4_mem).2
      have hinv_gt1 : 1 < invOnIci Phi (Λ * G ^ 4) := by
        rcases eq_or_lt_of_le h2 with h1eq | hgt
        · exfalso; rw [← h1eq, Phi_one] at h1; linarith [show (0 : ℝ) < Λ * G ^ 4 by positivity]
        · exact hgt
      exact lt_of_lt_of_le hinv_gt1 (le_max_right _ _)
    have hPhi_y : Λ * G ^ 4 ≤ Phi y := by
      have hinv_le : invOnIci Phi (Λ * G ^ 4) ≤ y := le_max_right _ _
      have hinv_ge1 : 1 ≤ invOnIci Phi (Λ * G ^ 4) := (hPhi_right (Λ * G ^ 4) hΛG4_mem).2
      rw [← (hPhi_right (Λ * G ^ 4) hΛG4_mem).1]
      exact Phi_strictMonoOn.monotoneOn hinv_ge1 hy_gt1.le hinv_le
    set γs := K ^ ((1 : ℝ) / 4) * y
    set gts := (1 + eps_E P E₀) * γs
    have hγs_gt1 : 1 < γs := by nlinarith
    have hgts_gt : max (schottGamma P E_c p₀) (1 + eps_E P E₀) < gts := by
      refine max_lt ?_ ?_
      · calc schottGamma P E_c p₀ ≤ (1 + eps_E P E₀) * lorentzGamma P p₀ := (hpart1 p₀).2
          _ ≤ (1 + eps_E P E₀) * y := mul_le_mul_of_nonneg_left (le_max_left _ _) (by linarith)
          _ < (1 + eps_E P E₀) * γs := mul_lt_mul_of_pos_left (by nlinarith) (by linarith)
      · nlinarith
    have hγs_eq : gts / (1 + eps_E P E₀) = γs := mul_div_cancel_left₀ _ (by linarith)
    have hPhi_γs : K * (Λ * G ^ 4) ≤ Phi γs := by
      have hK4 : (K ^ ((1 : ℝ) / 4)) ^ 4 = K := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hK_pos.le]; norm_num
      calc K * (Λ * G ^ 4) ≤ K * Phi y := mul_le_mul_of_nonneg_left hPhi_y hK_pos.le
        _ = (K ^ ((1 : ℝ) / 4)) ^ 4 * Phi y := by rw [hK4]
        _ ≤ Phi (K ^ ((1 : ℝ) / 4) * y) := Phi_scale_ge hK14_ge1 hy_gt1.le
    have hPhi_γs_gt : G ^ 4 < Phi γs := by
      have hG4_pos : 0 < G ^ 4 := by positivity
      have hKΛ : 1 < K * Λ := by nlinarith
      nlinarith
    have hηs_ge : 1 - d ≤ 1 - κ_D γs * R := by linarith [hκDR_le γs hγs_gt1 hPhi_γs_gt]
    have hηs_pos : 0 < 1 - κ_D γs * R := lt_of_lt_of_le h1md_pos hηs_ge
    have hΛs_ge : Λ ≤ Λ_eff γs := by
      rw [hΛ_eq γs]
      have hsq : (1 - d) ^ 2 ≤ (1 - κ_D γs * R) ^ 2 :=
        sq_le_sq' (by linarith) hηs_ge
      have h1 : 1 / K ≤ (1 - eps_E P E₀) * (1 - κ_D γs * R) ^ 2 / (A ^ 2 * D) := by
        dsimp only [K]
        rw [one_div_div]
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsq h1me_pos.le) (by positivity)
      have h2 : K * Λ ≤ Phi γs / G ^ 4 := by
        rw [le_div_iff₀ (by positivity)]; linarith
      calc Λ = (1 / K) * (K * Λ) := by field_simp [hK_pos.ne']
        _ ≤ ((1 - eps_E P E₀) * (1 - κ_D γs * R) ^ 2 / (A ^ 2 * D)) * (Phi γs / G ^ 4) :=
            mul_le_mul h1 h2 (by positivity) (by positivity)
    have hΛs_gt1 : 1 < Λ_eff γs := lt_of_lt_of_le hΛ hΛs_ge
    refine ⟨(gts + (2 * E_eff * R / (1 - κ_D γs * R)) * hillasFactor (Λ_eff γs)) / (1 - eps_E P E₀),
      ⟨gts, hgts_gt, by rwa [hγs_eq], by rwa [hγs_eq], by rw [hγs_eq]⟩, ?_⟩
    have hf_le : hillasFactor (Λ_eff γs) ≤ hillasFactor Λ :=
      hillasFactor_strictAnti.antitoneOn hΛ hΛs_gt1 hΛs_ge
    have hden_le : 2 * E_eff * R / (1 - κ_D γs * R) ≤ (D / (1 - d)) * Delta_lin P E₀ R := by
      rw [h2EeffR, div_mul_eq_mul_div D]
      exact div_le_div_of_nonneg_left (mul_nonneg hD_pos.le hDlin_pos.le) h1md_pos hηs_ge
    have hterm1 : gts / (1 - eps_E P E₀) ≤ C_plus * y := by
      dsimp only [gts, γs, C_plus]
      have hm : (1 + eps_E P E₀) * K ^ ((1 : ℝ) / 4) ≤ max ((1 + eps_E P E₀) * K ^ ((1 : ℝ) / 4)) (D / (1 - d)) :=
        le_max_left _ _
      rw [div_eq_inv_mul]
      calc (1 - eps_E P E₀)⁻¹ * ((1 + eps_E P E₀) * (K ^ ((1 : ℝ) / 4) * y))
          = (1 - eps_E P E₀)⁻¹ * ((1 + eps_E P E₀) * K ^ ((1 : ℝ) / 4)) * y := by ring
        _ ≤ (1 - eps_E P E₀)⁻¹ * max ((1 + eps_E P E₀) * K ^ ((1 : ℝ) / 4)) (D / (1 - d)) * y :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm (inv_nonneg.mpr h1me_pos.le)) (by linarith)
    have hterm2 : (2 * E_eff * R / (1 - κ_D γs * R)) * hillasFactor (Λ_eff γs) / (1 - eps_E P E₀) ≤
        C_plus * (Delta_lin P E₀ R * hillasFactor Λ) := by
      dsimp only [C_plus]
      have hm : D / (1 - d) ≤ max ((1 + eps_E P E₀) * K ^ ((1 : ℝ) / 4)) (D / (1 - d)) := le_max_right _ _
      have hmul := mul_le_mul hden_le hf_le (hillasFactor_pos hΛs_gt1).le (by positivity)
      rw [div_eq_inv_mul]
      calc (1 - eps_E P E₀)⁻¹ * (2 * E_eff * R / (1 - κ_D γs * R) * hillasFactor (Λ_eff γs))
          ≤ (1 - eps_E P E₀)⁻¹ * (D / (1 - d) * Delta_lin P E₀ R * hillasFactor Λ) :=
            mul_le_mul_of_nonneg_left hmul (inv_nonneg.mpr h1me_pos.le)
        _ = (1 - eps_E P E₀)⁻¹ * (D / (1 - d)) * (Delta_lin P E₀ R * hillasFactor Λ) := by ring
        _ ≤ (1 - eps_E P E₀)⁻¹ * max ((1 + eps_E P E₀) * K ^ ((1 : ℝ) / 4)) (D / (1 - d)) *
              (Delta_lin P E₀ R * hillasFactor Λ) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm (inv_nonneg.mpr h1me_pos.le))
              (mul_nonneg hDlin_pos.le (hillasFactor_pos hΛ).le)
    rw [add_div]
    linarith
  have hS1b_ne : S_1b.Nonempty := by
    obtain ⟨v, hv, _⟩ := hS1b_upper 2 (by norm_num)
    exact ⟨v, hv⟩
  have hS1b_lower : ∀ v ∈ S_1b, B_Phi ≤ v := by
    rintro v ⟨gts, hgts, hηs, hΛs, rfl⟩
    exact theorem_1b_part4_lower P hR hE₀ hB₀ hepsE hEc p₀ hEpos hgts hηs hΛs
  have hB1b_ge : B_Phi ≤ B_1b := le_csInf hS1b_ne hS1b_lower
  have hS1b_bdd : BddBelow S_1b := ⟨B_Phi, hS1b_lower⟩
  have hCplus_pos : 0 < C_plus := by
    dsimp only [C_plus]
    exact mul_pos (inv_pos.mpr h1me_pos) (lt_of_lt_of_le (by positivity) (le_max_right _ _))
  have hB1b_le : B_1b ≤ C_plus * B_Phi := by
    have h1 : B_1b / C_plus ≤ B_Phi := by
      refine le_csInf hSPhi_ne ?_
      rintro _ ⟨Λ, hΛ, rfl⟩
      obtain ⟨v, hv, hv_le⟩ := hS1b_upper Λ hΛ
      exact (div_le_iff₀' hCplus_pos).mpr ((csInf_le hS1b_bdd hv).trans hv_le)
    exact (div_le_iff₀' hCplus_pos).mp h1
  exact ⟨hB1b_ge, hB1b_le⟩

/-- **Theorem 1(b) complete proof.** -/
theorem theorem_1b_hillas_model2_proof
    (P : PhysParams) {R E₀ B₀ t₀ t₁ : ℝ} (hR : 0 < R) (hE₀ : 0 ≤ E₀) (hB₀ : 0 ≤ B₀)
    (hepsE : eps_E P E₀ < 1)
    {E_c B_c : Vec3} (hEc : ‖E_c‖ ≤ E₀) (hBc : ‖B_c‖ ≤ B₀)
    {Ω : Set Vec3} {x p : ℝ → Vec3}
    (hsol : IsModel2Solution P Ω (fun _ _ => E_c) (fun _ _ => B_c) t₀ t₁ x p)
    (hball : ∀ t ∈ Set.Icc t₀ t₁, ‖x t‖ ≤ R) :
    let A := 1 + eps_E P E₀ + eps_B P B₀
    let E_eff := (|P.q| * E₀ / (P.m * P.c ^ 2)) * (1 + (eps_E P E₀) ^ 2 + (eps_B P B₀) ^ 2)
    let κ_D : ℝ → ℝ := fun γ =>
      eps_E P E₀ * |P.q| * P.c * B₀ / (γ ^ 3 * P.m * P.c ^ 2 * (1 - γ⁻¹ ^ 2))
    let Λ_eff : ℝ → ℝ := fun γ =>
      2 * P.r_q * (1 - eps_E P E₀) * (1 - κ_D γ * R) ^ 2 * Phi γ / (3 * A ^ 2 * E_eff * R ^ 2)
    (∀ qvec : Vec3,
      (1 - eps_E P E₀) * lorentzGamma P qvec ≤ schottGamma P E_c qvec ∧
      schottGamma P E_c qvec ≤ (1 + eps_E P E₀) * lorentzGamma P qvec) ∧
    (E₀ = 0 → ∀ t ∈ Set.Icc t₀ t₁, lorentzGamma P (p t) ≤ lorentzGamma P (p t₀)) ∧
    (0 < E₀ → ∀ gammaTilde_star : ℝ,
      max (schottGamma P E_c (p t₀)) (1 + eps_E P E₀) < gammaTilde_star →
      let γ_star := gammaTilde_star / (1 + eps_E P E₀)
      let η_star := 1 - κ_D γ_star * R
      0 < η_star → 1 < Λ_eff γ_star →
      ∀ t ∈ Set.Icc t₀ t₁,
        (1 - eps_E P E₀) * lorentzGamma P (p t) ≤ schottGamma P E_c (p t) ∧
        schottGamma P E_c (p t) ≤
          gammaTilde_star + (2 * E_eff * R / η_star) * hillasFactor (Λ_eff γ_star)) ∧
    (0 < E₀ →
      let G := gamma_curv P E₀ R
      let d := eps_B P B₀ * Real.sqrt (eps_E P E₀) / G
      let D := 1 + (eps_E P E₀) ^ 2 + (eps_B P B₀) ^ 2
      d < 1 →
      let K := A ^ 2 * D / ((1 - eps_E P E₀) * (1 - d) ^ 2)
      let C_plus := (1 - eps_E P E₀)⁻¹ * max ((1 + eps_E P E₀) * K ^ ((1 : ℝ) / 4)) (D / (1 - d))
      let B_Phi := hillasCeiling Phi (lorentzGamma P (p t₀)) G (Delta_lin P E₀ R)
      let B_1b := sInf {v : ℝ | ∃ gammaTilde_star : ℝ,
        max (schottGamma P E_c (p t₀)) (1 + eps_E P E₀) < gammaTilde_star ∧
        0 < 1 - κ_D (gammaTilde_star / (1 + eps_E P E₀)) * R ∧
        1 < Λ_eff (gammaTilde_star / (1 + eps_E P E₀)) ∧
        v = (gammaTilde_star + (2 * E_eff * R / (1 - κ_D (gammaTilde_star / (1 + eps_E P E₀)) * R)) *
          hillasFactor (Λ_eff (gammaTilde_star / (1 + eps_E P E₀)))) / (1 - eps_E P E₀)}
      B_Phi ≤ B_1b ∧ B_1b ≤ C_plus * B_Phi) :=
  ⟨theorem_1b_part1 P hE₀ hEc,
   theorem_1b_part2 P hEc hsol,
   theorem_1b_part3 P hR hE₀ hB₀ hepsE hEc hBc hsol hball,
   theorem_1b_part4 P hR hE₀ hB₀ hepsE hEc (p t₀)⟩

end RadiationReaction
