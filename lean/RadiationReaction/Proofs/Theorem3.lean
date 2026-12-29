-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import RadiationReaction.Defs
public import RadiationReaction.Witnesses
public import RadiationReaction.Proofs.LemmaBallCurv
public import RadiationReaction.Proofs.Kinematics

open scoped ContDiff RealInnerProductSpace NNReal
open Filter Topology

@[expose] public section

namespace RadiationReaction

/-!
# Proofs of Theorem 3 (Parts a, b, c): Pure-Magnetic Cooling, Geometric Cooling, and Driven Dwell Ceiling
-/

/-! ### Part 1: Elementary `coth`, `arccoth`, and `cos` Helpers -/

private theorem continuous_cross3 : Continuous (fun p : Vec3 × Vec3 => cross3 p.1 p.2) := by
  have hcoord : ∀ i : Fin 3, Continuous (fun p : Vec3 × Vec3 => (cross3 p.1 p.2) i) := by
    intro i
    have h1 : ∀ j : Fin 3, Continuous (fun p : Vec3 × Vec3 => p.1 j) := fun j =>
      (PiLp.continuous_apply 2 _ j).comp continuous_fst
    have h2 : ∀ j : Fin 3, Continuous (fun p : Vec3 × Vec3 => p.2 j) := fun j =>
      (PiLp.continuous_apply 2 _ j).comp continuous_snd
    fin_cases i <;>
      simp only [cross3, PiLp.toLp_apply] <;>
      exact ((h1 _).mul (h2 _)).sub ((h1 _).mul (h2 _))
  exact (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp (continuous_pi hcoord)

private theorem sinh_pos_of_pos {x : ℝ} (hx : 0 < x) : 0 < Real.sinh x := by
  rw [Real.sinh_eq]
  have h1 : 1 < Real.exp x := Real.one_lt_exp_iff.mpr hx
  have h2 : Real.exp (-x) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  linarith

private theorem coth_gt_one {x : ℝ} (hx : 0 < x) : 1 < coth x := by
  unfold coth
  have hs : 0 < Real.sinh x := sinh_pos_of_pos hx
  rw [one_lt_div hs, Real.sinh_eq, Real.cosh_eq]
  have he : 0 < Real.exp (-x) := Real.exp_pos _
  linarith

private theorem coth_sq_sub_one {x : ℝ} (hx : 0 < x) :
    coth x ^ 2 - 1 = (Real.sinh x)⁻¹ ^ 2 := by
  unfold coth
  have hs : Real.sinh x ≠ 0 := (sinh_pos_of_pos hx).ne'
  have hid := Real.cosh_sq_sub_sinh_sq x
  field_simp [hs]
  linarith

private theorem coth_hasDerivAt {x : ℝ} (hx : 0 < x) :
    HasDerivAt coth (-(coth x ^ 2 - 1)) x := by
  unfold coth
  have hs : Real.sinh x ≠ 0 := (sinh_pos_of_pos hx).ne'
  have h := (Real.hasDerivAt_cosh x).div (Real.hasDerivAt_sinh x) hs
  refine h.congr_deriv ?_
  have hid := Real.cosh_sq_sub_sinh_sq x
  field_simp [hs]
  nlinarith

private theorem coth_strictAntiOn : StrictAntiOn coth (Set.Ioi 0) := by
  refine strictAntiOn_of_deriv_neg (convex_Ioi 0) ?_ ?_
  · intro x hx
    exact (coth_hasDerivAt (Set.mem_Ioi.mp hx)).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Ioi] at hx
    have hx0 : 0 < x := Set.mem_Ioi.mp hx
    rw [(coth_hasDerivAt hx0).deriv, coth_sq_sub_one hx0]
    have hs : 0 < (Real.sinh x)⁻¹ ^ 2 := sq_pos_of_pos (inv_pos.mpr (sinh_pos_of_pos hx0))
    linarith

private theorem coth_le_one_add_inv {x : ℝ} (hx : 0 < x) : coth x ≤ 1 + x⁻¹ := by
  unfold coth
  rw [Real.cosh_eq, Real.sinh_eq]
  have hs : 0 < Real.exp x - Real.exp (-x) := by
    have h1 : 1 < Real.exp x := Real.one_lt_exp_iff.mpr hx
    have h2 : Real.exp (-x) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    linarith
  have hfrac : (Real.exp x + Real.exp (-x)) / 2 / ((Real.exp x - Real.exp (-x)) / 2) =
      1 + 2 / (Real.exp (2 * x) - 1) := by
    have h2 : Real.exp (2 * x) = Real.exp x ^ 2 := by
      rw [two_mul, Real.exp_add, sq]
    have hneg : Real.exp (-x) = (Real.exp x)⁻¹ := Real.exp_neg x
    have hexp_pos : 0 < Real.exp x := Real.exp_pos x
    have hden2 : Real.exp x ^ 2 - 1 ≠ 0 := by
      have : 1 < Real.exp (2 * x) := Real.one_lt_exp_iff.mpr (by linarith)
      rw [h2] at this
      linarith
    rw [h2, hneg]
    field_simp [hexp_pos.ne', hs.ne', hden2]
    ring
  rw [hfrac]
  have hexp_lb : 2 * x ≤ Real.exp (2 * x) - 1 := by
    have := Real.add_one_le_exp (2 * x)
    linarith
  have hdiv : 2 / (Real.exp (2 * x) - 1) ≤ x⁻¹ := by
    rw [div_le_iff₀ (by linarith : 0 < Real.exp (2 * x) - 1)]
    have h1 : x⁻¹ * (2 * x) = 2 := by field_simp [hx.ne']
    nlinarith [inv_pos.mpr hx]
  linarith

private theorem arccoth_pos {γ : ℝ} (hγ : 1 < γ) : 0 < arccoth γ := by
  unfold arccoth
  have h1 : 1 < (γ + 1) / (γ - 1) := by
    rw [one_lt_div (by linarith : 0 < γ - 1)]; linarith
  exact mul_pos (by norm_num) (Real.log_pos h1)

private theorem coth_arccoth {γ : ℝ} (hγ : 1 < γ) : coth (arccoth γ) = γ := by
  unfold coth arccoth
  rw [Real.cosh_eq, Real.sinh_eq]
  have hpos : 0 < (γ + 1) / (γ - 1) := div_pos (by linarith) (by linarith)
  set r := Real.sqrt ((γ + 1) / (γ - 1)) with hr_def
  have hr_pos : 0 < r := Real.sqrt_pos.mpr hpos
  have hr_sq : r ^ 2 = (γ + 1) / (γ - 1) := Real.sq_sqrt hpos.le
  have hexp : Real.exp ((1 / 2 : ℝ) * Real.log ((γ + 1) / (γ - 1))) = r := by
    rw [mul_comm, ← Real.rpow_def_of_pos hpos, ← Real.sqrt_eq_rpow]
  have hexp_neg : Real.exp (-((1 / 2 : ℝ) * Real.log ((γ + 1) / (γ - 1)))) = r⁻¹ := by
    rw [Real.exp_neg, hexp]
  rw [hexp, hexp_neg]
  have hsub : r - r⁻¹ ≠ 0 := by
    have hr1 : 1 < r := by
      rw [hr_def, Real.lt_sqrt zero_le_one, one_pow, one_lt_div (by linarith : 0 < γ - 1)]
      linarith
    have hinv : r⁻¹ < 1 := inv_lt_one_of_one_lt₀ hr1
    linarith
  have hγ1 : γ - 1 ≠ 0 := by linarith
  field_simp [hr_pos.ne', hsub]
  rw [hr_sq]
  field_simp [hγ1]
  ring

private theorem arccoth_hasDerivAt {γ : ℝ} (hγ : 1 < γ) :
    HasDerivAt arccoth (-(γ ^ 2 - 1)⁻¹) γ := by
  unfold arccoth
  have hden : γ - 1 ≠ 0 := by linarith
  have hpos : 0 < (γ + 1) / (γ - 1) := div_pos (by linarith) (by linarith)
  have hq : HasDerivAt (fun x : ℝ => (x + 1) / (x - 1)) (-2 / (γ - 1) ^ 2) γ := by
    have h1 := ((hasDerivAt_id γ).add_const 1).div ((hasDerivAt_id γ).sub_const 1) hden
    refine h1.congr_deriv ?_
    simp only [id_eq]; ring
  have hlog : HasDerivAt (fun x : ℝ => Real.log ((x + 1) / (x - 1)))
      ((-2 / (γ - 1) ^ 2) / ((γ + 1) / (γ - 1))) γ :=
    hq.log hpos.ne'
  have hmul := hlog.const_mul (1 / 2 : ℝ)
  refine hmul.congr_deriv ?_
  have hγ2 : γ ^ 2 - 1 ≠ 0 := by nlinarith
  have hγp : γ + 1 ≠ 0 := by linarith
  field_simp [hden, hγp, hγ2]
  ring

private theorem one_sub_sq_div_two_le_cos (x : ℝ) : 1 - x ^ 2 / 2 ≤ Real.cos x := by
  have hnonneg : ∀ y : ℝ, 0 ≤ y → 1 - y ^ 2 / 2 ≤ Real.cos y := by
    intro y hy
    have hsin : ∀ t ∈ Set.Icc (0 : ℝ) y, Real.sin t ≤ t := fun t ht => Real.sin_le ht.1
    let g : ℝ → ℝ := fun t => Real.cos t - (1 - t ^ 2 / 2)
    have hg_deriv : ∀ t ∈ Set.Icc (0 : ℝ) y, HasDerivAt g (t - Real.sin t) t := fun t _ => by
      have h1 := Real.hasDerivAt_cos t
      have h2 := (hasDerivAt_const t (1 : ℝ)).sub (((hasDerivAt_pow 2 t).div_const 2))
      refine (h1.sub h2).congr_deriv ?_
      ring
    have hg_mono : MonotoneOn g (Set.Icc 0 y) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 y)
        (fun t ht => (hg_deriv t ht).continuousAt.continuousWithinAt)
        (fun t ht => (hg_deriv t (interior_subset ht)).differentiableAt.differentiableWithinAt) ?_
      intro t ht
      rw [(hg_deriv t (interior_subset ht)).deriv]
      linarith [hsin t (interior_subset ht)]
    have h0 : g 0 ≤ g y := hg_mono ⟨le_rfl, hy⟩ ⟨hy, le_rfl⟩ hy
    simp only [g, Real.cos_zero, sq, zero_mul, zero_div, sub_zero, sub_self] at h0
    linarith
  rcases le_or_gt 0 x with hx | hx
  · exact hnonneg x hx
  · have := hnonneg (-x) (by linarith)
    rw [Real.cos_neg, neg_sq] at this
    exact this

/-! ### Part 2: Elementary Grönwall Lower Bound for `dγ/dt ≥ -K (γ - 1)` -/

/-- If `γ(t) ≥ 1` satisfies `0 ≥ dγ/dt ≥ -K (γ(t) - 1)` on `[0, T]` with `K ≥ 0`, then:
- `γ(0) = 1 → ∀ t ∈ [0, T], γ(t) = 1`, and
- `γ(0) > 1 → ∀ t ∈ [0, T], γ(t) > 1`. -/
private theorem gronwall_gamma_gt_one {T K : ℝ} (hT : 0 ≤ T) (_hK : 0 ≤ K)
    {γ γ' : ℝ → ℝ}
    (hγ_ge : ∀ t ∈ Set.Icc 0 T, 1 ≤ γ t)
    (hγ_deriv : ∀ t ∈ Set.Icc 0 T, HasDerivWithinAt γ (γ' t) (Set.Icc 0 T) t)
    (hγ'_nonpos : ∀ t ∈ Set.Icc 0 T, γ' t ≤ 0)
    (hγ'_lb : ∀ t ∈ Set.Icc 0 T, -K * (γ t - 1) ≤ γ' t) :
    (γ 0 = 1 → ∀ t ∈ Set.Icc 0 T, γ t = 1) ∧
    (1 < γ 0 → ∀ t ∈ Set.Icc 0 T, 1 < γ t) := by
  have hγ_cont : ContinuousOn γ (Set.Icc 0 T) := fun t ht => (hγ_deriv t ht).continuousWithinAt
  have hanti : AntitoneOn γ (Set.Icc 0 T) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 T) hγ_cont
      (fun t ht => (hγ_deriv t (interior_subset ht)).differentiableWithinAt.mono interior_subset) ?_
    intro t ht
    have hmem : t ∈ Set.Icc 0 T := interior_subset ht
    have hnhds : Set.Icc 0 T ∈ 𝓝 t := by
      rw [interior_Icc] at ht; exact Icc_mem_nhds ht.1 ht.2
    rw [(hγ_deriv t hmem).hasDerivAt hnhds |>.deriv]
    exact hγ'_nonpos t hmem
  constructor
  · intro h0 t ht
    have hle : γ t ≤ γ 0 := hanti ⟨le_rfl, hT⟩ ht ht.1
    linarith [hγ_ge t ht]
  · intro h0 t ht
    let ψ : ℝ → ℝ := fun s => Real.exp (K * s) * (γ s - 1)
    have hψ_deriv : ∀ s ∈ Set.Icc 0 T,
        HasDerivWithinAt ψ (Real.exp (K * s) * (K * (γ s - 1) + γ' s)) (Set.Icc 0 T) s := by
      intro s hs
      have he : HasDerivWithinAt (fun u => Real.exp (K * u)) (K * Real.exp (K * s)) (Set.Icc 0 T) s := by
        have h1 := ((hasDerivAt_id s).const_mul K).exp.hasDerivWithinAt (s := Set.Icc 0 T)
        refine h1.congr_deriv ?_; simp only [id_eq]; ring
      have hmul := he.mul ((hγ_deriv s hs).sub_const 1)
      refine hmul.congr_deriv ?_; ring
    have hψ_mono : MonotoneOn ψ (Set.Icc 0 T) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 T)
        (fun s hs => (hψ_deriv s hs).continuousWithinAt)
        (fun s hs => (hψ_deriv s (interior_subset hs)).differentiableWithinAt.mono interior_subset) ?_
      intro s hs
      have hmem : s ∈ Set.Icc 0 T := interior_subset hs
      have hnhds : Set.Icc 0 T ∈ 𝓝 s := by
        rw [interior_Icc] at hs; exact Icc_mem_nhds hs.1 hs.2
      rw [(hψ_deriv s hmem).hasDerivAt hnhds |>.deriv]
      exact mul_nonneg (Real.exp_pos _).le (by linarith [hγ'_lb s hmem])
    have hge : ψ 0 ≤ ψ t := hψ_mono ⟨le_rfl, hT⟩ ht ht.1
    simp only [ψ, mul_zero, Real.exp_zero, one_mul] at hge
    have hexp_pos : 0 < Real.exp (K * t) := Real.exp_pos _
    have hsub_pos : 0 < γ t - 1 := by nlinarith
    linarith

/-! ### Part 3: Proof of Theorem 3(c) (Driven Supercritical Cooling Dwell-Length Ceiling) -/

theorem theorem_3c_driven_dwell_ceiling_proof
    (P : PhysParams) {R E₀ t₀ t₁ γ_star : ℝ} (hR : 0 < R) (hE₀ : 0 < E₀)
    {E B : Vec3 → ℝ → Vec3} {x p : ℝ → Vec3}
    (hsol : IsModel1Solution P E B t₀ t₁ x p)
    (hball : ∀ t ∈ Set.Icc t₀ t₁, ‖x t‖ ≤ R)
    (hE : ∀ t ∈ Set.Icc t₀ t₁, ‖E (x t) t‖ ≤ E₀)
    (hγ_star : invOnIci PhiHat ((gamma_curv P E₀ R) ^ 4) < γ_star)
    (hstay : ∀ t ∈ Set.Icc t₀ t₁, γ_star ≤ lorentzGamma P (p t)) :
    let calE := |P.q| * E₀ / (P.m * P.c ^ 2)
    let d := (lorentzGamma P (p t₀) - γ_star) / calE
    let Λ := PhiHat γ_star / (gamma_curv P E₀ R) ^ 4
    1 < Λ ∧
    (∫ t in t₀..t₁, ‖vVec P (p t)‖) ≤ L_dwell R d Λ := by
  intro calE d Λ
  have hG_pos : 0 < gamma_curv P E₀ R := P.gamma_curv_pos hE₀ hR
  have hG4_pos : 0 < (gamma_curv P E₀ R) ^ 4 := pow_pos hG_pos 4
  have hcalE_pos : 0 < calE := by
    dsimp only [calE]
    have hq := P.q_abs_pos; have hm := P.hm; have hc := P.hc
    positivity
  have hinv_spec := (theorem_1_phiHat_bijection_proof).2.2.2.2.2.1 ((gamma_curv P E₀ R) ^ 4) hG4_pos.le
  have hγ_star_gt1 : 1 < γ_star := lt_of_le_of_lt hinv_spec.2 hγ_star
  have hPhi_lt : (gamma_curv P E₀ R) ^ 4 < PhiHat γ_star := by
    rw [← hinv_spec.1]
    exact PhiHat_strictMonoOn hinv_spec.2 hγ_star_gt1.le hγ_star
  have hΛ_gt1 : 1 < Λ := by
    dsimp only [Λ]
    exact (one_lt_div hG4_pos).mpr hPhi_lt
  have hd_nonneg : 0 ≤ d := by
    dsimp only [d]
    have h0 := hstay t₀ ⟨le_rfl, hsol.ht⟩
    exact div_nonneg (by linarith) hcalE_pos.le
  refine ⟨hΛ_gt1, ?_⟩
  set L := ∫ t in t₀..t₁, ‖vVec P (p t)‖
  have h2R_lt_dwell : 2 * R < L_dwell R d Λ := by
    unfold L_dwell
    have hΛm1 : 0 < Λ - 1 := by linarith
    rw [lt_div_iff₀ (by linarith : 0 < 2 * (Λ - 1))]
    have hdisc_eq : (d + 4 * Λ * R) ^ 2 - 16 * Λ * (Λ - 1) * R ^ 2 =
        d ^ 2 + 8 * Λ * R * d + 16 * Λ * R ^ 2 := by ring
    rw [hdisc_eq]
    have hsq_lt : (4 * R) ^ 2 < d ^ 2 + 8 * Λ * R * d + 16 * Λ * R ^ 2 := by
      have h1 : (4 * R) ^ 2 < 16 * Λ * R ^ 2 := by nlinarith [sq_pos_of_pos hR]
      have h2 : 0 ≤ 8 * Λ * R * d := by positivity
      nlinarith [sq_nonneg d]
    have hsqrt_gt : 4 * R < Real.sqrt (d ^ 2 + 8 * Λ * R * d + 16 * Λ * R ^ 2) := by
      rw [Real.lt_sqrt (by linarith)]
      exact hsq_lt
    nlinarith
  rcases le_or_gt L (2 * R) with hL_le | hL_gt
  · exact hL_le.trans h2R_lt_dwell.le
  · have ht_lt : t₀ < t₁ := by
      rcases eq_or_lt_of_le hsol.ht with rfl | hlt
      · exfalso
        have hL0 : L = 0 := by simp [L]
        linarith
      · exact hlt
    have hβ_pos : ∀ t ∈ Set.Icc t₀ t₁, 0 < betaMag P (p t) := fun t ht =>
      (betaMag_pos_iff P (p t)).mpr (lt_of_lt_of_le hγ_star_gt1 (hstay t ht))
    let p' : ℝ → Vec3 := fun t =>
      P.q • (E (x t) t + cross3 (vVec P (p t)) (B (x t) t)) -
        (P_rad P (E (x t) t) (B (x t) t) (p t) / P.c ^ 2) • vVec P (p t)
    have hp_cont : ContinuousOn p (Set.Icc t₀ t₁) := hsol.hp_c1.continuousOn
    have hγ_cont : ContinuousOn (fun t => lorentzGamma P (p t)) (Set.Icc t₀ t₁) := by
      have h1 : ContinuousOn (fun t => ‖uVec P (p t)‖) (Set.Icc t₀ t₁) :=
        continuous_norm.comp_continuousOn (hp_cont.const_smul (1 / (P.m * P.c)))
      exact Real.continuous_sqrt.comp_continuousOn (continuousOn_const.add (h1.pow 2))
    have hv_cont : ContinuousOn (fun t => vVec P (p t)) (Set.Icc t₀ t₁) := by
      have hcoeff : ContinuousOn (fun t => (1 : ℝ) / (lorentzGamma P (p t) * P.m)) (Set.Icc t₀ t₁) :=
        continuousOn_const.div (hγ_cont.mul continuousOn_const) fun t _ =>
          mul_ne_zero (lorentzGamma_pos P (p t)).ne' P.hm.ne'
      exact hcoeff.smul hp_cont
    have hβ_cont : ContinuousOn (fun t => betaVec P (p t)) (Set.Icc t₀ t₁) :=
      hv_cont.const_smul (1 / P.c)
    have hcross_cont : ∀ {f g : ℝ → Vec3}, ContinuousOn f (Set.Icc t₀ t₁) →
        ContinuousOn g (Set.Icc t₀ t₁) →
        ContinuousOn (fun t => cross3 (f t) (g t)) (Set.Icc t₀ t₁) := fun hf hg =>
      continuous_cross3.comp_continuousOn (hf.prodMk hg)
    have hPrad_cont : ContinuousOn (fun t => P_rad P (E (x t) t) (B (x t) t) (p t)) (Set.Icc t₀ t₁) := by
      unfold P_rad wEffSq lorentzField
      have hfl : ContinuousOn (fun t => E (x t) t + cross3 (betaVec P (p t)) (P.c • B (x t) t)) (Set.Icc t₀ t₁) :=
        hsol.hE_cont.add (hcross_cont hβ_cont (hsol.hB_cont.const_smul P.c))
      have hw : ContinuousOn (fun t => ‖E (x t) t + cross3 (betaVec P (p t)) (P.c • B (x t) t)‖ ^ 2 -
          (inner ℝ (E (x t) t) (betaVec P (p t))) ^ 2) (Set.Icc t₀ t₁) :=
        ((continuous_norm.comp_continuousOn hfl).pow 2).sub ((hsol.hE_cont.inner hβ_cont).pow 2)
      exact (continuousOn_const.mul (hγ_cont.pow 2)).mul hw
    have hp'_cont : ContinuousOn p' (Set.Icc t₀ t₁) := by
      dsimp only [p']
      exact ((hsol.hE_cont.add (hcross_cont hv_cont hsol.hB_cont)).const_smul P.q).sub
        ((hPrad_cont.div_const (P.c ^ 2)).smul hv_cont)
    -- Apply arc-length reparametrization with κ_D = 0
    obtain ⟨hL_pos, hcurv_all⟩ :=
      arclength_reparam_ball_curv_shifted P hR ht_lt hball hsol.hx_deriv hsol.hp_deriv hp'_cont hβ_pos
    have hcurv0 := hcurv_all 0 le_rfl (by norm_num)
    simp only [zero_mul, sub_zero, one_mul, sub_zero] at hcurv0
    let u : ℝ → Vec3 := fun t => ‖p t‖⁻¹ • p t
    let u' : ℝ → Vec3 := fun t => ‖p t‖⁻¹ • (p' t - (inner ℝ (p' t) (u t)) • u t)
    let κ : ℝ → ℝ := fun t => ‖u' t‖ / ‖vVec P (p t)‖
    -- Pointwise bound on dγ/dt
    let γ' : ℝ → ℝ := fun t =>
      (P.q / (P.m * P.c)) * inner ℝ (E (x t) t) (betaVec P (p t)) -
        (betaMag P (p t)) ^ 2 * P_rad P (E (x t) t) (B (x t) t) (p t) / (P.m * P.c ^ 2)
    have hγ_deriv : ∀ t ∈ Set.Ioo t₀ t₁, HasDerivAt (fun s => lorentzGamma P (p s)) (γ' t) t := fun t ht =>
      (model1_gamma_deriv P hsol (Set.Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
    have hγ'_cont : ContinuousOn γ' (Set.Icc t₀ t₁) := by
      dsimp only [γ']
      have hβm_cont : ContinuousOn (fun t => betaMag P (p t)) (Set.Icc t₀ t₁) :=
        continuous_norm.comp_continuousOn hβ_cont
      exact (continuousOn_const.mul (hsol.hE_cont.inner hβ_cont)).sub
        (((hβm_cont.pow 2).mul hPrad_cont).div_const (P.m * P.c ^ 2))
    have hftc : (∫ t in t₀..t₁, γ' t) = lorentzGamma P (p t₁) - lorentzGamma P (p t₀) :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht_lt.le hγ_cont hγ_deriv
        (hγ'_cont.intervalIntegrable_of_Icc ht_lt.le)
    have hκ_max : ∀ t ∈ Set.Icc t₀ t₁, max (κ t) 0 = κ t := fun t _ =>
      max_eq_left (div_nonneg (norm_nonneg _) (norm_nonneg _))
    have hγ'_ub : ∀ t ∈ Set.Icc t₀ t₁,
        γ' t ≤ calE * ‖vVec P (p t)‖ - Λ * calE * R ^ 2 * ((max (κ t) 0) ^ 2 * ‖vVec P (p t)‖) := by
      intro t ht
      rw [hκ_max t ht]
      have hβt : 0 < betaMag P (p t) := hβ_pos t ht
      have hγt_ge : γ_star ≤ lorentzGamma P (p t) := hstay t ht
      have hγt_pos : 0 < lorentzGamma P (p t) := lorentzGamma_pos P (p t)
      -- Drive term bound
      have hdrive : (P.q / (P.m * P.c)) * inner ℝ (E (x t) t) (betaVec P (p t)) ≤ calE * ‖vVec P (p t)‖ := by
        have h1 : |inner ℝ (E (x t) t) (betaVec P (p t))| ≤ E₀ * betaMag P (p t) :=
          (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hE t ht) (norm_nonneg _))
        have h2 : |(P.q / (P.m * P.c)) * inner ℝ (E (x t) t) (betaVec P (p t))| ≤ calE * ‖vVec P (p t)‖ := by
          rw [abs_mul, abs_div, abs_of_pos (mul_pos P.hm P.hc), norm_vVec_eq]
          dsimp only [calE]
          have hhc := P.hc.ne'; have hhm := P.hm.ne'; have hmc : 0 ≤ |P.q| / (P.m * P.c) := by
            have := P.hm; have := P.hc; positivity
          calc |P.q| / (P.m * P.c) * |inner ℝ (E (x t) t) (betaVec P (p t))|
            _ ≤ |P.q| / (P.m * P.c) * (E₀ * betaMag P (p t)) :=
                mul_le_mul_of_nonneg_left h1 hmc
            _ = |P.q| * E₀ / (P.m * P.c ^ 2) * (P.c * betaMag P (p t)) := by field_simp [hhc, hhm]
        exact (le_abs_self _).trans h2
      -- Drag term lower bound
      have hp_nz : p t ≠ 0 := (p_ne_zero_iff P (p t)).mpr hβt
      have hu_eq : u t = (betaMag P (p t))⁻¹ • betaVec P (p t) := unit_p_eq_unit_beta P (p t) hp_nz
      have hκ_eq : κ t = |P.q| * ‖E (x t) t - (inner ℝ (E (x t) t) (u t)) • u t +
          cross3 (betaVec P (p t)) (P.c • B (x t) t)‖ /
          (lorentzGamma P (p t) * P.m * P.c ^ 2 * (betaMag P (p t)) ^ 2) := by
        dsimp only [κ, u', p']
        rw [hu_eq]
        exact curvature_eq_wPerp_collinear_drag P (E (x t) t) (B (x t) t) (p t)
          (P_rad P (E (x t) t) (B (x t) t) (p t) / P.c ^ 2) hβt
      have hw_ge : ‖E (x t) t - (inner ℝ (E (x t) t) (u t)) • u t +
          cross3 (betaVec P (p t)) (P.c • B (x t) t)‖ ^ 2 ≤ wEffSq P (E (x t) t) (B (x t) t) (p t) := by
        rw [hu_eq]
        exact wEffSq_ge_wPerp_sq P (E (x t) t) (B (x t) t) (p t) hβt
      have hPhi_ge : PhiHat γ_star ≤ PhiHat (lorentzGamma P (p t)) :=
        PhiHat_strictMonoOn.monotoneOn hγ_star_gt1.le (one_le_lorentzGamma P (p t)) hγt_ge
      have hPhi_eq : PhiHat (lorentzGamma P (p t)) = (lorentzGamma P (p t)) ^ 4 * (betaMag P (p t)) ^ 5 :=
        PhiHat_eq_gamma_pow_four_mul_beta_pow_five P (p t)
      have hdrag_lb : Λ * calE * R ^ 2 * ((κ t) ^ 2 * ‖vVec P (p t)‖) ≤
          (betaMag P (p t)) ^ 2 * P_rad P (E (x t) t) (B (x t) t) (p t) / (P.m * P.c ^ 2) := by
        have hΛ_eq : Λ * calE * R ^ 2 = (2 * P.r_q / 3) * PhiHat γ_star := by
          dsimp only [Λ, calE]
          rw [P.γ_curv_pow_four_eq_calE hE₀.le hR.le]
          have hcalE_ne := hcalE_pos.ne'; have hRne := hR.ne'; have hrne := P.r_q_pos.ne'
          have hqne := P.q_abs_pos.ne'; have hmne := P.hm.ne'; have hcne := P.hc.ne'
          have hEne := hE₀.ne'
          field_simp [hcalE_ne, hRne, hrne, hqne, hmne, hcne, hEne]
        rw [hΛ_eq, hκ_eq, norm_vVec_eq]
        unfold P_rad
        rw [P.τ₀_eq_two_thirds_r_q_div_c]
        have hq2 : P.q ^ 2 = |P.q| ^ 2 := (sq_abs P.q).symm
        have hmul_eq : (2 * P.r_q / 3) * PhiHat (lorentzGamma P (p t)) *
            ((|P.q| * ‖E (x t) t - (inner ℝ (E (x t) t) (u t)) • u t +
                cross3 (betaVec P (p t)) (P.c • B (x t) t)‖ /
              (lorentzGamma P (p t) * P.m * P.c ^ 2 * (betaMag P (p t)) ^ 2)) ^ 2 *
              (P.c * betaMag P (p t))) =
            (betaMag P (p t)) ^ 2 *
              ((2 / 3 : ℝ) * (P.r_q / P.c) * (P.q ^ 2 / P.m) * (lorentzGamma P (p t)) ^ 2 *
                ‖E (x t) t - (inner ℝ (E (x t) t) (u t)) • u t +
                  cross3 (betaVec P (p t)) (P.c • B (x t) t)‖ ^ 2) / (P.m * P.c ^ 2) := by
          rw [hPhi_eq, hq2]
          have hm := P.hm.ne'; have hc := P.hc.ne'; have hγne := hγt_pos.ne'; have hβne := hβt.ne'
          field_simp [hm, hc, hγne, hβne]
        calc (2 * P.r_q / 3) * PhiHat γ_star *
              ((|P.q| * ‖E (x t) t - (inner ℝ (E (x t) t) (u t)) • u t +
                  cross3 (betaVec P (p t)) (P.c • B (x t) t)‖ /
                (lorentzGamma P (p t) * P.m * P.c ^ 2 * (betaMag P (p t)) ^ 2)) ^ 2 *
                (P.c * betaMag P (p t)))
          _ ≤ (2 * P.r_q / 3) * PhiHat (lorentzGamma P (p t)) *
              ((|P.q| * ‖E (x t) t - (inner ℝ (E (x t) t) (u t)) • u t +
                  cross3 (betaVec P (p t)) (P.c • B (x t) t)‖ /
                (lorentzGamma P (p t) * P.m * P.c ^ 2 * (betaMag P (p t)) ^ 2)) ^ 2 *
                (P.c * betaMag P (p t))) := by
              have hrq := P.r_q_pos; have hhc := P.hc; have hhm := P.hm
              have hnn : 0 ≤ (|P.q| * ‖E (x t) t - (inner ℝ (E (x t) t) (u t)) • u t +
                  cross3 (betaVec P (p t)) (P.c • B (x t) t)‖ /
                (lorentzGamma P (p t) * P.m * P.c ^ 2 * (betaMag P (p t)) ^ 2)) ^ 2 *
                (P.c * betaMag P (p t)) := by positivity
              exact mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hPhi_ge (by positivity)) hnn
          _ = (betaMag P (p t)) ^ 2 *
              ((2 / 3 : ℝ) * (P.r_q / P.c) * (P.q ^ 2 / P.m) * (lorentzGamma P (p t)) ^ 2 *
                ‖E (x t) t - (inner ℝ (E (x t) t) (u t)) • u t +
                  cross3 (betaVec P (p t)) (P.c • B (x t) t)‖ ^ 2) / (P.m * P.c ^ 2) := hmul_eq
          _ ≤ (betaMag P (p t)) ^ 2 *
              ((2 / 3 : ℝ) * (P.r_q / P.c) * (P.q ^ 2 / P.m) * (lorentzGamma P (p t)) ^ 2 *
                wEffSq P (E (x t) t) (B (x t) t) (p t)) / (P.m * P.c ^ 2) := by
              have hrq := P.r_q_pos; have hm := P.hm; have hc := P.hc
              gcongr
      dsimp only [γ']
      linarith
    -- Integrate the pointwise bound
    have hspd_cont : ContinuousOn (fun t => ‖vVec P (p t)‖) (Set.Icc t₀ t₁) :=
      continuous_norm.comp_continuousOn hv_cont
    have hκ_cont : ContinuousOn κ (Set.Icc t₀ t₁) := by
      have hp_nz : ∀ t ∈ Set.Icc t₀ t₁, p t ≠ 0 := fun t ht => (p_ne_zero_iff P (p t)).mpr (hβ_pos t ht)
      have hinv : ContinuousOn (fun t => ‖p t‖⁻¹) (Set.Icc t₀ t₁) :=
        (continuous_norm.comp_continuousOn hp_cont).inv₀ fun t ht => norm_ne_zero_iff.mpr (hp_nz t ht)
      have hu_cont : ContinuousOn u (Set.Icc t₀ t₁) := hinv.smul hp_cont
      have hu'_cont : ContinuousOn u' (Set.Icc t₀ t₁) :=
        hinv.smul (hp'_cont.sub ((ContinuousOn.inner (𝕜 := ℝ) hp'_cont hu_cont).smul hu_cont))
      exact (continuous_norm.comp_continuousOn hu'_cont).div hspd_cont fun t ht => by
        rw [norm_vVec_eq]; exact (mul_pos P.hc (hβ_pos t ht)).ne'
    have hκ2v_cont : ContinuousOn (fun t => (max (κ t) 0) ^ 2 * ‖vVec P (p t)‖) (Set.Icc t₀ t₁) :=
      ((hκ_cont.sup continuousOn_const).pow 2).mul hspd_cont
    have hspd_int : IntervalIntegrable (fun t => ‖vVec P (p t)‖) MeasureTheory.volume t₀ t₁ :=
      hspd_cont.intervalIntegrable_of_Icc ht_lt.le
    have hκ2v_int : IntervalIntegrable (fun t => (max (κ t) 0) ^ 2 * ‖vVec P (p t)‖)
        MeasureTheory.volume t₀ t₁ := hκ2v_cont.intervalIntegrable_of_Icc ht_lt.le
    have hint_ub : lorentzGamma P (p t₁) - lorentzGamma P (p t₀) ≤
        calE * L - Λ * calE * R ^ 2 * (∫ t in t₀..t₁, (max (κ t) 0) ^ 2 * ‖vVec P (p t)‖) := by
      rw [← hftc]
      have hmono := intervalIntegral.integral_mono_on ht_lt.le
        (hγ'_cont.intervalIntegrable_of_Icc ht_lt.le)
        ((hspd_int.const_mul calE).sub (hκ2v_int.const_mul (Λ * calE * R ^ 2)))
        hγ'_ub
      rw [intervalIntegral.integral_sub (hspd_int.const_mul calE)
            (hκ2v_int.const_mul (Λ * calE * R ^ 2)),
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hmono
      exact hmono
    have hmaxL : max (L - 2 * R) 0 = L - 2 * R := max_eq_left (by linarith)
    rw [hmaxL] at hcurv0
    have hγ1_ge : γ_star ≤ lorentzGamma P (p t₁) := hstay t₁ ⟨ht_lt.le, le_rfl⟩
    have hkey : γ_star - lorentzGamma P (p t₀) ≤
        calE * L - Λ * calE * R ^ 2 * ((L - 2 * R) ^ 2 / (L * R ^ 2)) := by
      have hmul : Λ * calE * R ^ 2 * ((L - 2 * R) ^ 2 / (L * R ^ 2)) ≤
          Λ * calE * R ^ 2 * (∫ t in t₀..t₁, (max (κ t) 0) ^ 2 * ‖vVec P (p t)‖) :=
        mul_le_mul_of_nonneg_left hcurv0 (by positivity)
      linarith
    -- Reduce to quadratic inequality (Λ - 1) L^2 - (d + 4 Λ R) L + 4 Λ R^2 ≤ 0
    have hquad : (Λ - 1) * L ^ 2 - (d + 4 * Λ * R) * L + 4 * Λ * R ^ 2 ≤ 0 := by
      have hsimp : calE * L - Λ * calE * R ^ 2 * ((L - 2 * R) ^ 2 / (L * R ^ 2)) =
          calE * (L - Λ * (L - 2 * R) ^ 2 / L) := by
        field_simp [hL_pos.ne', hR.ne']
      rw [hsimp] at hkey
      have hdiv : -d ≤ L - Λ * (L - 2 * R) ^ 2 / L := by
        dsimp only [d]
        rw [← neg_div, div_le_iff₀ hcalE_pos]
        linarith
      have hmulL := mul_le_mul_of_nonneg_left hdiv hL_pos.le
      have hmul_rhs : L * (L - Λ * (L - 2 * R) ^ 2 / L) = L ^ 2 - Λ * (L - 2 * R) ^ 2 := by
        rw [mul_sub, mul_div_cancel₀ _ hL_pos.ne']; ring
      rw [hmul_rhs] at hmulL
      nlinarith
    -- Complete the square to deduce L ≤ L_dwell R d Λ
    unfold L_dwell
    have hΛm1 : 0 < Λ - 1 := by linarith
    rw [le_div_iff₀ (by linarith : 0 < 2 * (Λ - 1))]
    have hdisc_nn : 0 ≤ (d + 4 * Λ * R) ^ 2 - 16 * Λ * (Λ - 1) * R ^ 2 := by
      have : (d + 4 * Λ * R) ^ 2 - 16 * Λ * (Λ - 1) * R ^ 2 =
          d ^ 2 + 8 * Λ * R * d + 16 * Λ * R ^ 2 := by ring
      rw [this]; positivity
    have hsq_le : (2 * (Λ - 1) * L - (d + 4 * Λ * R)) ^ 2 ≤
        (d + 4 * Λ * R) ^ 2 - 16 * Λ * (Λ - 1) * R ^ 2 := by
      have hexp : (2 * (Λ - 1) * L - (d + 4 * Λ * R)) ^ 2 -
          ((d + 4 * Λ * R) ^ 2 - 16 * Λ * (Λ - 1) * R ^ 2) =
          4 * (Λ - 1) * ((Λ - 1) * L ^ 2 - (d + 4 * Λ * R) * L + 4 * Λ * R ^ 2) := by ring
      have hmul := mul_nonpos_of_nonneg_of_nonpos (by linarith : 0 ≤ 4 * (Λ - 1)) hquad
      linarith
    have hsqrt_le : 2 * (Λ - 1) * L - (d + 4 * Λ * R) ≤
        Real.sqrt ((d + 4 * Λ * R) ^ 2 - 16 * Λ * (Λ - 1) * R ^ 2) := by
      calc 2 * (Λ - 1) * L - (d + 4 * Λ * R)
        _ ≤ |2 * (Λ - 1) * L - (d + 4 * Λ * R)| := le_abs_self _
        _ = Real.sqrt ((2 * (Λ - 1) * L - (d + 4 * Λ * R)) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
        _ ≤ Real.sqrt ((d + 4 * Λ * R) ^ 2 - 16 * Λ * (Λ - 1) * R ^ 2) := Real.sqrt_le_sqrt hsq_le
    linarith

/-! ### Part 4: Proof of Theorem 3(b) (Model 1 Pure-Magnetic Geometric Cooling) -/

theorem theorem_3b_geometric_cooling_proof
    (P : PhysParams) {R T : ℝ} (hR : 0 < R)
    {B : Vec3 → ℝ → Vec3} {x p : ℝ → Vec3}
    (hsol : IsModel1Solution P (fun _ _ => 0) B 0 T x p)
    (hball : ∀ t ∈ Set.Icc 0 T, ‖x t‖ ≤ R) :
    let L := ∫ t in (0 : ℝ)..T, ‖vVec P (p t)‖
    (lorentzGamma P (p 0) = 1 →
      (∀ t ∈ Set.Icc 0 T, lorentzGamma P (p t) = 1) ∧ L = 0) ∧
    (1 < lorentzGamma P (p 0) →
      (∀ t ∈ Set.Icc 0 T, 1 < lorentzGamma P (p t)) ∧
      (2 * R < L →
        lorentzGamma P (p T) ≤
          Real.sqrt (1 + (((lorentzGamma P (p 0)) ^ 2 - 1) ^ (-(3 : ℝ) / 2) +
            2 * P.r_q * (L - 2 * R) ^ 2 / (L * R ^ 2)) ^ (-(2 : ℝ) / 3)) ∧
        Real.sqrt (1 + (((lorentzGamma P (p 0)) ^ 2 - 1) ^ (-(3 : ℝ) / 2) +
            2 * P.r_q * (L - 2 * R) ^ 2 / (L * R ^ 2)) ^ (-(2 : ℝ) / 3)) ≤
          Real.sqrt (1 + (L * R ^ 2 / (2 * P.r_q * (L - 2 * R) ^ 2)) ^ ((2 : ℝ) / 3)))) := by
  intro L
  -- Pure-magnetic Model 1 energy derivative: dγ/dt = -β² P_rad / (m c²)
  let γ' : ℝ → ℝ := fun t =>
    -(betaMag P (p t)) ^ 2 * P_rad P 0 (B (x t) t) (p t) / (P.m * P.c ^ 2)
  have hγ_deriv : ∀ t ∈ Set.Icc 0 T,
      HasDerivWithinAt (fun s => lorentzGamma P (p s)) (γ' t) (Set.Icc 0 T) t := fun t ht => by
    have h := model1_gamma_deriv P hsol ht
    refine h.congr_deriv ?_
    simp only [inner_zero_left, mul_zero, zero_sub, γ']
    ring
  have hγ'_nonpos : ∀ t ∈ Set.Icc 0 T, γ' t ≤ 0 := fun t _ => by
    dsimp only [γ']
    have hPr := P_rad_nonneg P 0 (B (x t) t) (p t)
    have hm := P.hm; have hc := P.hc
    have h1 : 0 ≤ (betaMag P (p t)) ^ 2 * P_rad P 0 (B (x t) t) (p t) / (P.m * P.c ^ 2) := by
      positivity
    rw [neg_mul, neg_div]
    linarith
  -- Boundedness of ‖B (x t) t‖ on compact [0, T]
  obtain ⟨MB, hMB⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := T)).exists_bound_of_continuousOn hsol.hB_cont
  set M := max MB 0
  have hM_nn : 0 ≤ M := le_max_right _ _
  have hB_le : ∀ t ∈ Set.Icc 0 T, ‖B (x t) t‖ ≤ M := fun t ht => (hMB t ht).trans (le_max_left _ _)
  -- γ(t) ≤ γ(0) on [0, T] since γ' ≤ 0
  have hγ_cont : ContinuousOn (fun t => lorentzGamma P (p t)) (Set.Icc 0 T) := fun t ht =>
    (hγ_deriv t ht).continuousWithinAt
  have hγ_anti : AntitoneOn (fun t => lorentzGamma P (p t)) (Set.Icc 0 T) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 T) hγ_cont
      (fun t ht => (hγ_deriv t (interior_subset ht)).differentiableWithinAt.mono interior_subset) ?_
    intro t ht
    have hmem := interior_subset ht
    rw [interior_Icc] at ht
    rw [(hγ_deriv t hmem).hasDerivAt (Icc_mem_nhds ht.1 ht.2) |>.deriv]
    exact hγ'_nonpos t hmem
  -- Grönwall lower bound γ'(t) ≥ -K * (γ(t) - 1)
  set K := P.τ₀ * (P.q / P.m) ^ 2 * (lorentzGamma P (p 0) + 1) * M ^ 2
  have hK_nn : 0 ≤ K := by
    have hτ := P.τ₀_pos; have hγ0 := lorentzGamma_pos P (p 0)
    positivity
  have hγ'_lb : ∀ t ∈ Set.Icc 0 T, -K * (lorentzGamma P (p t) - 1) ≤ γ' t := by
    intro t ht
    have hγt_le : lorentzGamma P (p t) ≤ lorentzGamma P (p 0) := hγ_anti ⟨le_rfl, hsol.ht⟩ ht ht.1
    have hγt_ge1 : 1 ≤ lorentzGamma P (p t) := one_le_lorentzGamma P (p t)
    have hγt_pos : 0 < lorentzGamma P (p t) := lorentzGamma_pos P (p t)
    have hw_le : wEffSq P 0 (B (x t) t) (p t) ≤ (betaMag P (p t)) ^ 2 * (P.c * M) ^ 2 := by
      unfold wEffSq lorentzField
      simp only [zero_add, inner_zero_left, zero_pow two_ne_zero, sub_zero]
      have h1 : ‖cross3 (betaVec P (p t)) (P.c • B (x t) t)‖ ≤
          betaMag P (p t) * (P.c * M) := by
        calc ‖cross3 (betaVec P (p t)) (P.c • B (x t) t)‖
          _ ≤ ‖betaVec P (p t)‖ * ‖P.c • B (x t) t‖ := norm_cross3_le _ _
          _ = betaMag P (p t) * (P.c * ‖B (x t) t‖) := by
              rw [norm_smul, Real.norm_eq_abs, abs_of_pos P.hc]; rfl
          _ ≤ betaMag P (p t) * (P.c * M) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hB_le t ht) P.hc.le) (norm_nonneg _)
      have hnn_rhs : 0 ≤ betaMag P (p t) * (P.c * M) :=
        mul_nonneg (norm_nonneg _) (mul_nonneg P.hc.le hM_nn)
      have := sq_le_sq' (by linarith [norm_nonneg (cross3 (betaVec P (p t)) (P.c • B (x t) t))]) h1
      simpa [mul_pow] using this
    have hβ_le1 : (betaMag P (p t)) ^ 2 ≤ 1 := by
      rw [betaMag_sq]; linarith [sq_nonneg (lorentzGamma P (p t))⁻¹]
    have hγβ_sq : (lorentzGamma P (p t)) ^ 2 * (betaMag P (p t)) ^ 2 = (lorentzGamma P (p t)) ^ 2 - 1 := by
      rw [betaMag_sq]; field_simp [hγt_pos.ne']
    have hbound : (betaMag P (p t)) ^ 2 * P_rad P 0 (B (x t) t) (p t) / (P.m * P.c ^ 2) ≤
        K * (lorentzGamma P (p t) - 1) := by
      unfold P_rad
      have hτ := P.τ₀_pos; have hm := P.hm; have hc := P.hc
      calc (betaMag P (p t)) ^ 2 *
            (P.τ₀ * (P.q ^ 2 / P.m) * (lorentzGamma P (p t)) ^ 2 * wEffSq P 0 (B (x t) t) (p t)) /
            (P.m * P.c ^ 2)
        _ ≤ 1 * (P.τ₀ * (P.q ^ 2 / P.m) * (lorentzGamma P (p t)) ^ 2 *
              ((betaMag P (p t)) ^ 2 * (P.c * M) ^ 2)) / (P.m * P.c ^ 2) := by
            have h1 : (betaMag P (p t)) ^ 2 *
                (P.τ₀ * (P.q ^ 2 / P.m) * (lorentzGamma P (p t)) ^ 2 * wEffSq P 0 (B (x t) t) (p t)) ≤
                1 * (P.τ₀ * (P.q ^ 2 / P.m) * (lorentzGamma P (p t)) ^ 2 *
                  ((betaMag P (p t)) ^ 2 * (P.c * M) ^ 2)) := by
              have hnn1 : 0 ≤ P.τ₀ * (P.q ^ 2 / P.m) * (lorentzGamma P (p t)) ^ 2 := by positivity
              have hnn2 : 0 ≤ (betaMag P (p t)) ^ 2 := sq_nonneg _
              have hstep1 := mul_le_mul_of_nonneg_left hw_le hnn1
              have hstep2 := mul_le_mul hβ_le1 hstep1 (mul_nonneg hnn1 (wEffSq_nonneg P 0 (B (x t) t) (p t))) zero_le_one
              exact hstep2
            exact div_le_div_of_nonneg_right h1 (by positivity)
        _ = P.τ₀ * (P.q / P.m) ^ 2 * ((lorentzGamma P (p t)) ^ 2 - 1) * M ^ 2 := by
            have h1 : (lorentzGamma P (p t)) ^ 2 * ((betaMag P (p t)) ^ 2 * (P.c * M) ^ 2) =
                ((lorentzGamma P (p t)) ^ 2 - 1) * (P.c * M) ^ 2 := by
              rw [← mul_assoc, hγβ_sq]
            rw [one_mul, mul_assoc (P.τ₀ * (P.q ^ 2 / P.m)), h1]
            field_simp [hm.ne', hc.ne']
        _ ≤ P.τ₀ * (P.q / P.m) ^ 2 * ((lorentzGamma P (p 0) + 1) * (lorentzGamma P (p t) - 1)) * M ^ 2 := by
            have hfac : (lorentzGamma P (p t)) ^ 2 - 1 =
                (lorentzGamma P (p t) + 1) * (lorentzGamma P (p t) - 1) := by ring
            rw [hfac]
            have hle' : (lorentzGamma P (p t) + 1) * (lorentzGamma P (p t) - 1) ≤
                (lorentzGamma P (p 0) + 1) * (lorentzGamma P (p t) - 1) :=
              mul_le_mul_of_nonneg_right (by linarith) (by linarith)
            have hnn : 0 ≤ P.τ₀ * (P.q / P.m) ^ 2 := by positivity
            have hnnM : 0 ≤ M ^ 2 := sq_nonneg _
            nlinarith
        _ = K * (lorentzGamma P (p t) - 1) := by dsimp only [K]; ring
    dsimp only [γ']
    have hsign : -betaMag P (p t) ^ 2 * P_rad P 0 (B (x t) t) (p t) / (P.m * P.c ^ 2) =
        -(betaMag P (p t) ^ 2 * P_rad P 0 (B (x t) t) (p t) / (P.m * P.c ^ 2)) := by ring
    linarith
  obtain ⟨hgron_eq, hgron_gt⟩ :=
    gronwall_gamma_gt_one hsol.ht hK_nn (fun t _ => one_le_lorentzGamma P (p t)) hγ_deriv hγ'_nonpos hγ'_lb
  refine ⟨?_, ?_⟩
  · intro h0
    have hall := hgron_eq h0
    refine ⟨hall, ?_⟩
    have hv0 : ∀ t ∈ Set.uIcc 0 T, ‖vVec P (p t)‖ = 0 := fun t ht => by
      rw [Set.uIcc_of_le hsol.ht] at ht
      have h1 := hall t ht
      rw [norm_vVec_eq]
      have hβ0 : betaMag P (p t) = 0 := by
        have hsq := betaMag_sq P (p t)
        rw [h1] at hsq
        norm_num at hsq
        exact hsq
      rw [hβ0, mul_zero]
    change (∫ t in (0 : ℝ)..T, ‖vVec P (p t)‖) = 0
    rw [intervalIntegral.integral_congr hv0, intervalIntegral.integral_zero]
  · intro h0
    have hall_gt : ∀ t ∈ Set.Icc 0 T, 1 < lorentzGamma P (p t) := hgron_gt h0
    refine ⟨hall_gt, ?_⟩
    intro h2R_lt
    have hT_pos : 0 < T := by
      rcases eq_or_lt_of_le hsol.ht with h0T | hlt
      · exfalso
        have hL0 : L = 0 := by simp [L, ← h0T]
        linarith
      · exact hlt
    have hβ_pos : ∀ t ∈ Set.Icc 0 T, 0 < betaMag P (p t) := fun t ht =>
      (betaMag_pos_iff P (p t)).mpr (hall_gt t ht)
    let p' : ℝ → Vec3 := fun t =>
      P.q • ((0 : Vec3) + cross3 (vVec P (p t)) (B (x t) t)) -
        (P_rad P 0 (B (x t) t) (p t) / P.c ^ 2) • vVec P (p t)
    have hp_cont : ContinuousOn p (Set.Icc 0 T) := hsol.hp_c1.continuousOn
    have hv_cont : ContinuousOn (fun t => vVec P (p t)) (Set.Icc 0 T) := by
      have hcoeff : ContinuousOn (fun t => (1 : ℝ) / (lorentzGamma P (p t) * P.m)) (Set.Icc 0 T) :=
        continuousOn_const.div (hγ_cont.mul continuousOn_const) fun t _ =>
          mul_ne_zero (lorentzGamma_pos P (p t)).ne' P.hm.ne'
      exact hcoeff.smul hp_cont
    have hβ_cont : ContinuousOn (fun t => betaVec P (p t)) (Set.Icc 0 T) :=
      hv_cont.const_smul (1 / P.c)
    have hcross_cont : ∀ {f g : ℝ → Vec3}, ContinuousOn f (Set.Icc 0 T) →
        ContinuousOn g (Set.Icc 0 T) →
        ContinuousOn (fun t => cross3 (f t) (g t)) (Set.Icc 0 T) := fun hf hg =>
      continuous_cross3.comp_continuousOn (hf.prodMk hg)
    have hPrad_cont : ContinuousOn (fun t => P_rad P 0 (B (x t) t) (p t)) (Set.Icc 0 T) := by
      unfold P_rad wEffSq lorentzField
      have hfl : ContinuousOn (fun t => (0 : Vec3) + cross3 (betaVec P (p t)) (P.c • B (x t) t)) (Set.Icc 0 T) :=
        continuousOn_const.add (hcross_cont hβ_cont (hsol.hB_cont.const_smul P.c))
      have hw : ContinuousOn (fun t => ‖(0 : Vec3) + cross3 (betaVec P (p t)) (P.c • B (x t) t)‖ ^ 2 -
          (inner ℝ (0 : Vec3) (betaVec P (p t))) ^ 2) (Set.Icc 0 T) :=
        ((continuous_norm.comp_continuousOn hfl).pow 2).sub
          ((ContinuousOn.inner (𝕜 := ℝ) continuousOn_const hβ_cont).pow 2)
      exact (continuousOn_const.mul (hγ_cont.pow 2)).mul hw
    have hp'_cont : ContinuousOn p' (Set.Icc 0 T) := by
      dsimp only [p']
      exact ((continuousOn_const.add (hcross_cont hv_cont hsol.hB_cont)).const_smul P.q).sub
        ((hPrad_cont.div_const (P.c ^ 2)).smul hv_cont)
    obtain ⟨hL_pos, hcurv_all⟩ :=
      arclength_reparam_ball_curv_shifted P hR hT_pos hball hsol.hx_deriv hsol.hp_deriv hp'_cont hβ_pos
    have hcurv0 := hcurv_all 0 le_rfl (by norm_num)
    simp only [zero_mul, sub_zero, one_mul] at hcurv0
    let u : ℝ → Vec3 := fun t => ‖p t‖⁻¹ • p t
    let u' : ℝ → Vec3 := fun t => ‖p t‖⁻¹ • (p' t - (inner ℝ (p' t) (u t)) • u t)
    let κ : ℝ → ℝ := fun t => ‖u' t‖ / ‖vVec P (p t)‖
    -- Differentiate h(t) = (γ(t)^2 - 1)^(-3/2)
    let h : ℝ → ℝ := fun t => ((lorentzGamma P (p t)) ^ 2 - 1) ^ (-(3 : ℝ) / 2)
    have hh_deriv : ∀ t ∈ Set.Ioo 0 T,
        HasDerivAt h (2 * P.r_q * ((max (κ t) 0) ^ 2 * ‖vVec P (p t)‖)) t := by
      intro t ht
      have hmem := Set.Ioo_subset_Icc_self ht
      have hγt_gt1 : 1 < lorentzGamma P (p t) := hall_gt t hmem
      have hγt_pos : 0 < lorentzGamma P (p t) := by linarith
      have hpos : 0 < (lorentzGamma P (p t)) ^ 2 - 1 := by nlinarith
      have hβt : 0 < betaMag P (p t) := hβ_pos t hmem
      have hdγ : HasDerivAt (fun s => lorentzGamma P (p s)) (γ' t) t :=
        (hγ_deriv t hmem).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
      have hd1 : HasDerivAt (fun s => (lorentzGamma P (p s)) ^ 2 - 1)
          (2 * lorentzGamma P (p t) * γ' t) t := by
        have := (hdγ.pow 2).sub_const 1
        refine this.congr_deriv ?_; ring
      have hd2 : HasDerivAt h
          ((2 * lorentzGamma P (p t) * γ' t) * (-(3 : ℝ) / 2) *
            ((lorentzGamma P (p t)) ^ 2 - 1) ^ (-(3 : ℝ) / 2 - 1)) t :=
        hd1.rpow_const (Or.inl hpos.ne')
      refine hd2.congr_deriv ?_
      rw [max_eq_left (div_nonneg (norm_nonneg _) (norm_nonneg _))]
      have hp_nz : p t ≠ 0 := (p_ne_zero_iff P (p t)).mpr hβt
      have hu_eq : u t = (betaMag P (p t))⁻¹ • betaVec P (p t) := unit_p_eq_unit_beta P (p t) hp_nz
      have hκ_eq : κ t = |P.q| * ‖cross3 (betaVec P (p t)) (P.c • B (x t) t)‖ /
          (lorentzGamma P (p t) * P.m * P.c ^ 2 * (betaMag P (p t)) ^ 2) := by
        dsimp only [κ, u', p']
        rw [hu_eq]
        have h := curvature_eq_wPerp_collinear_drag P 0 (B (x t) t) (p t)
          (P_rad P 0 (B (x t) t) (p t) / P.c ^ 2) hβt
        simpa only [inner_zero_left, zero_smul, sub_zero, zero_add] using h
      have hw_eq : wEffSq P 0 (B (x t) t) (p t) = ‖cross3 (betaVec P (p t)) (P.c • B (x t) t)‖ ^ 2 := by
        unfold wEffSq lorentzField
        simp only [zero_add, inner_zero_left, zero_pow two_ne_zero, sub_zero]
      have hγβ_sq : (lorentzGamma P (p t)) ^ 2 - 1 = (lorentzGamma P (p t)) ^ 2 * (betaMag P (p t)) ^ 2 := by
        rw [betaMag_sq]; field_simp [hγt_pos.ne']
      have hrpow_val : ((lorentzGamma P (p t)) ^ 2 - 1) ^ (-(3 : ℝ) / 2 - 1) =
          ((lorentzGamma P (p t)) ^ 5 * (betaMag P (p t)) ^ 5)⁻¹ := by
        have hsub : -(3 : ℝ) / 2 - 1 = -((5 : ℝ) / 2) := by norm_num
        rw [hsub, Real.rpow_neg hpos.le]
        congr 1
        rw [hγβ_sq, ← mul_pow, ← Real.rpow_natCast (lorentzGamma P (p t) * betaMag P (p t)) 2,
            ← Real.rpow_mul (mul_nonneg hγt_pos.le hβt.le)]
        have h5 : ((2 : ℕ) : ℝ) * ((5 : ℝ) / 2) = ((5 : ℕ) : ℝ) := by norm_num
        rw [h5, Real.rpow_natCast, mul_pow]
      dsimp only [κ] at hκ_eq
      rw [hrpow_val, hκ_eq, norm_vVec_eq]
      dsimp only [γ']
      unfold P_rad
      rw [hw_eq, P.τ₀_eq_two_thirds_r_q_div_c]
      have hq2 : P.q ^ 2 = |P.q| ^ 2 := (sq_abs P.q).symm
      rw [hq2]
      have hm := P.hm.ne'; have hc := P.hc.ne'; have hγne := hγt_pos.ne'; have hβne := hβt.ne'
      field_simp [hm, hc, hγne, hβne]
    have hh_cont : ContinuousOn h (Set.Icc 0 T) := by
      refine ContinuousOn.rpow_const ((hγ_cont.pow 2).sub continuousOn_const) fun t ht => ?_
      left
      have hgt := hall_gt t ht
      nlinarith
    have hspd_cont : ContinuousOn (fun t => ‖vVec P (p t)‖) (Set.Icc 0 T) :=
      continuous_norm.comp_continuousOn hv_cont
    have hκ_cont : ContinuousOn κ (Set.Icc 0 T) := by
      have hp_nz : ∀ t ∈ Set.Icc 0 T, p t ≠ 0 := fun t ht => (p_ne_zero_iff P (p t)).mpr (hβ_pos t ht)
      have hinv : ContinuousOn (fun t => ‖p t‖⁻¹) (Set.Icc 0 T) :=
        (continuous_norm.comp_continuousOn hp_cont).inv₀ fun t ht => norm_ne_zero_iff.mpr (hp_nz t ht)
      have hu_cont : ContinuousOn u (Set.Icc 0 T) := hinv.smul hp_cont
      have hu'_cont : ContinuousOn u' (Set.Icc 0 T) :=
        hinv.smul (hp'_cont.sub ((ContinuousOn.inner (𝕜 := ℝ) hp'_cont hu_cont).smul hu_cont))
      exact (continuous_norm.comp_continuousOn hu'_cont).div hspd_cont fun t ht => by
        rw [norm_vVec_eq]; exact (mul_pos P.hc (hβ_pos t ht)).ne'
    have hκ2v_cont : ContinuousOn (fun t => 2 * P.r_q * ((max (κ t) 0) ^ 2 * ‖vVec P (p t)‖)) (Set.Icc 0 T) :=
      continuousOn_const.mul (((hκ_cont.sup continuousOn_const).pow 2).mul hspd_cont)
    have hftc : (∫ t in (0 : ℝ)..T, 2 * P.r_q * ((max (κ t) 0) ^ 2 * ‖vVec P (p t)‖)) = h T - h 0 :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hT_pos.le hh_cont hh_deriv
        (hκ2v_cont.intervalIntegrable_of_Icc hT_pos.le)
    rw [intervalIntegral.integral_const_mul] at hftc
    have hmaxL : max (L - 2 * R) 0 = L - 2 * R := max_eq_left (by linarith)
    rw [hmaxL] at hcurv0
    have hA_pos : 0 < ((lorentzGamma P (p 0)) ^ 2 - 1) ^ (-(3 : ℝ) / 2) :=
      Real.rpow_pos_of_pos (by nlinarith) _
    have hB_pos : 0 < 2 * P.r_q * (L - 2 * R) ^ 2 / (L * R ^ 2) := by
      have hrq := P.r_q_pos
      have hLm : 0 < L - 2 * R := by linarith
      positivity
    have hhT_ge : h 0 + 2 * P.r_q * (L - 2 * R) ^ 2 / (L * R ^ 2) ≤ h T := by
      have hmul := mul_le_mul_of_nonneg_left hcurv0 (by have := P.r_q_pos; positivity : 0 ≤ 2 * P.r_q)
      have heq : 2 * P.r_q * ((L - 2 * R) ^ 2 / (L * R ^ 2)) =
          2 * P.r_q * (L - 2 * R) ^ 2 / (L * R ^ 2) := by ring
      linarith
    have hγT_pos : 0 < (lorentzGamma P (p T)) ^ 2 - 1 := by
      have := hall_gt T ⟨hT_pos.le, le_rfl⟩; nlinarith
    have hinv_T : (h T) ^ (-(2 : ℝ) / 3) = (lorentzGamma P (p T)) ^ 2 - 1 := by
      dsimp only [h]
      rw [← Real.rpow_mul hγT_pos.le]
      norm_num
    have hpow_anti : ∀ {a b : ℝ}, 0 < a → a ≤ b → b ^ (-(2 : ℝ) / 3) ≤ a ^ (-(2 : ℝ) / 3) := by
      intro a b ha hab
      rw [show (-(2 : ℝ) / 3) = -((2 : ℝ) / 3) by norm_num,
          Real.rpow_neg ha.le, Real.rpow_neg (ha.trans_le hab).le]
      exact inv_anti₀ (Real.rpow_pos_of_pos ha _) (Real.rpow_le_rpow ha.le hab (by norm_num))
    constructor
    · have h1 := hpow_anti (add_pos hA_pos hB_pos) hhT_ge
      rw [hinv_T] at h1
      have hγT_sq : (lorentzGamma P (p T)) ^ 2 ≤
          1 + (h 0 + 2 * P.r_q * (L - 2 * R) ^ 2 / (L * R ^ 2)) ^ (-(2 : ℝ) / 3) := by
        dsimp only [h]
        linarith
      calc lorentzGamma P (p T)
        _ = Real.sqrt ((lorentzGamma P (p T)) ^ 2) := (Real.sqrt_sq (lorentzGamma_pos P (p T)).le).symm
        _ ≤ Real.sqrt (1 + (h 0 + 2 * P.r_q * (L - 2 * R) ^ 2 / (L * R ^ 2)) ^ (-(2 : ℝ) / 3)) :=
            Real.sqrt_le_sqrt hγT_sq
    · refine Real.sqrt_le_sqrt ?_
      change 0 < h 0 at hA_pos
      have h1 := hpow_anti hB_pos (by linarith : 2 * P.r_q * (L - 2 * R) ^ 2 / (L * R ^ 2) ≤
        h 0 + 2 * P.r_q * (L - 2 * R) ^ 2 / (L * R ^ 2))
      have h2 : (2 * P.r_q * (L - 2 * R) ^ 2 / (L * R ^ 2)) ^ (-(2 : ℝ) / 3) =
          (L * R ^ 2 / (2 * P.r_q * (L - 2 * R) ^ 2)) ^ ((2 : ℝ) / 3) := by
        rw [show (-(2 : ℝ) / 3) = -((2 : ℝ) / 3) by norm_num, Real.rpow_neg hB_pos.le,
            ← Real.inv_rpow hB_pos.le, inv_div]
      dsimp only [h] at h1
      linarith

/-! ### Part 5: Pure-Magnetic Model 2 Energy Balance & Theorem 3(a) Parts (1)--(3) -/

private theorem totalDerivField_const_zero (x v : Vec3) (t : ℝ) :
    totalDerivField (fun _ _ => (0 : Vec3)) x v t = 0 := by
  simp [totalDerivField]

private theorem model2_pure_magnetic_gamma_deriv (P : PhysParams) {T : ℝ} {Ω : Set Vec3}
    {B : Vec3 → Vec3} {x p : ℝ → Vec3}
    (hsol : IsModel2Solution P Ω (fun _ _ => 0) (fun y _ => B y) 0 T x p)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    HasDerivWithinAt (fun s => lorentzGamma P (p s))
      (-(P.τ₀ * (P.q / P.m) ^ 2 * (lorentzGamma P (p t)) ^ 2 *
        ‖cross3 (betaVec P (p t)) (B (x t))‖ ^ 2)) (Set.Icc 0 T) t := by
  have h := hasDerivWithinAt_lorentzGamma P (hsol.hp_deriv t ht)
  refine h.congr_deriv ?_
  set β := betaVec P (p t)
  set Bv := B (x t)
  set γ := lorentzGamma P (p t)
  have hγ_pos : 0 < γ := lorentzGamma_pos P (p t)
  have h1 : inner ℝ β (P.q • lorentzField P 0 Bv (p t)) = 0 := by
    unfold lorentzField
    rw [zero_add, real_inner_smul_right, inner_cross3_self_left, mul_zero]
  have h2 : inner ℝ β (F_LL_deriv P (fun _ _ => 0) (fun y _ => B y) (x t) (p t) t) = 0 := by
    unfold F_LL_deriv
    rw [totalDerivField_const_zero, zero_add, real_inner_smul_right, inner_cross3_self_left, mul_zero]
  have h3_cross : inner ℝ β (cross3 (cross3 β (P.c • Bv)) (P.c • Bv)) =
      -‖cross3 β (P.c • Bv)‖ ^ 2 := by
    rw [inner_cross3_cycle, cross3_anticomm (P.c • Bv) β, inner_neg_right,
        real_inner_self_eq_norm_sq]
  have hw : wEffSq P 0 Bv (p t) = ‖cross3 β (P.c • Bv)‖ ^ 2 := by
    unfold wEffSq lorentzField
    simp only [zero_add, inner_zero_left, zero_pow two_ne_zero, sub_zero, β]
  have h3 : inner ℝ β (F_LL_quad P 0 Bv (p t)) =
      -(P.τ₀ * (P.q ^ 2 / (P.m * P.c))) * γ ^ 2 * ‖cross3 β (P.c • Bv)‖ ^ 2 := by
    unfold F_LL_quad lorentzField
    simp only [inner_zero_left, zero_smul, zero_add, β]
    rw [real_inner_smul_right, inner_sub_right, h3_cross, real_inner_smul_right,
        real_inner_self_eq_norm_sq, hw]
    have hβ2 : ‖β‖ ^ 2 = 1 - γ⁻¹ ^ 2 := betaMag_sq P (p t)
    have hcomb : 1 + γ ^ 2 * ‖β‖ ^ 2 = γ ^ 2 := by
      rw [hβ2]; field_simp [hγ_pos.ne']; ring
    have hfac : -(‖cross3 β (P.c • Bv)‖ ^ 2) - γ ^ 2 * ‖cross3 β (P.c • Bv)‖ ^ 2 * ‖β‖ ^ 2 =
        -(1 + γ ^ 2 * ‖β‖ ^ 2) * ‖cross3 β (P.c • Bv)‖ ^ 2 := by ring
    rw [hfac, hcomb]
    ring
  have hnorm_c : ‖cross3 β (P.c • Bv)‖ ^ 2 = P.c ^ 2 * ‖cross3 β Bv‖ ^ 2 := by
    rw [cross3_smul_right, norm_smul, Real.norm_eq_abs, abs_of_pos P.hc, mul_pow]
  change inner ℝ β (P.q • lorentzField P 0 Bv (p t) +
      F_LL_deriv P (fun _ _ => 0) (fun y _ => B y) (x t) (p t) t +
      F_LL_quad P 0 Bv (p t)) / (P.m * P.c) = _
  rw [inner_add_right, inner_add_right, h1, h2, zero_add, zero_add, h3, hnorm_c]
  have hm := P.hm.ne'; have hc := P.hc.ne'
  field_simp [hm, hc]

private theorem theorem_3a_parts12 :
    ∀ (P : PhysParams) {T : ℝ} {Ω : Set Vec3} {B : Vec3 → Vec3} {x p : ℝ → Vec3},
      IsModel2Solution P Ω (fun _ _ => 0) (fun y _ => B y) 0 T x p →
      (lorentzGamma P (p 0) = 1 → ∀ t ∈ Set.Icc 0 T, lorentzGamma P (p t) = 1) ∧
      (1 < lorentzGamma P (p 0) →
        (∀ t ∈ Set.Icc 0 T, 1 < lorentzGamma P (p t)) ∧
        ∀ t ∈ Set.Icc 0 T,
          let I_B := P.τ₀ * (P.q / P.m) ^ 2 *
            ∫ s in (0 : ℝ)..t, (‖cross3 (betaVec P (p s)) (B (x s))‖ / betaMag P (p s)) ^ 2
          lorentzGamma P (p t) = coth (arccoth (lorentzGamma P (p 0)) + I_B) ∧
          (0 < I_B → lorentzGamma P (p t) ≤ coth I_B ∧ coth I_B ≤ 1 + I_B⁻¹)) := by
  intro P T Ω B x p hsol
  let γ' : ℝ → ℝ := fun t =>
    -(P.τ₀ * (P.q / P.m) ^ 2 * (lorentzGamma P (p t)) ^ 2 *
      ‖cross3 (betaVec P (p t)) (B (x t))‖ ^ 2)
  have hγ_deriv : ∀ t ∈ Set.Icc 0 T,
      HasDerivWithinAt (fun s => lorentzGamma P (p s)) (γ' t) (Set.Icc 0 T) t :=
    fun t ht => model2_pure_magnetic_gamma_deriv P hsol ht
  have hγ'_nonpos : ∀ t ∈ Set.Icc 0 T, γ' t ≤ 0 := fun t _ => by
    dsimp only [γ']
    have hτ := P.τ₀_pos
    have hnn : 0 ≤ P.τ₀ * (P.q / P.m) ^ 2 * (lorentzGamma P (p t)) ^ 2 *
        ‖cross3 (betaVec P (p t)) (B (x t))‖ ^ 2 := by positivity
    linarith
  have hx_cont : ContinuousOn x (Set.Icc 0 T) := fun t ht => (hsol.hx_deriv t ht).continuousWithinAt
  have hp_cont : ContinuousOn p (Set.Icc 0 T) := fun t ht => (hsol.hp_deriv t ht).continuousWithinAt
  have hB_cont : ContinuousOn (fun t => B (x t)) (Set.Icc 0 T) := by
    intro t ht
    have hc1 := hsol.hB_c1 (x t) (hsol.hx_mem t ht) t ht
    have hc0 : ContinuousAt (fun z : Vec3 × ℝ => B z.1) (x t, t) := hc1.continuousAt
    have hpair : ContinuousWithinAt (fun s : ℝ => (x s, s)) (Set.Icc 0 T) t :=
      (hx_cont t ht).prodMk continuousWithinAt_id
    exact ContinuousAt.comp_continuousWithinAt (f := fun s : ℝ => (x s, s))
      (g := fun z : Vec3 × ℝ => B z.1) hc0 hpair
  obtain ⟨MB, hMB⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := T)).exists_bound_of_continuousOn hB_cont
  set M := max MB 0
  have hM_nn : 0 ≤ M := le_max_right _ _
  have hB_le : ∀ t ∈ Set.Icc 0 T, ‖B (x t)‖ ≤ M := fun t ht => (hMB t ht).trans (le_max_left _ _)
  have hγ_cont : ContinuousOn (fun t => lorentzGamma P (p t)) (Set.Icc 0 T) := fun t ht =>
    (hγ_deriv t ht).continuousWithinAt
  have hγ_anti : AntitoneOn (fun t => lorentzGamma P (p t)) (Set.Icc 0 T) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 T) hγ_cont
      (fun t ht => (hγ_deriv t (interior_subset ht)).differentiableWithinAt.mono interior_subset) ?_
    intro t ht
    have hmem := interior_subset ht
    rw [interior_Icc] at ht
    rw [(hγ_deriv t hmem).hasDerivAt (Icc_mem_nhds ht.1 ht.2) |>.deriv]
    exact hγ'_nonpos t hmem
  set K := P.τ₀ * (P.q / P.m) ^ 2 * (lorentzGamma P (p 0) + 1) * M ^ 2
  have hK_nn : 0 ≤ K := by
    have hτ := P.τ₀_pos; have hγ0 := lorentzGamma_pos P (p 0); positivity
  have hγ'_lb : ∀ t ∈ Set.Icc 0 T, -K * (lorentzGamma P (p t) - 1) ≤ γ' t := by
    intro t ht
    have hγt_le : lorentzGamma P (p t) ≤ lorentzGamma P (p 0) := hγ_anti ⟨le_rfl, hsol.ht⟩ ht ht.1
    have hγt_ge1 : 1 ≤ lorentzGamma P (p t) := one_le_lorentzGamma P (p t)
    have hγt_pos : 0 < lorentzGamma P (p t) := lorentzGamma_pos P (p t)
    have hcross_le : ‖cross3 (betaVec P (p t)) (B (x t))‖ ^ 2 ≤ (betaMag P (p t)) ^ 2 * M ^ 2 := by
      have h1 : ‖cross3 (betaVec P (p t)) (B (x t))‖ ≤ betaMag P (p t) * M :=
        (norm_cross3_le _ _).trans (mul_le_mul_of_nonneg_left (hB_le t ht) (norm_nonneg _))
      have hnn_rhs : 0 ≤ betaMag P (p t) * M := mul_nonneg (norm_nonneg _) hM_nn
      have := sq_le_sq' (by linarith [norm_nonneg (cross3 (betaVec P (p t)) (B (x t)))]) h1
      simpa [mul_pow] using this
    have hγβ : (lorentzGamma P (p t)) ^ 2 * (betaMag P (p t)) ^ 2 = (lorentzGamma P (p t)) ^ 2 - 1 := by
      rw [betaMag_sq]; field_simp [hγt_pos.ne']
    have hτ := P.τ₀_pos
    have hbound : P.τ₀ * (P.q / P.m) ^ 2 * (lorentzGamma P (p t)) ^ 2 *
        ‖cross3 (betaVec P (p t)) (B (x t))‖ ^ 2 ≤ K * (lorentzGamma P (p t) - 1) := by
      calc P.τ₀ * (P.q / P.m) ^ 2 * (lorentzGamma P (p t)) ^ 2 *
            ‖cross3 (betaVec P (p t)) (B (x t))‖ ^ 2
        _ ≤ P.τ₀ * (P.q / P.m) ^ 2 * (lorentzGamma P (p t)) ^ 2 *
            ((betaMag P (p t)) ^ 2 * M ^ 2) := by
            gcongr
        _ = P.τ₀ * (P.q / P.m) ^ 2 * ((lorentzGamma P (p t)) ^ 2 - 1) * M ^ 2 := by
            rw [mul_assoc (P.τ₀ * (P.q / P.m) ^ 2), ← mul_assoc ((lorentzGamma P (p t)) ^ 2), hγβ]
            ring
        _ ≤ K * (lorentzGamma P (p t) - 1) := by
            dsimp only [K]
            have hfac : (lorentzGamma P (p t)) ^ 2 - 1 =
                (lorentzGamma P (p t) + 1) * (lorentzGamma P (p t) - 1) := by ring
            rw [hfac]
            have hle' : (lorentzGamma P (p t) + 1) * (lorentzGamma P (p t) - 1) ≤
                (lorentzGamma P (p 0) + 1) * (lorentzGamma P (p t) - 1) :=
              mul_le_mul_of_nonneg_right (by linarith) (by linarith)
            have hnn : 0 ≤ P.τ₀ * (P.q / P.m) ^ 2 := by positivity
            have hnnM : 0 ≤ M ^ 2 := sq_nonneg _
            nlinarith
    dsimp only [γ']
    linarith
  obtain ⟨hgron_eq, hgron_gt⟩ :=
    gronwall_gamma_gt_one hsol.ht hK_nn (fun t _ => one_le_lorentzGamma P (p t)) hγ_deriv hγ'_nonpos hγ'_lb
  refine ⟨hgron_eq, fun h0 => ?_⟩
  have hall_gt : ∀ t ∈ Set.Icc 0 T, 1 < lorentzGamma P (p t) := hgron_gt h0
  have hβ_pos : ∀ t ∈ Set.Icc 0 T, 0 < betaMag P (p t) := fun t ht =>
    (betaMag_pos_iff P (p t)).mpr (hall_gt t ht)
  have hv_cont : ContinuousOn (fun t => vVec P (p t)) (Set.Icc 0 T) := by
    have hcoeff : ContinuousOn (fun t => (1 : ℝ) / (lorentzGamma P (p t) * P.m)) (Set.Icc 0 T) :=
      continuousOn_const.div (hγ_cont.mul continuousOn_const) fun t _ =>
        mul_ne_zero (lorentzGamma_pos P (p t)).ne' P.hm.ne'
    exact hcoeff.smul hp_cont
  have hβ_cont : ContinuousOn (fun t => betaVec P (p t)) (Set.Icc 0 T) :=
    hv_cont.const_smul (1 / P.c)
  have hβm_cont : ContinuousOn (fun t => betaMag P (p t)) (Set.Icc 0 T) :=
    continuous_norm.comp_continuousOn hβ_cont
  have hcross_cont : ContinuousOn (fun t => cross3 (betaVec P (p t)) (B (x t))) (Set.Icc 0 T) :=
    continuous_cross3.comp_continuousOn (hβ_cont.prodMk hB_cont)
  let f : ℝ → ℝ := fun s =>
    P.τ₀ * (P.q / P.m) ^ 2 * (‖cross3 (betaVec P (p s)) (B (x s))‖ / betaMag P (p s)) ^ 2
  have hf_cont : ContinuousOn f (Set.Icc 0 T) :=
    continuousOn_const.mul
      (((continuous_norm.comp_continuousOn hcross_cont).div hβm_cont
        fun t ht => (hβ_pos t ht).ne').pow 2)
  have hcomp_deriv : ∀ t ∈ Set.Icc 0 T,
      HasDerivWithinAt (fun s => arccoth (lorentzGamma P (p s))) (f t) (Set.Icc 0 T) t := by
    intro t ht
    have hgt := hall_gt t ht
    have hcomp := (arccoth_hasDerivAt hgt).comp_hasDerivWithinAt t (hγ_deriv t ht)
    refine hcomp.congr_deriv ?_
    dsimp only [γ', f]
    have hγβ : (lorentzGamma P (p t)) ^ 2 - 1 = (lorentzGamma P (p t)) ^ 2 * (betaMag P (p t)) ^ 2 := by
      rw [betaMag_sq]; field_simp [(lorentzGamma_pos P (p t)).ne']
    rw [hγβ]
    have hγne := (lorentzGamma_pos P (p t)).ne'
    have hβne := (hβ_pos t ht).ne'
    field_simp [hγne, hβne]
  refine ⟨hall_gt, fun t ht => ?_⟩
  intro I_B
  have hsub : Set.Icc 0 t ⊆ Set.Icc 0 T := Set.Icc_subset_Icc_right ht.2
  have hftc : (∫ s in (0 : ℝ)..t, f s) = arccoth (lorentzGamma P (p t)) - arccoth (lorentzGamma P (p 0)) := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1
      (fun s hs => (hcomp_deriv s (hsub hs)).continuousWithinAt.mono hsub)
      (fun s hs => (hcomp_deriv s (hsub (Set.Ioo_subset_Icc_self hs))).hasDerivAt
        (Icc_mem_nhds hs.1 (hs.2.trans_le ht.2)))
      ((hf_cont.mono hsub).intervalIntegrable_of_Icc ht.1)
  have hIB_eq : I_B = ∫ s in (0 : ℝ)..t, f s := by
    dsimp only [I_B, f]
    rw [intervalIntegral.integral_const_mul]
  have harc_eq : arccoth (lorentzGamma P (p t)) = arccoth (lorentzGamma P (p 0)) + I_B := by
    linarith
  have hγ_eq : lorentzGamma P (p t) = coth (arccoth (lorentzGamma P (p 0)) + I_B) := by
    rw [← harc_eq, coth_arccoth (hall_gt t ht)]
  refine ⟨hγ_eq, fun hIB_pos => ?_⟩
  have harc0_pos : 0 < arccoth (lorentzGamma P (p 0)) := arccoth_pos h0
  refine ⟨?_, coth_le_one_add_inv hIB_pos⟩
  rw [hγ_eq]
  exact (coth_strictAntiOn hIB_pos (by linarith : 0 < arccoth (lorentzGamma P (p 0)) + I_B)
    (by linarith)).le

private theorem theorem_3a_part3 :
    ∀ {γ₀ I : ℝ}, 1 < γ₀ → 0 ≤ I →
      HasDerivAt (fun g => coth (arccoth g + I))
        ((coth (arccoth γ₀ + I) ^ 2 - 1) / (γ₀ ^ 2 - 1)) γ₀ ∧
      0 < (coth (arccoth γ₀ + I) ^ 2 - 1) / (γ₀ ^ 2 - 1) := by
  intro γ₀ I hγ₀ hI
  have hpos : 0 < arccoth γ₀ + I := by linarith [arccoth_pos hγ₀]
  have h1 := (coth_hasDerivAt hpos).comp γ₀ ((arccoth_hasDerivAt hγ₀).add_const I)
  refine ⟨h1.congr_deriv ?_, ?_⟩
  · ring
  · have hnum : 0 < coth (arccoth γ₀ + I) ^ 2 - 1 := by
      have hc := coth_gt_one hpos; nlinarith
    have hden : 0 < γ₀ ^ 2 - 1 := by nlinarith
    exact div_pos hnum hden

/-! ### Part 6: Theorem 3(a) Part (4) — Smooth Planar Barrier Order-Reversal Counterexample -/

/-- Smooth $C^\infty$ transition function `s(t)` with `s(t) = 0` for `t ≤ 0`, `s(t) = 1` for `t ≥ 1`,
and `0 ≤ s(t) ≤ 1` everywhere. -/
private noncomputable def smoothRamp (t : ℝ) : ℝ :=
  expNegInvGlue t / (expNegInvGlue t + expNegInvGlue (1 - t))

private theorem smoothRamp_den_pos (t : ℝ) :
    0 < expNegInvGlue t + expNegInvGlue (1 - t) := by
  rcases le_or_gt t (1 / 2 : ℝ) with hle | hgt
  · linarith [expNegInvGlue.nonneg t, expNegInvGlue.pos_of_pos (by linarith : 0 < 1 - t)]
  · linarith [expNegInvGlue.pos_of_pos (by linarith : 0 < t), expNegInvGlue.nonneg (1 - t)]

private theorem smoothRamp_contDiff : ContDiff ℝ ∞ smoothRamp := by
  unfold smoothRamp
  have h1 : ContDiff ℝ ∞ (fun t : ℝ => expNegInvGlue (1 - t)) :=
    expNegInvGlue.contDiff.comp (contDiff_const.sub contDiff_id)
  exact expNegInvGlue.contDiff.div (expNegInvGlue.contDiff.add h1)
    fun t => (smoothRamp_den_pos t).ne'

private theorem smoothRamp_bounds (t : ℝ) : 0 ≤ smoothRamp t ∧ smoothRamp t ≤ 1 := by
  unfold smoothRamp
  have hden := smoothRamp_den_pos t
  have ha := expNegInvGlue.nonneg t
  have hb := expNegInvGlue.nonneg (1 - t)
  exact ⟨div_nonneg ha hden.le, (div_le_one hden).mpr (by linarith)⟩

private theorem smoothRamp_zero_of_nonpos {t : ℝ} (ht : t ≤ 0) : smoothRamp t = 0 := by
  unfold smoothRamp
  rw [expNegInvGlue.zero_of_nonpos ht, zero_div]

private theorem smoothRamp_one_of_one_le {t : ℝ} (ht : 1 ≤ t) : smoothRamp t = 1 := by
  unfold smoothRamp
  rw [expNegInvGlue.zero_of_nonpos (by linarith : 1 - t ≤ 0), add_zero]
  exact div_self (expNegInvGlue.pos_of_pos (by linarith : 0 < t)).ne'

/-- Barrier profile `b(u) = (1/2) * smoothRamp (10 * u)`. -/
private noncomputable def barrierB (u : ℝ) : ℝ :=
  (1 / 2 : ℝ) * smoothRamp (10 * u)

private theorem barrierB_contDiff : ContDiff ℝ ∞ barrierB :=
  contDiff_const.mul (smoothRamp_contDiff.comp (contDiff_const.mul contDiff_id))

private theorem barrierB_bounds (u : ℝ) : 0 ≤ barrierB u ∧ barrierB u ≤ 1 / 2 := by
  obtain ⟨h0, h1⟩ := smoothRamp_bounds (10 * u)
  unfold barrierB
  exact ⟨by linarith, by linarith⟩

private theorem barrierB_zero_of_nonpos {u : ℝ} (hu : u ≤ 0) : barrierB u = 0 := by
  unfold barrierB
  rw [smoothRamp_zero_of_nonpos (by linarith), mul_zero]

private theorem barrierB_half_of_ge {u : ℝ} (hu : (1 / 10 : ℝ) ≤ u) : barrierB u = 1 / 2 := by
  unfold barrierB
  rw [smoothRamp_one_of_one_le (by linarith), mul_one]

private theorem deriv_barrierB_zero_of_nonpos {u : ℝ} (hu : u ≤ 0) : deriv barrierB u = 0 := by
  have hd : HasDerivWithinAt barrierB (deriv barrierB u) (Set.Iic u) u :=
    (barrierB_contDiff.differentiable (by decide) u).hasDerivAt.hasDerivWithinAt
  have h0 : HasDerivWithinAt (fun _ : ℝ => (0 : ℝ)) 0 (Set.Iic u) u := hasDerivWithinAt_const u _ 0
  have h0' : HasDerivWithinAt barrierB 0 (Set.Iic u) u :=
    h0.congr (fun v hv => barrierB_zero_of_nonpos (hv.trans hu)) (barrierB_zero_of_nonpos hu)
  exact (hd.derivWithin (uniqueDiffOn_Iic u u (Set.mem_Iic.mpr le_rfl))).symm.trans
    (h0'.derivWithin (uniqueDiffOn_Iic u u (Set.mem_Iic.mpr le_rfl)))

private theorem deriv_barrierB_zero_of_ge {u : ℝ} (hu : (1 / 10 : ℝ) ≤ u) : deriv barrierB u = 0 := by
  have hd : HasDerivWithinAt barrierB (deriv barrierB u) (Set.Ici u) u :=
    (barrierB_contDiff.differentiable (by decide) u).hasDerivAt.hasDerivWithinAt
  have h0 : HasDerivWithinAt (fun _ : ℝ => (1 / 2 : ℝ)) 0 (Set.Ici u) u :=
    hasDerivWithinAt_const u _ (1 / 2 : ℝ)
  have h0' : HasDerivWithinAt barrierB 0 (Set.Ici u) u :=
    h0.congr (fun v hv => barrierB_half_of_ge (hu.trans hv)) (barrierB_half_of_ge hu)
  exact (hd.derivWithin (uniqueDiffOn_Ici u u (Set.mem_Ici.mpr le_rfl))).symm.trans
    (h0'.derivWithin (uniqueDiffOn_Ici u u (Set.mem_Ici.mpr le_rfl)))

private theorem deriv_barrierB_bounded : ∃ M : ℝ, 0 ≤ M ∧ ∀ u : ℝ, |deriv barrierB u| ≤ M := by
  have hcont : Continuous (deriv barrierB) := barrierB_contDiff.continuous_deriv (by decide)
  obtain ⟨M0, hM0⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1 / 10)).exists_bound_of_continuousOn hcont.continuousOn
  refine ⟨max M0 0, le_max_right _ _, fun u => ?_⟩
  rcases le_or_gt u 0 with hu0 | hu0
  · rw [deriv_barrierB_zero_of_nonpos hu0, abs_zero]; exact le_max_right _ _
  · rcases le_or_gt u (1 / 10 : ℝ) with hu1 | hu1
    · exact (by simpa [Real.norm_eq_abs] using hM0 u ⟨hu0.le, hu1⟩ : |deriv barrierB u| ≤ M0).trans
        (le_max_left _ _)
    · rw [deriv_barrierB_zero_of_ge hu1.le, abs_zero]; exact le_max_right _ _

/-- Smooth cutoff `χ(u) = 1` for `u ≤ 9`, `χ(u) = 0` for `u ≥ 16`, `0 ≤ χ(u) ≤ 1`. -/
private noncomputable def momCutoff (u : ℝ) : ℝ :=
  1 - smoothRamp ((u - 9) / 7)

private theorem momCutoff_contDiff : ContDiff ℝ ∞ momCutoff :=
  contDiff_const.sub (smoothRamp_contDiff.comp ((contDiff_id.sub contDiff_const).div_const 7))

private theorem momCutoff_bounds (u : ℝ) : 0 ≤ momCutoff u ∧ momCutoff u ≤ 1 := by
  obtain ⟨h0, h1⟩ := smoothRamp_bounds ((u - 9) / 7)
  unfold momCutoff
  exact ⟨by linarith, by linarith⟩

private theorem momCutoff_one_of_le {u : ℝ} (hu : u ≤ 9) : momCutoff u = 1 := by
  unfold momCutoff
  rw [smoothRamp_zero_of_nonpos (by linarith), sub_zero]

private theorem momCutoff_zero_of_ge {u : ℝ} (hu : 16 ≤ u) : momCutoff u = 0 := by
  unfold momCutoff
  rw [smoothRamp_one_of_one_le (by linarith), sub_self]

/-- Compute `totalDerivField` for the planar barrier field `B(y, t) = barrierB (y 0) • eZ`. -/
private theorem totalDerivField_barrier (x v : Vec3) (t : ℝ) :
    totalDerivField (fun y _ => barrierB (y 0) • eZ) x v t =
      (deriv barrierB (x 0) * v 0) • eZ := by
  unfold totalDerivField
  let proj : Vec3 × ℝ →L[ℝ] ℝ := (EuclideanSpace.proj (0 : Fin 3)).comp (ContinuousLinearMap.fst ℝ Vec3 ℝ)
  have hb : HasDerivAt barrierB (deriv barrierB (x 0)) (x 0) :=
    (barrierB_contDiff.differentiable (by decide) (x 0)).hasDerivAt
  have h1 : HasFDerivAt (fun z : Vec3 × ℝ => barrierB (proj z))
      ((deriv barrierB (x 0)) • proj) (x, t) := by
    have hcomp := hb.hasFDerivAt.comp (x, t) (proj.hasFDerivAt (x := (x, t)))
    refine hcomp.congr_fderiv ?_
    ext w
    · simp [proj, mul_comm]
    · simp [proj]
  have h2 : HasFDerivAt (fun z : Vec3 × ℝ => barrierB (proj z) • eZ)
      (((deriv barrierB (x 0)) • proj).smulRight eZ) (x, t) :=
    h1.smul_const eZ
  have hfun : (fun z : Vec3 × ℝ => barrierB (z.1 0) • eZ) =
      (fun z : Vec3 × ℝ => barrierB (proj z) • eZ) := by
    ext z i; rfl
  rw [hfun, h2.fderiv]
  simp [proj, ContinuousLinearMap.smulRight_apply]

/-- Smoothness of `B(y, t) = barrierB (y 0) • eZ`. -/
private theorem barrier_field_contDiff :
    ContDiff ℝ ∞ (fun z : Vec3 × ℝ => barrierB (z.1 0) • eZ) := by
  have hproj : ContDiff ℝ ∞ (fun z : Vec3 × ℝ => z.1 0) :=
    ((EuclideanSpace.proj (0 : Fin 3)).comp (ContinuousLinearMap.fst ℝ Vec3 ℝ)).contDiff
  exact (barrierB_contDiff.comp hproj).smul contDiff_const

/-- Lift 4D planar state `(x, y, px, py)` into `(Vec3, Vec3)`. -/
private def liftX (z : ℝ × ℝ × ℝ × ℝ) : Vec3 := WithLp.toLp 2 ![z.1, z.2.1, 0]
private def liftP (z : ℝ × ℝ × ℝ × ℝ) : Vec3 := WithLp.toLp 2 ![z.2.2.1, z.2.2.2, 0]

private theorem hasDerivWithinAt_liftX {α : ℝ → ℝ × ℝ × ℝ × ℝ} {v : ℝ × ℝ × ℝ × ℝ}
    {s : Set ℝ} {t : ℝ} (hα : HasDerivWithinAt α v s t) :
    HasDerivWithinAt (fun τ => liftX (α τ)) (liftX v) s t := by
  let L : (ℝ × ℝ × ℝ × ℝ) →L[ℝ] Vec3 :=
    ((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ × ℝ)).smulRight eX) +
    (((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).comp
      (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ × ℝ))).smulRight eY)
  have hL : ∀ w, L w = liftX w := fun w => by
    ext i; fin_cases i <;> simp [L, liftX, eX, eY, PiLp.toLp_apply]
  have hcomp := (L.hasFDerivAt (x := α t)).comp_hasDerivWithinAt t hα
  simpa only [Function.comp_def, hL] using hcomp

private theorem hasDerivWithinAt_liftP {α : ℝ → ℝ × ℝ × ℝ × ℝ} {v : ℝ × ℝ × ℝ × ℝ}
    {s : Set ℝ} {t : ℝ} (hα : HasDerivWithinAt α v s t) :
    HasDerivWithinAt (fun τ => liftP (α τ)) (liftP v) s t := by
  let L : (ℝ × ℝ × ℝ × ℝ) →L[ℝ] Vec3 :=
    (((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
      ((ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)).comp
        (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ × ℝ)))).smulRight eX) +
    (((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
      ((ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)).comp
        (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ × ℝ)))).smulRight eY)
  have hL : ∀ w, L w = liftP w := fun w => by
    ext i; fin_cases i <;> simp [L, liftP, eX, eY, PiLp.toLp_apply]
  have hcomp := (L.hasFDerivAt (x := α t)).comp_hasDerivWithinAt t hα
  simpa only [Function.comp_def, hL] using hcomp

/-- 4D cutoff planar LL vector field for normalized units (`m = c = |q| = τ₀ = 1`, `s = P.q = ±1`). -/
private noncomputable def planarField (s : ℝ) (z : ℝ × ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ × ℝ :=
  let x := z.1
  let px := z.2.2.1
  let py := z.2.2.2
  let r2 := px ^ 2 + py ^ 2
  let γ := Real.sqrt (1 + r2)
  let b := barrierB x
  let b' := deriv barrierB x
  let χ := momCutoff r2
  let omega := s * (b + b' * px) / γ
  let α := γ * b ^ 2
  (px / γ, py / γ, χ * (omega * py - α * px), χ * (-omega * px - α * py))

private theorem planarField_contDiff (s : ℝ) : ContDiff ℝ 1 (planarField s) := by
  have hx : ContDiff ℝ 1 (fun z : ℝ × ℝ × ℝ × ℝ => z.1) := contDiff_fst
  have hpx : ContDiff ℝ 1 (fun z : ℝ × ℝ × ℝ × ℝ => z.2.2.1) :=
    contDiff_fst.comp (contDiff_snd.comp contDiff_snd)
  have hpy : ContDiff ℝ 1 (fun z : ℝ × ℝ × ℝ × ℝ => z.2.2.2) :=
    contDiff_snd.comp (contDiff_snd.comp contDiff_snd)
  have hr2 : ContDiff ℝ 1 (fun z : ℝ × ℝ × ℝ × ℝ => z.2.2.1 ^ 2 + z.2.2.2 ^ 2) :=
    (hpx.pow 2).add (hpy.pow 2)
  have hγ : ContDiff ℝ 1 (fun z : ℝ × ℝ × ℝ × ℝ => Real.sqrt (1 + (z.2.2.1 ^ 2 + z.2.2.2 ^ 2))) :=
    (contDiff_const.add hr2).sqrt fun z => by positivity
  have hγ_ne : ∀ z : ℝ × ℝ × ℝ × ℝ, Real.sqrt (1 + (z.2.2.1 ^ 2 + z.2.2.2 ^ 2)) ≠ 0 :=
    fun z => (Real.sqrt_pos.mpr (by positivity)).ne'
  have hb : ContDiff ℝ 1 (fun z : ℝ × ℝ × ℝ × ℝ => barrierB z.1) :=
    (barrierB_contDiff.of_le (by simp)).comp hx
  have hb' : ContDiff ℝ 1 (fun z : ℝ × ℝ × ℝ × ℝ => deriv barrierB z.1) := by
    have hd : ContDiff ℝ 1 (deriv barrierB) := by
      have h2 : ContDiff ℝ (1 + 1) barrierB := barrierB_contDiff.of_le (by simp)
      exact (contDiff_succ_iff_deriv.mp h2).2.2
    exact hd.comp hx
  have hχ : ContDiff ℝ 1 (fun z : ℝ × ℝ × ℝ × ℝ => momCutoff (z.2.2.1 ^ 2 + z.2.2.2 ^ 2)) :=
    (momCutoff_contDiff.of_le (by simp)).comp hr2
  have hω : ContDiff ℝ 1 (fun z : ℝ × ℝ × ℝ × ℝ =>
      s * (barrierB z.1 + deriv barrierB z.1 * z.2.2.1) /
        Real.sqrt (1 + (z.2.2.1 ^ 2 + z.2.2.2 ^ 2))) :=
    (contDiff_const.mul (hb.add (hb'.mul hpx))).div hγ hγ_ne
  have hα : ContDiff ℝ 1 (fun z : ℝ × ℝ × ℝ × ℝ =>
      Real.sqrt (1 + (z.2.2.1 ^ 2 + z.2.2.2 ^ 2)) * barrierB z.1 ^ 2) :=
    hγ.mul (hb.pow 2)
  have h1 : ContDiff ℝ 1 (fun z : ℝ × ℝ × ℝ × ℝ =>
      z.2.2.1 / Real.sqrt (1 + (z.2.2.1 ^ 2 + z.2.2.2 ^ 2))) := hpx.div hγ hγ_ne
  have h2 : ContDiff ℝ 1 (fun z : ℝ × ℝ × ℝ × ℝ =>
      z.2.2.2 / Real.sqrt (1 + (z.2.2.1 ^ 2 + z.2.2.2 ^ 2))) := hpy.div hγ hγ_ne
  have h3 : ContDiff ℝ 1 (fun z : ℝ × ℝ × ℝ × ℝ =>
      momCutoff (z.2.2.1 ^ 2 + z.2.2.2 ^ 2) *
        (s * (barrierB z.1 + deriv barrierB z.1 * z.2.2.1) /
            Real.sqrt (1 + (z.2.2.1 ^ 2 + z.2.2.2 ^ 2)) * z.2.2.2 -
          Real.sqrt (1 + (z.2.2.1 ^ 2 + z.2.2.2 ^ 2)) * barrierB z.1 ^ 2 * z.2.2.1)) :=
    hχ.mul ((hω.mul hpy).sub (hα.mul hpx))
  have h4 : ContDiff ℝ 1 (fun z : ℝ × ℝ × ℝ × ℝ =>
      momCutoff (z.2.2.1 ^ 2 + z.2.2.2 ^ 2) *
        (-(s * (barrierB z.1 + deriv barrierB z.1 * z.2.2.1) /
            Real.sqrt (1 + (z.2.2.1 ^ 2 + z.2.2.2 ^ 2))) * z.2.2.1 -
          Real.sqrt (1 + (z.2.2.1 ^ 2 + z.2.2.2 ^ 2)) * barrierB z.1 ^ 2 * z.2.2.2)) :=
    hχ.mul (((hω.neg).mul hpx).sub (hα.mul hpy))
  exact h1.prodMk (h2.prodMk (h3.prodMk h4))

private theorem planarField_bounded (s : ℝ) : ∃ L : ℝ≥0, ∀ z, ‖planarField s z‖ ≤ L := by
  obtain ⟨Mb', hMb'_nn, hMb'⟩ := deriv_barrierB_bounded
  set Bnd : ℝ := max 1 ((|s| * (1 / 2 + Mb' * 4) + 5 * (1 / 4 : ℝ)) * 4)
  have hBnd_nn : 0 ≤ Bnd := le_trans zero_le_one (le_max_left _ _)
  refine ⟨⟨Bnd, hBnd_nn⟩, fun z => ?_⟩
  set x := z.1; set px := z.2.2.1; set py := z.2.2.2
  set r2 := px ^ 2 + py ^ 2
  set γ := Real.sqrt (1 + r2)
  have hγ_ge1 : 1 ≤ γ := by
    rw [Real.le_sqrt zero_le_one (by positivity)]; linarith [sq_nonneg px, sq_nonneg py]
  have hγ_pos : 0 < γ := by linarith
  have hpx_div : |px / γ| ≤ 1 := by
    rw [abs_div, abs_of_pos hγ_pos, div_le_one hγ_pos]
    calc |px| = Real.sqrt (px ^ 2) := (Real.sqrt_sq_eq_abs px).symm
      _ ≤ γ := Real.sqrt_le_sqrt (by linarith [sq_nonneg py])
  have hpy_div : |py / γ| ≤ 1 := by
    rw [abs_div, abs_of_pos hγ_pos, div_le_one hγ_pos]
    calc |py| = Real.sqrt (py ^ 2) := (Real.sqrt_sq_eq_abs py).symm
      _ ≤ γ := Real.sqrt_le_sqrt (by linarith [sq_nonneg px])
  have hmom : |momCutoff r2 * (s * (barrierB x + deriv barrierB x * px) / γ * py -
      γ * barrierB x ^ 2 * px)| ≤ Bnd ∧
      |momCutoff r2 * (-(s * (barrierB x + deriv barrierB x * px) / γ) * px -
      γ * barrierB x ^ 2 * py)| ≤ Bnd := by
    rcases le_or_gt r2 16 with hr | hr
    · have hpx4 : |px| ≤ 4 := by
        have hsq : px ^ 2 ≤ 4 ^ 2 := by nlinarith [sq_nonneg py]
        exact abs_le_of_sq_le_sq hsq (by norm_num)
      have hpy4 : |py| ≤ 4 := by
        have hsq : py ^ 2 ≤ 4 ^ 2 := by nlinarith [sq_nonneg px]
        exact abs_le_of_sq_le_sq hsq (by norm_num)
      have hγ5 : γ ≤ 5 := by
        rw [Real.sqrt_le_left (by norm_num)]; linarith
      obtain ⟨hb0, hb1⟩ := barrierB_bounds x
      obtain ⟨hχ0, hχ1⟩ := momCutoff_bounds r2
      have hω_bd : |s * (barrierB x + deriv barrierB x * px) / γ| ≤ |s| * (1 / 2 + Mb' * 4) := by
        rw [abs_div, abs_of_pos hγ_pos, abs_mul]
        calc |s| * |barrierB x + deriv barrierB x * px| / γ
          _ ≤ |s| * |barrierB x + deriv barrierB x * px| / 1 :=
              div_le_div_of_nonneg_left (by positivity) zero_lt_one hγ_ge1
          _ = |s| * |barrierB x + deriv barrierB x * px| := div_one _
          _ ≤ |s| * (|barrierB x| + |deriv barrierB x| * |px|) := by
              gcongr; exact (abs_add_le _ _).trans (by rw [abs_mul])
          _ ≤ |s| * (1 / 2 + Mb' * 4) := by
              gcongr
              · rw [abs_of_nonneg hb0]; exact hb1
              · exact hMb' x
      have hα_bd : |γ * barrierB x ^ 2| ≤ 5 * (1 / 4 : ℝ) := by
        rw [abs_of_nonneg (by positivity)]
        have hb2 : barrierB x ^ 2 ≤ 1 / 4 := by nlinarith
        nlinarith
      have haux : ∀ a b : ℝ, |a| ≤ 4 → |b| ≤ 4 →
          |momCutoff r2 * (s * (barrierB x + deriv barrierB x * px) / γ * a -
            γ * barrierB x ^ 2 * b)| ≤ Bnd ∧
          |momCutoff r2 * (-(s * (barrierB x + deriv barrierB x * px) / γ) * a -
            γ * barrierB x ^ 2 * b)| ≤ Bnd := by
        intro a b ha hb
        have hstep : |s * (barrierB x + deriv barrierB x * px) / γ| * |a| +
            |γ * barrierB x ^ 2| * |b| ≤ (|s| * (1 / 2 + Mb' * 4) + 5 * (1 / 4 : ℝ)) * 4 := by
          nlinarith [abs_nonneg (s * (barrierB x + deriv barrierB x * px) / γ),
            abs_nonneg (γ * barrierB x ^ 2)]
        constructor
        · calc |momCutoff r2 * (s * (barrierB x + deriv barrierB x * px) / γ * a -
                γ * barrierB x ^ 2 * b)|
            _ = momCutoff r2 * |s * (barrierB x + deriv barrierB x * px) / γ * a -
                γ * barrierB x ^ 2 * b| := by rw [abs_mul, abs_of_nonneg hχ0]
            _ ≤ 1 * (|s * (barrierB x + deriv barrierB x * px) / γ| * |a| +
                |γ * barrierB x ^ 2| * |b|) := by
                have htri : |s * (barrierB x + deriv barrierB x * px) / γ * a -
                    γ * barrierB x ^ 2 * b| ≤
                    |s * (barrierB x + deriv barrierB x * px) / γ| * |a| +
                    |γ * barrierB x ^ 2| * |b| := by
                  calc |s * (barrierB x + deriv barrierB x * px) / γ * a -
                        γ * barrierB x ^ 2 * b|
                    _ ≤ |s * (barrierB x + deriv barrierB x * px) / γ * a| +
                        |γ * barrierB x ^ 2 * b| := abs_sub _ _
                    _ = |s * (barrierB x + deriv barrierB x * px) / γ| * |a| +
                        |γ * barrierB x ^ 2| * |b| := by rw [abs_mul, abs_mul]
                exact mul_le_mul hχ1 htri (abs_nonneg _) zero_le_one
            _ ≤ Bnd := by rw [one_mul]; exact hstep.trans (le_max_right _ _)
        · calc |momCutoff r2 * (-(s * (barrierB x + deriv barrierB x * px) / γ) * a -
                γ * barrierB x ^ 2 * b)|
            _ = momCutoff r2 * |-(s * (barrierB x + deriv barrierB x * px) / γ) * a -
                γ * barrierB x ^ 2 * b| := by rw [abs_mul, abs_of_nonneg hχ0]
            _ ≤ 1 * (|s * (barrierB x + deriv barrierB x * px) / γ| * |a| +
                |γ * barrierB x ^ 2| * |b|) := by
                have htri : |-(s * (barrierB x + deriv barrierB x * px) / γ) * a -
                    γ * barrierB x ^ 2 * b| ≤
                    |s * (barrierB x + deriv barrierB x * px) / γ| * |a| +
                    |γ * barrierB x ^ 2| * |b| := by
                  calc |-(s * (barrierB x + deriv barrierB x * px) / γ) * a -
                        γ * barrierB x ^ 2 * b|
                    _ ≤ |-(s * (barrierB x + deriv barrierB x * px) / γ) * a| +
                        |γ * barrierB x ^ 2 * b| := abs_sub _ _
                    _ = |s * (barrierB x + deriv barrierB x * px) / γ| * |a| +
                        |γ * barrierB x ^ 2| * |b| := by rw [abs_mul, abs_neg, abs_mul]
                exact mul_le_mul hχ1 htri (abs_nonneg _) zero_le_one
            _ ≤ Bnd := by rw [one_mul]; exact hstep.trans (le_max_right _ _)
      exact ⟨(haux py px hpy4 hpx4).1, (haux px py hpx4 hpy4).2⟩
    · rw [momCutoff_zero_of_ge hr.le, zero_mul, zero_mul, abs_zero]
      exact ⟨hBnd_nn, hBnd_nn⟩
  change ‖planarField s z‖ ≤ Bnd
  simp only [planarField, Prod.norm_def, Real.norm_eq_abs, max_le_iff]
  exact ⟨hpx_div.trans (le_max_left _ _), hpy_div.trans (le_max_left _ _), hmom.1, hmom.2⟩

/-- When `px^2 + py^2 ≤ 9` (so `momCutoff = 1`), the lifted 4D planar vector field matches `V_LL`
identically in normalized units `m = c = |q| = τ₀ = 1`. -/
private theorem lift_planarField_eq_V_LL (P : PhysParams)
    (hm : P.m = 1) (hc : P.c = 1) (hq : |P.q| = 1) (hτ : P.τ₀ = 1)
    (z : ℝ × ℝ × ℝ × ℝ) (hr : z.2.2.1 ^ 2 + z.2.2.2 ^ 2 ≤ 9) (t : ℝ) :
    liftX (planarField P.q z) = (V_LL P (fun _ _ => 0) (fun y _ => barrierB (y 0) • eZ)
      (liftX z, liftP z) t).1 ∧
    liftP (planarField P.q z) = (V_LL P (fun _ _ => 0) (fun y _ => barrierB (y 0) • eZ)
      (liftX z, liftP z) t).2 := by
  rcases z with ⟨x, y, px, py⟩
  dsimp only at hr
  have hq2 : P.q ^ 2 = 1 := by rw [← sq_abs, hq, one_pow]
  set γ := Real.sqrt (1 + (px ^ 2 + py ^ 2))
  have hγ_eq : lorentzGamma P (liftP (x, y, px, py)) = γ := by
    unfold lorentzGamma uVec
    rw [hm, hc, mul_one, div_one, one_smul, norm_sq_vec3]
    simp [liftP, PiLp.toLp_apply, γ]
  have hγ_pos : 0 < γ := Real.sqrt_pos.mpr (by positivity)
  have hv_eq : vVec P (liftP (x, y, px, py)) = liftX (planarField P.q (x, y, px, py)) := by
    unfold vVec
    rw [hγ_eq, hm, mul_one]
    ext i; fin_cases i <;> simp [liftX, liftP, planarField, PiLp.toLp_apply, div_eq_inv_mul, γ]
  refine ⟨hv_eq.symm, ?_⟩
  have hβ_eq : betaVec P (liftP (x, y, px, py)) = WithLp.toLp 2 ![px / γ, py / γ, 0] := by
    unfold betaVec
    rw [hc, div_one, one_smul, hv_eq]
    ext i; fin_cases i <;> simp [liftX, planarField, PiLp.toLp_apply, γ]
  have htd : totalDerivField (fun y _ => barrierB (y 0) • eZ) (liftX (x, y, px, py))
      (vVec P (liftP (x, y, px, py))) t =
      (deriv barrierB x * (px / γ)) • eZ := by
    rw [totalDerivField_barrier, hv_eq]
    simp [liftX, planarField, PiLp.toLp_apply, γ]
  have hχ1 : momCutoff (px ^ 2 + py ^ 2) = 1 := momCutoff_one_of_le hr
  have hγ_sq : γ ^ 2 = 1 + (px ^ 2 + py ^ 2) := Real.sq_sqrt (by positivity)
  -- Check V_LL.2 coordinatewise
  ext i
  dsimp only [V_LL, lorentzField, F_LL_deriv, F_LL_quad, wEffSq]
  rw [totalDerivField_const_zero, htd, hγ_eq, hβ_eq, hm, hc, hτ, hq2]
  have hliftX0 : (liftX (x, y, px, py)) 0 = x := by simp [liftX, PiLp.toLp_apply]
  rw [hliftX0]
  have hw_val : ‖(0 : Vec3) + cross3 (WithLp.toLp 2 ![px / γ, py / γ, 0])
      ((1 : ℝ) • (barrierB x • eZ))‖ ^ 2 -
      (inner ℝ (0 : Vec3) (WithLp.toLp 2 ![px / γ, py / γ, 0])) ^ 2 =
      (px ^ 2 + py ^ 2) / γ ^ 2 * barrierB x ^ 2 := by
    rw [zero_add, one_smul, inner_zero_left, zero_pow two_ne_zero, sub_zero, norm_sq_vec3]
    simp [cross3, eZ, PiLp.toLp_apply]
    field_simp [hγ_pos.ne']
    ring
  rw [hw_val]
  fin_cases i <;>
    simp only [liftP, planarField, cross3, eZ, PiLp.toLp_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, hχ1, one_mul, zero_add, one_smul, inner_zero_left,
      zero_smul, mul_one, div_one, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
      Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, γ]
  · -- x-component
    field_simp [hγ_pos.ne']
    rw [Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 1 + (px ^ 2 + py ^ 2))]
    ring
  · -- y-component
    field_simp [hγ_pos.ne']
    rw [Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 1 + (px ^ 2 + py ^ 2))]
    ring
  · -- z-component
    ring

private theorem theorem_3a_part4 :
    ∀ (P : PhysParams), P.m = 1 → P.c = 1 → |P.q| = 1 → P.τ₀ = 1 →
      ∃ (b : ℝ → ℝ) (xL pL xH pH : ℝ → Vec3), ContDiff ℝ ∞ b ∧
        (∀ u, 0 ≤ b u ∧ b u ≤ 1 / 2) ∧
        (∀ u ≤ 0, b u = 0) ∧
        (∀ u, (1 / 10 : ℝ) ≤ u → b u = 1 / 2) ∧
        IsModel2Solution P Set.univ (fun _ _ => 0) (fun y _ => b (y 0) • eZ) 0 100 xL pL ∧
        IsModel2Solution P Set.univ (fun _ _ => 0) (fun y _ => b (y 0) • eZ) 0 100 xH pH ∧
        xL 0 = (-90 : ℝ) • eX ∧ xH 0 = (-90 : ℝ) • eX ∧
        pL 0 = (Real.sqrt 3) • eX ∧ pH 0 = (2 * Real.sqrt 2) • eX ∧
        lorentzGamma P (pL 0) = 2 ∧ lorentzGamma P (pH 0) = 3 ∧
        lorentzGamma P (pL 100) = 2 ∧ lorentzGamma P (pH 100) < lorentzGamma P (pL 100) := by
  intro P hm hc hq hτ
  have hq2 : P.q ^ 2 = 1 := by rw [← sq_abs, hq, one_pow]
  -- (A) Explicit free trajectory (xL, pL) that never reaches x = 0
  let xL : ℝ → Vec3 := fun t => (-90 + (Real.sqrt 3 / 2) * t) • eX
  let pL : ℝ → Vec3 := fun _ => (Real.sqrt 3) • eX
  have hγL : ∀ t, lorentzGamma P (pL t) = 2 := fun _ => by
    unfold lorentzGamma uVec
    rw [hm, hc, mul_one, div_one, one_smul, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (Real.sqrt_nonneg 3)]
    have heX : ‖eX‖ = 1 := by
      have hsq : ‖eX‖ ^ 2 = 1 := by rw [norm_sq_vec3]; simp [eX, PiLp.toLp_apply]
      nlinarith [norm_nonneg eX]
    rw [heX, mul_one, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    norm_num
  have hvL : ∀ t, vVec P (pL t) = (Real.sqrt 3 / 2) • eX := fun t => by
    unfold vVec
    rw [hγL t, hm, mul_one, smul_smul]
    congr 1; ring
  have hxL_neg : ∀ t ∈ Set.Icc (0 : ℝ) 100, (xL t) 0 ≤ 0 := fun t ht => by
    simp only [xL, eX, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero, mul_one]
    have hsq3 : Real.sqrt 3 < 9 / 5 := by
      rw [Real.sqrt_lt' (by norm_num)]; norm_num
    nlinarith [ht.1, ht.2]
  have hsolL : IsModel2Solution P Set.univ (fun _ _ => 0) (fun y _ => barrierB (y 0) • eZ) 0 100 xL pL := by
    refine ⟨by norm_num, isOpen_univ, fun _ _ => trivial,
      fun _ _ _ _ => contDiffAt_const,
      fun y _ t _ => (barrier_field_contDiff.of_le (by simp)).contDiffAt,
      fun t _ => ?_, fun t ht => ?_⟩
    · have h1 : HasDerivAt (fun s : ℝ => -90 + (Real.sqrt 3 / 2) * s) (Real.sqrt 3 / 2) t := by
        refine ((hasDerivAt_const t (-90 : ℝ)).add ((hasDerivAt_id t).const_mul (Real.sqrt 3 / 2))).congr_deriv ?_
        ring
      rw [hvL t]
      exact (h1.smul_const eX).hasDerivWithinAt
    · have hb0 : barrierB ((xL t) 0) = 0 := barrierB_zero_of_nonpos (hxL_neg t ht)
      have hb'0 : deriv barrierB ((xL t) 0) = 0 := deriv_barrierB_zero_of_nonpos (hxL_neg t ht)
      have hV0 : (V_LL P (fun _ _ => 0) (fun y _ => barrierB (y 0) • eZ) (xL t, pL t) t).2 = 0 := by
        dsimp only [V_LL, lorentzField, F_LL_deriv, F_LL_quad, wEffSq]
        rw [totalDerivField_const_zero, totalDerivField_barrier, hb0, hb'0]
        simp [cross3_zero_right]
      rw [hV0]
      exact hasDerivWithinAt_const t _ _
  -- (B) Construct (xH, pH): straight line on [0, t_in], Picard-Lindelöf on [t_in, 100]
  set t_in : ℝ := 135 / Real.sqrt 2
  have ht_in_pos : 0 < t_in := by positivity
  have ht_in_lt96 : t_in < 96 := by
    dsimp only [t_in]
    rw [div_lt_iff₀ (Real.sqrt_pos.mpr (by norm_num))]
    have hsq : (135 : ℝ) ^ 2 < (96 * Real.sqrt 2) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
    nlinarith [Real.sqrt_nonneg 2]
  have ht_in_le100 : t_in ≤ 100 := by linarith
  -- Solve 4D ODE on [t_in, 100] starting from z₀ = (0, 0, 2√2, 0)
  set z₀ : ℝ × ℝ × ℝ × ℝ := (0, 0, 2 * Real.sqrt 2, 0)
  obtain ⟨L, hL_bd⟩ := planarField_bounded P.q
  set a : ℝ≥0 := L * ⟨100 - t_in, by linarith⟩ + 1
  have hPL_cont : Continuous (fun z => fderiv ℝ (planarField P.q) z) :=
    (planarField_contDiff P.q).continuous_fderiv (by decide)
  obtain ⟨K0, hK0⟩ := (isCompact_closedBall z₀ (a : ℝ)).exists_bound_of_continuousOn hPL_cont.continuousOn
  set K : ℝ≥0 := ⟨max K0 0, le_max_right _ _⟩
  have hLip : LipschitzOnWith K (planarField P.q) (Metric.closedBall z₀ (a : ℝ)) := by
    refine Convex.lipschitzOnWith_of_nnNorm_fderiv_le
      (fun z _ => (planarField_contDiff P.q).differentiable (by decide) z)
      (fun z hz => ?_) (convex_closedBall z₀ (a : ℝ))
    change ‖fderiv ℝ (planarField P.q) z‖ ≤ max K0 0
    exact (hK0 z hz).trans (le_max_left _ _)
  have hPL : IsPicardLindelof (fun _ => planarField P.q)
      (tmin := t_in) (tmax := 100) ⟨t_in, ⟨le_rfl, ht_in_le100⟩⟩ z₀ a 0 L K := by
    refine IsPicardLindelof.of_time_independent (fun z _ => hL_bd z) hLip ?_
    simp only [sub_self, max_eq_left (sub_nonneg.mpr ht_in_le100)]
    have ha_coe : (a : ℝ) = (L : ℝ) * (100 - t_in) + 1 := rfl
    rw [ha_coe, NNReal.coe_zero, sub_zero]
    linarith
  obtain ⟨α, hα0, hα_deriv⟩ := hPL.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  -- Show px(t)^2 + py(t)^2 ≤ 8 ≤ 9 along α on [t_in, 100]
  have hα_r2_le : ∀ t ∈ Set.Icc t_in 100, (α t).2.2.1 ^ 2 + (α t).2.2.2 ^ 2 ≤ 8 := by
    let r2 : ℝ → ℝ := fun t => (α t).2.2.1 ^ 2 + (α t).2.2.2 ^ 2
    have hr2_deriv : ∀ t ∈ Set.Icc t_in 100,
        HasDerivWithinAt r2
          (-2 * momCutoff (r2 t) * Real.sqrt (1 + r2 t) * barrierB (α t).1 ^ 2 * r2 t)
          (Set.Icc t_in 100) t := by
      intro t ht
      have hpx_d : HasDerivWithinAt (fun s => (α s).2.2.1) (planarField P.q (α t)).2.2.1
          (Set.Icc t_in 100) t :=
        ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
          ((ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)).comp
            (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ × ℝ)))).hasFDerivAt.comp_hasDerivWithinAt t
          (hα_deriv t ht)
      have hpy_d : HasDerivWithinAt (fun s => (α s).2.2.2) (planarField P.q (α t)).2.2.2
          (Set.Icc t_in 100) t :=
        ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
          ((ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)).comp
            (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ × ℝ)))).hasFDerivAt.comp_hasDerivWithinAt t
          (hα_deriv t ht)
      have hsum := (hpx_d.pow 2).add (hpy_d.pow 2)
      refine hsum.congr_deriv ?_
      dsimp only [planarField, r2]
      ring
    have hr2_anti : AntitoneOn r2 (Set.Icc t_in 100) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc t_in 100)
        (fun t ht => (hr2_deriv t ht).continuousWithinAt)
        (fun t ht => (hr2_deriv t (interior_subset ht)).differentiableWithinAt.mono interior_subset) ?_
      intro t ht
      have hmem := interior_subset ht
      rw [interior_Icc] at ht
      rw [(hr2_deriv t hmem).hasDerivAt (Icc_mem_nhds ht.1 ht.2) |>.deriv]
      have hχ0 := (momCutoff_bounds (r2 t)).1
      have hsqrt0 := Real.sqrt_nonneg (1 + r2 t)
      have hb2 : 0 ≤ barrierB (α t).1 ^ 2 := sq_nonneg _
      have hr2_0 : 0 ≤ r2 t := by dsimp only [r2]; positivity
      nlinarith [mul_nonneg (mul_nonneg (mul_nonneg hχ0 hsqrt0) hb2) hr2_0]
    intro t ht
    have hle := hr2_anti ⟨le_rfl, ht_in_le100⟩ ht ht.1
    have hr0 : r2 t_in = 8 := by
      dsimp only [r2]
      rw [hα0]
      dsimp only [z₀]
      rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
    linarith
  -- Glue straight free trajectory on [0, t_in] with (liftX α, liftP α) on [t_in, 100]
  let xFree : ℝ → Vec3 := fun t => (-90 + (2 * Real.sqrt 2 / 3) * t) • eX
  let pFree : ℝ → Vec3 := fun _ => (2 * Real.sqrt 2) • eX
  let xH : ℝ → Vec3 := fun t => if t ≤ t_in then xFree t else liftX (α t)
  let pH : ℝ → Vec3 := fun t => if t ≤ t_in then pFree t else liftP (α t)
  have hxFree_tin : xFree t_in = 0 := by
    dsimp only [xFree, t_in]
    have h0 : -90 + (2 * Real.sqrt 2 / 3) * (135 / Real.sqrt 2) = 0 := by
      have hs : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
      field_simp [hs]; ring
    rw [h0, zero_smul]
  have hliftX_tin : liftX (α t_in) = 0 := by
    rw [hα0]; ext i; fin_cases i <;> simp [liftX, z₀, PiLp.toLp_apply]
  have hliftP_tin : liftP (α t_in) = (2 * Real.sqrt 2) • eX := by
    rw [hα0]; ext i; fin_cases i <;> simp [liftP, eX, z₀, PiLp.toLp_apply]
  have hxH_on_left : ∀ t ∈ Set.Icc 0 t_in, xH t = xFree t := fun t ht => by simp [xH, ht.2]
  have hpH_on_left : ∀ t ∈ Set.Icc 0 t_in, pH t = pFree t := fun t ht => by simp [pH, ht.2]
  have hxH_on_right : ∀ t ∈ Set.Icc t_in 100, xH t = liftX (α t) := fun t ht => by
    dsimp only [xH]
    split_ifs with h
    · have heq : t = t_in := le_antisymm h ht.1
      rw [heq, hxFree_tin, hliftX_tin]
    · rfl
  have hpH_on_right : ∀ t ∈ Set.Icc t_in 100, pH t = liftP (α t) := fun t ht => by
    dsimp only [pH]
    split_ifs with h
    · have heq : t = t_in := le_antisymm h ht.1
      rw [heq, hliftP_tin]
    · rfl
  have hγFree : ∀ t, lorentzGamma P (pFree t) = 3 := fun _ => by
    unfold lorentzGamma uVec
    rw [hm, hc, mul_one, div_one, one_smul, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * Real.sqrt 2)]
    have heX : ‖eX‖ = 1 := by
      have hsq : ‖eX‖ ^ 2 = 1 := by rw [norm_sq_vec3]; simp [eX, PiLp.toLp_apply]
      nlinarith [norm_nonneg eX]
    rw [heX, mul_one, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  have hvFree : ∀ t, vVec P (pFree t) = (2 * Real.sqrt 2 / 3) • eX := fun t => by
    unfold vVec
    rw [hγFree t, hm, mul_one, smul_smul]
    congr 1; ring
  have hxFree_neg : ∀ t ∈ Set.Icc 0 t_in, (xFree t) 0 ≤ 0 := fun t ht => by
    simp only [xFree, eX, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero, mul_one]
    have hval : (2 * Real.sqrt 2 / 3) * t_in = 90 := by
      dsimp only [t_in]
      have hs : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
      field_simp [hs]; ring
    nlinarith [ht.2, show (0 : ℝ) ≤ 2 * Real.sqrt 2 / 3 by positivity]
  have hV_free : ∀ t ∈ Set.Icc 0 t_in,
      (V_LL P (fun _ _ => 0) (fun y _ => barrierB (y 0) • eZ) (xFree t, pFree t) t).2 = 0 := by
    intro t ht
    have hb0 := barrierB_zero_of_nonpos (hxFree_neg t ht)
    have hb'0 := deriv_barrierB_zero_of_nonpos (hxFree_neg t ht)
    dsimp only [V_LL, lorentzField, F_LL_deriv, F_LL_quad, wEffSq]
    rw [totalDerivField_const_zero, totalDerivField_barrier, hb0, hb'0]
    simp [cross3_zero_right]
  have hx_deriv_left : ∀ t ∈ Set.Icc 0 t_in,
      HasDerivWithinAt xH (vVec P (pH t)) (Set.Icc 0 t_in) t := by
    intro t ht
    have h1 : HasDerivAt (fun s : ℝ => -90 + (2 * Real.sqrt 2 / 3) * s) (2 * Real.sqrt 2 / 3) t := by
      refine ((hasDerivAt_const t (-90 : ℝ)).add ((hasDerivAt_id t).const_mul (2 * Real.sqrt 2 / 3))).congr_deriv ?_
      ring
    have h2 : HasDerivWithinAt xFree (vVec P (pFree t)) (Set.Icc 0 t_in) t := by
      rw [hvFree t]; exact (h1.smul_const eX).hasDerivWithinAt
    rw [hpH_on_left t ht]
    exact h2.congr hxH_on_left (hxH_on_left t ht)
  have hp_deriv_left : ∀ t ∈ Set.Icc 0 t_in,
      HasDerivWithinAt pH
        (V_LL P (fun _ _ => 0) (fun y _ => barrierB (y 0) • eZ) (xH t, pH t) t).2
        (Set.Icc 0 t_in) t := by
    intro t ht
    rw [hxH_on_left t ht, hpH_on_left t ht, hV_free t ht]
    exact (hasDerivWithinAt_const t (Set.Icc 0 t_in) ((2 * Real.sqrt 2) • eX)).congr
      hpH_on_left (hpH_on_left t ht)
  have hx_deriv_right : ∀ t ∈ Set.Icc t_in 100,
      HasDerivWithinAt xH (vVec P (pH t)) (Set.Icc t_in 100) t := by
    intro t ht
    have h1 := hasDerivWithinAt_liftX (hα_deriv t ht)
    have hV := (lift_planarField_eq_V_LL P hm hc hq hτ (α t) ((hα_r2_le t ht).trans (by norm_num)) t).1
    rw [hV] at h1
    rw [hpH_on_right t ht]
    exact h1.congr hxH_on_right (hxH_on_right t ht)
  have hp_deriv_right : ∀ t ∈ Set.Icc t_in 100,
      HasDerivWithinAt pH
        (V_LL P (fun _ _ => 0) (fun y _ => barrierB (y 0) • eZ) (xH t, pH t) t).2
        (Set.Icc t_in 100) t := by
    intro t ht
    have h1 := hasDerivWithinAt_liftP (hα_deriv t ht)
    have hV := (lift_planarField_eq_V_LL P hm hc hq hτ (α t) ((hα_r2_le t ht).trans (by norm_num)) t).2
    rw [hV] at h1
    rw [hxH_on_right t ht, hpH_on_right t ht]
    exact h1.congr hpH_on_right (hpH_on_right t ht)
  have hunion : Set.Icc (0 : ℝ) t_in ∪ Set.Icc t_in 100 = Set.Icc 0 100 :=
    Set.Icc_union_Icc_eq_Icc ht_in_pos.le ht_in_le100
  have hsolH : IsModel2Solution P Set.univ (fun _ _ => 0) (fun y _ => barrierB (y 0) • eZ) 0 100 xH pH := by
    refine ⟨by norm_num, isOpen_univ, fun _ _ => trivial,
      fun _ _ _ _ => contDiffAt_const,
      fun y _ t _ => (barrier_field_contDiff.of_le (by simp)).contDiffAt,
      fun t ht => ?_, fun t ht => ?_⟩
    · rcases lt_trichotomy t t_in with hlt | rfl | hgt
      · have hd := hx_deriv_left t ⟨ht.1, hlt.le⟩
        have hnhds : Set.Icc 0 t_in ∈ 𝓝[Set.Icc 0 100] t :=
          mem_nhdsWithin.mpr ⟨Set.Iio t_in, isOpen_Iio, hlt, fun s hs => ⟨hs.2.1, hs.1.le⟩⟩
        exact hd.mono_of_mem_nhdsWithin hnhds
      · rw [← hunion]
        exact (hx_deriv_left t_in ⟨ht_in_pos.le, le_rfl⟩).union
          (hx_deriv_right t_in ⟨le_rfl, ht_in_le100⟩)
      · have hd := hx_deriv_right t ⟨hgt.le, ht.2⟩
        have hnhds : Set.Icc t_in 100 ∈ 𝓝[Set.Icc 0 100] t :=
          mem_nhdsWithin.mpr ⟨Set.Ioi t_in, isOpen_Ioi, hgt, fun s hs => ⟨hs.1.le, hs.2.2⟩⟩
        exact hd.mono_of_mem_nhdsWithin hnhds
    · rcases lt_trichotomy t t_in with hlt | rfl | hgt
      · have hd := hp_deriv_left t ⟨ht.1, hlt.le⟩
        have hnhds : Set.Icc 0 t_in ∈ 𝓝[Set.Icc 0 100] t :=
          mem_nhdsWithin.mpr ⟨Set.Iio t_in, isOpen_Iio, hlt, fun s hs => ⟨hs.2.1, hs.1.le⟩⟩
        exact hd.mono_of_mem_nhdsWithin hnhds
      · rw [← hunion]
        exact (hp_deriv_left t_in ⟨ht_in_pos.le, le_rfl⟩).union
          (hp_deriv_right t_in ⟨le_rfl, ht_in_le100⟩)
      · have hd := hp_deriv_right t ⟨hgt.le, ht.2⟩
        have hnhds : Set.Icc t_in 100 ∈ 𝓝[Set.Icc 0 100] t :=
          mem_nhdsWithin.mpr ⟨Set.Ioi t_in, isOpen_Ioi, hgt, fun s hs => ⟨hs.1.le, hs.2.2⟩⟩
        exact hd.mono_of_mem_nhdsWithin hnhds
  -- (C) Prove γH(100) < 2 = γL(100) by contradiction using the heading-angle conservation law
  have hγH0 : lorentzGamma P (pH 0) = 3 := by
    rw [hpH_on_left 0 ⟨le_rfl, ht_in_pos.le⟩]; exact hγFree 0
  have hγH_lt : lorentzGamma P (pH 100) < 2 := by
    by_contra hge
    push Not at hge
    -- By Part 1&2, γH is antitone and obeys the exact coth law
    obtain ⟨_, h3a_gt⟩ := theorem_3a_parts12 P hsolH
    obtain ⟨hγH_gt1, hγH_coth⟩ := h3a_gt (by rw [hγH0]; norm_num)
    -- γH is antitone on [0, 100], so γH(t) ≥ 2 for all t ∈ [0, 100]
    have hγH_ge2 : ∀ t ∈ Set.Icc (0 : ℝ) 100, 2 ≤ lorentzGamma P (pH t) := by
      intro t ht
      have hderiv := fun (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) 100) =>
        model2_pure_magnetic_gamma_deriv P hsolH hs
      have hanti : AntitoneOn (fun s => lorentzGamma P (pH s)) (Set.Icc 0 100) := by
        refine antitoneOn_of_deriv_nonpos (convex_Icc 0 100)
          (fun s hs => (hderiv s hs).continuousWithinAt)
          (fun s hs => (hderiv s (interior_subset hs)).differentiableWithinAt.mono interior_subset) ?_
        intro s hs
        have hmem := interior_subset hs
        rw [interior_Icc] at hs
        rw [(hderiv s hmem).hasDerivAt (Icc_mem_nhds hs.1 hs.2) |>.deriv]
        have hτp := P.τ₀_pos
        have hnn : 0 ≤ P.τ₀ * (P.q / P.m) ^ 2 * (lorentzGamma P (pH s)) ^ 2 *
            ‖cross3 (betaVec P (pH s)) (barrierB ((xH s) 0) • eZ)‖ ^ 2 := by positivity
        linarith
      exact hge.trans (hanti ht ⟨by norm_num, le_rfl⟩ ht.2)
    -- On [t_in, 100], track x(t) = (α t).1, px(t), py(t), r(t) = √(px^2 + py^2), γ(t) = √(1 + r^2)
    let xC : ℝ → ℝ := fun t => (α t).1
    let pxC : ℝ → ℝ := fun t => (α t).2.2.1
    let pyC : ℝ → ℝ := fun t => (α t).2.2.2
    let γC : ℝ → ℝ := fun t => Real.sqrt (1 + (pxC t ^ 2 + pyC t ^ 2))
    let rC : ℝ → ℝ := fun t => Real.sqrt (pxC t ^ 2 + pyC t ^ 2)
    have hγC_eq : ∀ t ∈ Set.Icc t_in 100, γC t = lorentzGamma P (pH t) := fun t ht => by
      rw [hpH_on_right t ht]
      unfold lorentzGamma uVec
      rw [hm, hc, mul_one, div_one, one_smul, norm_sq_vec3]
      simp [liftP, PiLp.toLp_apply, γC, pxC, pyC]
    have hγC_ge2 : ∀ t ∈ Set.Icc t_in 100, 2 ≤ γC t := fun t ht => by
      rw [hγC_eq t ht]; exact hγH_ge2 t ⟨ht_in_pos.le.trans ht.1, ht.2⟩
    have hrC_sq : ∀ t ∈ Set.Icc t_in 100, 3 ≤ pxC t ^ 2 + pyC t ^ 2 := fun t ht => by
      have h2 := hγC_ge2 t ht
      have hsq : 4 ≤ γC t ^ 2 := by nlinarith
      rw [Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 1 + (pxC t ^ 2 + pyC t ^ 2))] at hsq
      linarith
    have hrC_pos : ∀ t ∈ Set.Icc t_in 100, 0 < rC t := fun t ht =>
      Real.sqrt_pos.mpr (by linarith [hrC_sq t ht])
    have hxC_d : ∀ t ∈ Set.Icc t_in 100, HasDerivWithinAt xC (pxC t / γC t) (Set.Icc t_in 100) t :=
      fun t ht => by
        simpa [Function.comp_def, xC, planarField, pxC, γC] using
          (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ × ℝ)).hasFDerivAt.comp_hasDerivWithinAt t
            (hα_deriv t ht)
    have hpxC_d : ∀ t ∈ Set.Icc t_in 100,
        HasDerivWithinAt pxC
          ((P.q * (barrierB (xC t) + deriv barrierB (xC t) * pxC t) / γC t) * pyC t -
            γC t * barrierB (xC t) ^ 2 * pxC t) (Set.Icc t_in 100) t := fun t ht => by
      have h := ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
        ((ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)).comp
          (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ × ℝ)))).hasFDerivAt.comp_hasDerivWithinAt t
        (hα_deriv t ht)
      have hχ1 := momCutoff_one_of_le ((hα_r2_le t ht).trans (by norm_num))
      refine h.congr_deriv ?_
      simp [planarField, xC, pxC, pyC, γC, hχ1]
    have hpyC_d : ∀ t ∈ Set.Icc t_in 100,
        HasDerivWithinAt pyC
          (-(P.q * (barrierB (xC t) + deriv barrierB (xC t) * pxC t) / γC t) * pxC t -
            γC t * barrierB (xC t) ^ 2 * pyC t) (Set.Icc t_in 100) t := fun t ht => by
      have h := ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
        ((ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)).comp
          (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ × ℝ)))).hasFDerivAt.comp_hasDerivWithinAt t
        (hα_deriv t ht)
      have hχ1 := momCutoff_one_of_le ((hα_r2_le t ht).trans (by norm_num))
      refine h.congr_deriv ?_
      simp [planarField, xC, pxC, pyC, γC, hχ1]
    -- Define heading angle φ(t) = ∫_{t_in}^t (P.q * b(xC s) / γC s) ds + P.q * b(xC t)
    have hxC_cont : ContinuousOn xC (Set.Icc t_in 100) := fun t ht => (hxC_d t ht).continuousWithinAt
    have hγC_cont : ContinuousOn γC (Set.Icc t_in 100) := by
      have hpx_c : ContinuousOn pxC (Set.Icc t_in 100) := fun t ht => (hpxC_d t ht).continuousWithinAt
      have hpy_c : ContinuousOn pyC (Set.Icc t_in 100) := fun t ht => (hpyC_d t ht).continuousWithinAt
      exact Real.continuous_sqrt.comp_continuousOn (continuousOn_const.add ((hpx_c.pow 2).add (hpy_c.pow 2)))
    let g_int : ℝ → ℝ := fun s => P.q * barrierB (xC s) / γC s
    have hg_cont : ContinuousOn g_int (Set.Icc t_in 100) :=
      (continuousOn_const.mul (barrierB_contDiff.continuous.comp_continuousOn hxC_cont)).div
        hγC_cont fun t ht => by linarith [hγC_ge2 t ht]
    let φ : ℝ → ℝ := fun t => (∫ s in t_in..t, g_int s) + P.q * barrierB (xC t)
    have hφ_deriv : ∀ t ∈ Set.Ioo t_in 100,
        HasDerivAt φ (P.q * (barrierB (xC t) + deriv barrierB (xC t) * pxC t) / γC t) t := by
      intro t ht
      have hmem := Set.Ioo_subset_Icc_self ht
      have h1 : HasDerivAt (fun u => ∫ s in t_in..u, g_int s) (g_int t) t := by
        have hsm : StronglyMeasurableAtFilter g_int (𝓝 t) MeasureTheory.volume :=
          ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioo (hg_cont.mono Set.Ioo_subset_Icc_self) t ht
        refine intervalIntegral.integral_hasDerivAt_right
          ((hg_cont.mono (Set.Icc_subset_Icc_right ht.2.le)).intervalIntegrable_of_Icc ht.1.le)
          hsm (hg_cont.continuousAt (Icc_mem_nhds ht.1 ht.2))
      have hb_d : HasDerivAt barrierB (deriv barrierB (xC t)) (xC t) :=
        (barrierB_contDiff.differentiable (by decide) (xC t)).hasDerivAt
      have h2 : HasDerivAt (fun u => P.q * barrierB (xC u))
          (P.q * (deriv barrierB (xC t) * (pxC t / γC t))) t :=
        (hb_d.comp t ((hxC_d t hmem).hasDerivAt (Icc_mem_nhds ht.1 ht.2))).const_mul P.q
      refine (h1.add h2).congr_deriv ?_
      dsimp only [g_int]
      have hγne : γC t ≠ 0 := by linarith [hγC_ge2 t hmem]
      field_simp [hγne]
    -- Unit momentum components ux = px/r, uy = py/r satisfy ux * cos φ - uy * sin φ ≡ 1
    let ux : ℝ → ℝ := fun t => pxC t / rC t
    let uy : ℝ → ℝ := fun t => pyC t / rC t
    let H : ℝ → ℝ := fun t => ux t * Real.cos (φ t) - uy t * Real.sin (φ t)
    have hH_deriv : ∀ t ∈ Set.Ioo t_in 100, HasDerivAt H 0 t := by
      intro t ht
      have hmem := Set.Ioo_subset_Icc_self ht
      have hnhds : Set.Icc t_in 100 ∈ 𝓝 t := Icc_mem_nhds ht.1 ht.2
      have hpx1 := (hpxC_d t hmem).hasDerivAt hnhds
      have hpy1 := (hpyC_d t hmem).hasDerivAt hnhds
      have hr2_pos : 0 < pxC t ^ 2 + pyC t ^ 2 := by linarith [hrC_sq t hmem]
      have hr_pos := hrC_pos t hmem
      have hr_d : HasDerivAt rC (-γC t * barrierB (xC t) ^ 2 * rC t) t := by
        have hsq_d := (hpx1.pow 2).add (hpy1.pow 2)
        have hsqrt_d := hsq_d.sqrt hr2_pos.ne'
        refine hsqrt_d.congr_deriv ?_
        simp only [Pi.add_apply, Pi.pow_apply]
        have hr2_eq : pxC t ^ 2 + pyC t ^ 2 = rC t ^ 2 := (Real.sq_sqrt hr2_pos.le).symm
        change (2 * pxC t ^ 1 * ((P.q * (barrierB (xC t) + deriv barrierB (xC t) * pxC t) / γC t) * pyC t -
            γC t * barrierB (xC t) ^ 2 * pxC t) +
          2 * pyC t ^ 1 * (-(P.q * (barrierB (xC t) + deriv barrierB (xC t) * pxC t) / γC t) * pxC t -
            γC t * barrierB (xC t) ^ 2 * pyC t)) / (2 * rC t) = _
        have hγne : γC t ≠ 0 := by linarith [hγC_ge2 t hmem]
        field_simp [hr_pos.ne', hγne]
        rw [← hr2_eq]
        ring
      set omega := P.q * (barrierB (xC t) + deriv barrierB (xC t) * pxC t) / γC t
      have hux_d : HasDerivAt ux (omega * uy t) t := by
        have h := hpx1.div hr_d hr_pos.ne'
        refine h.congr_deriv ?_
        dsimp only [uy, omega]
        field_simp [hr_pos.ne']
        ring
      have huy_d : HasDerivAt uy (-omega * ux t) t := by
        have h := hpy1.div hr_d hr_pos.ne'
        refine h.congr_deriv ?_
        dsimp only [ux, omega]
        field_simp [hr_pos.ne']
        ring
      have hφ1 := hφ_deriv t ht
      have hcos_d := (Real.hasDerivAt_cos (φ t)).comp t hφ1
      have hsin_d := (Real.hasDerivAt_sin (φ t)).comp t hφ1
      refine ((hux_d.mul hcos_d).sub (huy_d.mul hsin_d)).congr_deriv ?_
      simp only [Function.comp_apply]
      dsimp only [omega]
      ring
    have hH_cont : ContinuousOn H (Set.Icc t_in 100) := by
      have hpx_c : ContinuousOn pxC (Set.Icc t_in 100) := fun t ht => (hpxC_d t ht).continuousWithinAt
      have hpy_c : ContinuousOn pyC (Set.Icc t_in 100) := fun t ht => (hpyC_d t ht).continuousWithinAt
      have hr_c : ContinuousOn rC (Set.Icc t_in 100) :=
        Real.continuous_sqrt.comp_continuousOn ((hpx_c.pow 2).add (hpy_c.pow 2))
      have hux_c : ContinuousOn ux (Set.Icc t_in 100) := hpx_c.div hr_c fun t ht => (hrC_pos t ht).ne'
      have huy_c : ContinuousOn uy (Set.Icc t_in 100) := hpy_c.div hr_c fun t ht => (hrC_pos t ht).ne'
      have hφ_c : ContinuousOn φ (Set.Icc t_in 100) := by
        have h1 : ContinuousOn (fun t => ∫ s in t_in..t, g_int s) (Set.Icc t_in 100) := by
          intro t ht
          have hint : IntervalIntegrable g_int MeasureTheory.volume t_in 100 :=
            hg_cont.intervalIntegrable_of_Icc ht_in_le100
          have hprim := intervalIntegral.continuousOn_primitive_interval' hint Set.left_mem_uIcc
          rw [Set.uIcc_of_le ht_in_le100] at hprim
          exact hprim.continuousWithinAt ht
        exact h1.add (continuousOn_const.mul (barrierB_contDiff.continuous.comp_continuousOn hxC_cont))
      exact (hux_c.mul (Real.continuous_cos.comp_continuousOn hφ_c)).sub
        (huy_c.mul (Real.continuous_sin.comp_continuousOn hφ_c))
    have hH_const : ∀ t ∈ Set.Icc t_in 100, H t = 1 := by
      intro t ht
      have hftc : (∫ _ in t_in..t, (0 : ℝ)) = H t - H t_in :=
        intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1
          (hH_cont.mono (Set.Icc_subset_Icc_right ht.2))
          (fun s hs => hH_deriv s ⟨hs.1, hs.2.trans_le ht.2⟩)
          intervalIntegrable_const
      simp only [intervalIntegral.integral_zero] at hftc
      have hH0 : H t_in = 1 := by
        have hφ0 : φ t_in = 0 := by
          dsimp only [φ, xC]
          rw [intervalIntegral.integral_same, hα0]
          simp [z₀, barrierB_zero_of_nonpos le_rfl]
        have hux0 : ux t_in = 1 := by
          dsimp only [ux, pxC, pyC, rC]
          rw [hα0]
          dsimp only [z₀]
          have hpos : (0 : ℝ) < 2 * Real.sqrt 2 := by positivity
          rw [zero_pow two_ne_zero, add_zero, Real.sqrt_sq hpos.le, div_self hpos.ne']
        have huy0 : uy t_in = 0 := by
          dsimp only [uy, pyC]; rw [hα0]; simp [z₀]
        dsimp only [H]
        rw [hφ0, hux0, huy0, Real.cos_zero, Real.sin_zero]; ring
      linarith
    have hux_eq_cos : ∀ t ∈ Set.Icc t_in 100, ux t = Real.cos (φ t) := fun t ht => by
      have h1 := hH_const t ht
      have hr2 : ux t ^ 2 + uy t ^ 2 = 1 := by
        dsimp only [ux, uy, rC]
        have hpos : 0 < pxC t ^ 2 + pyC t ^ 2 := by linarith [hrC_sq t ht]
        rw [div_pow, div_pow, ← add_div, Real.sq_sqrt hpos.le, div_self hpos.ne']
      have hcs := Real.cos_sq_add_sin_sq (φ t)
      have hsum : (ux t - Real.cos (φ t)) ^ 2 + (uy t + Real.sin (φ t)) ^ 2 = 0 := by
        dsimp only [H] at h1
        nlinarith [hr2, hcs, h1]
      have hsq0 : (ux t - Real.cos (φ t)) ^ 2 = 0 := by
        nlinarith [sq_nonneg (ux t - Real.cos (φ t)), sq_nonneg (uy t + Real.sin (φ t))]
      linarith [sq_eq_zero_iff.mp hsq0]
    -- On [t_in, t_in + 1.2] ⊂ [t_in, 100]: |φ(t)| ≤ 0.8, so cos(φ(t)) ≥ 0.68, so xC'(t) ≥ 0.58
    have ht12_le : t_in + 6 / 5 ≤ 100 := by linarith [ht_in_lt96]
    have hφ_bd : ∀ t ∈ Set.Icc t_in (t_in + 6 / 5), |φ t| ≤ 4 / 5 := by
      intro t ht
      have hsub : Set.Icc t_in t ⊆ Set.Icc t_in 100 :=
        Set.Icc_subset_Icc_right (ht.2.trans ht12_le)
      have hg_bd : ∀ s ∈ Set.Icc t_in t, ‖g_int s‖ ≤ 1 / 4 := fun s hs => by
        dsimp only [g_int]
        rw [Real.norm_eq_abs, abs_div, abs_mul, hq, one_mul,
            abs_of_nonneg (barrierB_bounds (xC s)).1,
            abs_of_pos (by linarith [hγC_ge2 s (hsub hs)] : 0 < γC s)]
        have hb1 := (barrierB_bounds (xC s)).2
        have hγ2 := hγC_ge2 s (hsub hs)
        rw [div_le_iff₀ (by linarith : 0 < γC s)]
        linarith
      have hint_bd : |∫ s in t_in..t, g_int s| ≤ (1 / 4 : ℝ) * (t - t_in) := by
        have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := t_in) (b := t)
          (C := 1 / 4) (f := g_int) fun s hs => by
          rw [Set.uIoc_of_le ht.1] at hs
          exact hg_bd s (Set.Ioc_subset_Icc_self hs)
        rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr ht.1)] at h
        linarith
      have hb_bd : |P.q * barrierB (xC t)| ≤ 1 / 2 := by
        rw [abs_mul, hq, one_mul, abs_of_nonneg (barrierB_bounds (xC t)).1]
        exact (barrierB_bounds (xC t)).2
      calc |φ t|
        _ ≤ |∫ s in t_in..t, g_int s| + |P.q * barrierB (xC t)| := abs_add_le _ _
        _ ≤ (1 / 4 : ℝ) * (t - t_in) + 1 / 2 := by linarith
        _ ≤ 4 / 5 := by linarith [ht.2]
    have hxC_deriv_lb : ∀ t ∈ Set.Icc t_in (t_in + 6 / 5), (29 / 50 : ℝ) ≤ pxC t / γC t := by
      intro t ht
      have hmem : t ∈ Set.Icc t_in 100 := ⟨ht.1, ht.2.trans ht12_le⟩
      have hcos_lb : (17 / 25 : ℝ) ≤ Real.cos (φ t) := by
        have h1 := one_sub_sq_div_two_le_cos (φ t)
        have h2 : φ t ^ 2 ≤ (4 / 5 : ℝ) ^ 2 := by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hφ_bd t ht) 2
        nlinarith
      have hβ_lb : Real.sqrt 3 / 2 ≤ rC t / γC t := by
        have hγ2 := hγC_ge2 t hmem
        have hγ_pos : 0 < γC t := by linarith
        have hsq : (Real.sqrt 3 / 2) ^ 2 ≤ (rC t / γC t) ^ 2 := by
          rw [div_pow, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3),
              Real.sq_sqrt (by linarith [hrC_sq t hmem] : 0 ≤ pxC t ^ 2 + pyC t ^ 2),
              Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 1 + (pxC t ^ 2 + pyC t ^ 2))]
          have hden : 0 < 1 + (pxC t ^ 2 + pyC t ^ 2) := by positivity
          rw [div_le_div_iff₀ (by norm_num) hden]
          linarith [hrC_sq t hmem]
        exact le_of_sq_le_sq hsq (div_nonneg (hrC_pos t hmem).le hγ_pos.le)
      have hsplit : pxC t / γC t = (rC t / γC t) * ux t := by
        dsimp only [ux]
        have hrne := (hrC_pos t hmem).ne'
        have hγne : γC t ≠ 0 := by linarith [hγC_ge2 t hmem]
        field_simp [hrne, hγne]
      rw [hsplit, hux_eq_cos t hmem]
      have hprod : (29 / 50 : ℝ) ≤ (Real.sqrt 3 / 2) * (17 / 25 : ℝ) := by
        have hsq : ((29 / 50 : ℝ)) ^ 2 ≤ ((Real.sqrt 3 / 2) * (17 / 25 : ℝ)) ^ 2 := by
          rw [mul_pow, div_pow, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
          norm_num
        exact le_of_sq_le_sq hsq (by positivity)
      calc (29 / 50 : ℝ)
        _ ≤ (Real.sqrt 3 / 2) * (17 / 25 : ℝ) := hprod
        _ ≤ (rC t / γC t) * Real.cos (φ t) :=
            mul_le_mul hβ_lb hcos_lb (by norm_num) (div_nonneg (hrC_pos t hmem).le (by linarith [hγC_ge2 t hmem]))
    -- Therefore xC(t) ≥ 1/10 on [t_in + 9/50, t_in + 6/5]
    have hxC_ge : ∀ t ∈ Set.Icc (t_in + 9 / 50) (t_in + 6 / 5), (1 / 10 : ℝ) ≤ xC t := by
      intro t ht
      have hsub : Set.Icc t_in t ⊆ Set.Icc t_in (t_in + 6 / 5) := Set.Icc_subset_Icc_right ht.2
      have hsub100 : Set.Icc t_in t ⊆ Set.Icc t_in 100 :=
        hsub.trans (Set.Icc_subset_Icc_right ht12_le)
      have hpx_c : ContinuousOn pxC (Set.Icc t_in 100) := fun s hs => (hpxC_d s hs).continuousWithinAt
      have hratio_c : ContinuousOn (fun s => pxC s / γC s) (Set.Icc t_in t) :=
        (hpx_c.mono hsub100).div (hγC_cont.mono hsub100) fun s hs => by
          linarith [hγC_ge2 s (hsub100 hs)]
      have hftc : (∫ s in t_in..t, pxC s / γC s) = xC t - xC t_in :=
        intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by linarith [ht.1])
          (hxC_cont.mono hsub100)
          (fun s hs => (hxC_d s (hsub100 (Set.Ioo_subset_Icc_self hs))).hasDerivAt
            (Icc_mem_nhds hs.1 (hs.2.trans_le (ht.2.trans ht12_le))))
          (hratio_c.intervalIntegrable_of_Icc (by linarith [ht.1]))
      have hmono : (∫ _ in t_in..t, (29 / 50 : ℝ)) ≤ ∫ s in t_in..t, pxC s / γC s :=
        intervalIntegral.integral_mono_on (by linarith [ht.1]) intervalIntegrable_const
          (hratio_c.intervalIntegrable_of_Icc (by linarith [ht.1]))
          fun s hs => hxC_deriv_lb s (hsub hs)
      rw [intervalIntegral.integral_const, smul_eq_mul, hftc] at hmono
      have hx0 : xC t_in = 0 := by dsimp only [xC]; rw [hα0]
      linarith [ht.1]
    -- Compute lower bound on action I_B(100) ≥ 1.02 * (1/4) = 51/200 = 0.255
    set f_act : ℝ → ℝ := fun s =>
      (‖cross3 (betaVec P (pH s)) (barrierB ((xH s) 0) • eZ)‖ / betaMag P (pH s)) ^ 2
    have hf_act_cont : ContinuousOn f_act (Set.Icc 0 100) := by
      have hxH_c : ContinuousOn xH (Set.Icc 0 100) := fun s hs => (hsolH.hx_deriv s hs).continuousWithinAt
      have hpH_c : ContinuousOn pH (Set.Icc 0 100) := fun s hs => (hsolH.hp_deriv s hs).continuousWithinAt
      have hγH_c : ContinuousOn (fun s => lorentzGamma P (pH s)) (Set.Icc 0 100) := by
        have h1 := continuous_norm.comp_continuousOn (hpH_c.const_smul (1 / (P.m * P.c)))
        exact Real.continuous_sqrt.comp_continuousOn (continuousOn_const.add (h1.pow 2))
      have hvH_c : ContinuousOn (fun s => vVec P (pH s)) (Set.Icc 0 100) :=
        (continuousOn_const.div (hγH_c.mul continuousOn_const) fun s _ =>
          mul_ne_zero (lorentzGamma_pos P (pH s)).ne' P.hm.ne').smul hpH_c
      have hβH_c : ContinuousOn (fun s => betaVec P (pH s)) (Set.Icc 0 100) :=
        hvH_c.const_smul (1 / P.c)
      have hBH_c : ContinuousOn (fun s => barrierB ((xH s) 0) • eZ) (Set.Icc 0 100) :=
        (barrierB_contDiff.continuous.comp_continuousOn
          ((PiLp.continuous_apply 2 _ (0 : Fin 3)).comp_continuousOn hxH_c)).smul continuousOn_const
      have hcr_c : ContinuousOn (fun s => cross3 (betaVec P (pH s)) (barrierB ((xH s) 0) • eZ))
          (Set.Icc 0 100) :=
        continuous_cross3.comp_continuousOn (hβH_c.prodMk hBH_c)
      exact ((continuous_norm.comp_continuousOn hcr_c).div
        (continuous_norm.comp_continuousOn hβH_c)
        fun s hs => ((betaMag_pos_iff P (pH s)).mpr (hγH_gt1 s hs)).ne').pow 2
    have hf_act_on : ∀ s ∈ Set.Icc (t_in + 9 / 50) (t_in + 6 / 5), f_act s = 1 / 4 := by
      intro s hs
      have hmem : s ∈ Set.Icc t_in 100 := ⟨by linarith [hs.1], hs.2.trans ht12_le⟩
      have hx0_eq : (xH s) 0 = xC s := by
        rw [hxH_on_right s hmem]; simp [liftX, xC, PiLp.toLp_apply]
      have hb_half : barrierB ((xH s) 0) = 1 / 2 := by
        rw [hx0_eq]; exact barrierB_half_of_ge (hxC_ge s hs)
      have hp_eq : pH s = liftP (α s) := hpH_on_right s hmem
      have hβ_z : (betaVec P (pH s)) 2 = 0 := by
        unfold betaVec vVec
        rw [hp_eq]
        simp [liftP]
      have hcross_sq : ‖cross3 (betaVec P (pH s)) (barrierB ((xH s) 0) • eZ)‖ ^ 2 =
          (1 / 4 : ℝ) * (betaMag P (pH s)) ^ 2 := by
        rw [hb_half, cross3_smul_right, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
            mul_pow, norm_sq_vec3]
        unfold betaMag
        rw [norm_sq_vec3]
        simp [cross3, eZ, PiLp.toLp_apply, hβ_z]
        ring
      dsimp only [f_act]
      rw [div_pow, hcross_sq]
      have hβne : betaMag P (pH s) ≠ 0 :=
        ((betaMag_pos_iff P (pH s)).mpr (hγH_gt1 s ⟨ht_in_pos.le.trans hmem.1, hmem.2⟩)).ne'
      field_simp [hβne]
    set tA := t_in + 9 / 50
    set tB := t_in + 6 / 5
    have h0_tA : 0 ≤ tA := by dsimp only [tA]; linarith [ht_in_pos]
    have htA_tB : tA ≤ tB := by norm_num [tA, tB]
    have htB_100 : tB ≤ 100 := ht12_le
    have hsplit1 : (∫ s in (0 : ℝ)..100, f_act s) =
        (∫ s in (0 : ℝ)..tA, f_act s) + (∫ s in tA..tB, f_act s) + (∫ s in tB..100, f_act s) := by
      have hi1 : IntervalIntegrable f_act MeasureTheory.volume 0 tA :=
        (hf_act_cont.mono (Set.Icc_subset_Icc_right (htA_tB.trans htB_100))).intervalIntegrable_of_Icc h0_tA
      have hi2 : IntervalIntegrable f_act MeasureTheory.volume tA tB :=
        (hf_act_cont.mono (Set.Icc_subset_Icc h0_tA htB_100)).intervalIntegrable_of_Icc htA_tB
      have hi3 : IntervalIntegrable f_act MeasureTheory.volume tB 100 :=
        (hf_act_cont.mono (Set.Icc_subset_Icc_left (h0_tA.trans htA_tB))).intervalIntegrable_of_Icc htB_100
      rw [intervalIntegral.integral_add_adjacent_intervals hi1 hi2,
          intervalIntegral.integral_add_adjacent_intervals (hi1.trans hi2) hi3]
    have hmid : (∫ s in tA..tB, f_act s) = 51 / 200 := by
      have heq : (∫ s in tA..tB, f_act s) = ∫ _ in tA..tB, (1 / 4 : ℝ) :=
        intervalIntegral.integral_congr fun s hs => by
          rw [Set.uIcc_of_le htA_tB] at hs
          exact hf_act_on s hs
      rw [heq, intervalIntegral.integral_const, smul_eq_mul]
      dsimp only [tA, tB]
      ring
    have hnn1 : 0 ≤ ∫ s in (0 : ℝ)..tA, f_act s :=
      intervalIntegral.integral_nonneg h0_tA fun s _ => sq_nonneg _
    have hnn3 : 0 ≤ ∫ s in tB..100, f_act s :=
      intervalIntegral.integral_nonneg htB_100 fun s _ => sq_nonneg _
    have hIB_lb : (51 / 200 : ℝ) ≤
        P.τ₀ * (P.q / P.m) ^ 2 * ∫ s in (0 : ℝ)..100, f_act s := by
      rw [hτ, hm, div_one, hq2, one_mul, one_mul, hsplit1, hmid]
      linarith
    -- Now compare arccoth 3 + I_B(100) > arccoth 2
    have hlog_lt : Real.log (3 / 2 : ℝ) < 51 / 100 := by
      rw [Real.log_lt_iff_lt_exp (by norm_num)]
      have hexp := Real.add_one_le_exp (51 / 100 : ℝ)
      linarith
    have harc_lt : arccoth 2 < arccoth 3 +
        P.τ₀ * (P.q / P.m) ^ 2 * ∫ s in (0 : ℝ)..100, f_act s := by
      unfold arccoth
      have hlog_diff : Real.log ((2 + 1) / (2 - 1) : ℝ) - Real.log ((3 + 1) / (3 - 1) : ℝ) =
          Real.log (3 / 2 : ℝ) := by
        rw [← Real.log_div (by norm_num) (by norm_num)]
        norm_num
      linarith
    have hcoth_100 := (hγH_coth 100 ⟨by norm_num, le_rfl⟩).1
    rw [hγH0] at hcoth_100
    have hlt_coth : coth (arccoth 3 + P.τ₀ * (P.q / P.m) ^ 2 * ∫ s in (0 : ℝ)..100, f_act s) <
        coth (arccoth 2) :=
      coth_strictAntiOn (arccoth_pos (by norm_num))
        (lt_trans (arccoth_pos (by norm_num : (1 : ℝ) < 2)) harc_lt) harc_lt
    rw [coth_arccoth (by norm_num : (1 : ℝ) < 2)] at hlt_coth
    change lorentzGamma P (pH 100) =
        coth (arccoth 3 + P.τ₀ * (P.q / P.m) ^ 2 * ∫ s in (0 : ℝ)..100, f_act s) at hcoth_100
    exact absurd (hcoth_100 ▸ hge) (not_le.mpr hlt_coth)
  -- Assemble all witnesses
  refine ⟨barrierB, xL, pL, xH, pH, barrierB_contDiff, barrierB_bounds,
    fun u hu => barrierB_zero_of_nonpos hu,
    fun u hu => barrierB_half_of_ge hu,
    hsolL, hsolH, ?_, ?_, ?_, ?_, hγL 0, hγH0, hγL 100, ?_⟩
  · simp [xL]
  · rw [hxH_on_left 0 ⟨le_rfl, ht_in_pos.le⟩]; simp [xFree]
  · rfl
  · rw [hpH_on_left 0 ⟨le_rfl, ht_in_pos.le⟩]
  · rw [hγL 100]; exact hγH_lt

theorem theorem_3a_pure_magnetic_cooling_proof :
    (∀ (P : PhysParams) {T : ℝ} {Ω : Set Vec3} {B : Vec3 → Vec3} {x p : ℝ → Vec3},
      IsModel2Solution P Ω (fun _ _ => 0) (fun y _ => B y) 0 T x p →
      (lorentzGamma P (p 0) = 1 → ∀ t ∈ Set.Icc 0 T, lorentzGamma P (p t) = 1) ∧
      (1 < lorentzGamma P (p 0) →
        (∀ t ∈ Set.Icc 0 T, 1 < lorentzGamma P (p t)) ∧
        ∀ t ∈ Set.Icc 0 T,
          let I_B := P.τ₀ * (P.q / P.m) ^ 2 *
            ∫ s in (0 : ℝ)..t, (‖cross3 (betaVec P (p s)) (B (x s))‖ / betaMag P (p s)) ^ 2
          lorentzGamma P (p t) = coth (arccoth (lorentzGamma P (p 0)) + I_B) ∧
          (0 < I_B → lorentzGamma P (p t) ≤ coth I_B ∧ coth I_B ≤ 1 + I_B⁻¹))) ∧
    (∀ {γ₀ I : ℝ}, 1 < γ₀ → 0 ≤ I →
      HasDerivAt (fun g => coth (arccoth g + I))
        ((coth (arccoth γ₀ + I) ^ 2 - 1) / (γ₀ ^ 2 - 1)) γ₀ ∧
      0 < (coth (arccoth γ₀ + I) ^ 2 - 1) / (γ₀ ^ 2 - 1)) ∧
    (∀ (P : PhysParams), P.m = 1 → P.c = 1 → |P.q| = 1 → P.τ₀ = 1 →
      ∃ (b : ℝ → ℝ) (xL pL xH pH : ℝ → Vec3), ContDiff ℝ ∞ b ∧
        (∀ u, 0 ≤ b u ∧ b u ≤ 1 / 2) ∧
        (∀ u ≤ 0, b u = 0) ∧
        (∀ u, (1 / 10 : ℝ) ≤ u → b u = 1 / 2) ∧
        IsModel2Solution P Set.univ (fun _ _ => 0) (fun y _ => b (y 0) • eZ) 0 100 xL pL ∧
        IsModel2Solution P Set.univ (fun _ _ => 0) (fun y _ => b (y 0) • eZ) 0 100 xH pH ∧
        xL 0 = (-90 : ℝ) • eX ∧ xH 0 = (-90 : ℝ) • eX ∧
        pL 0 = (Real.sqrt 3) • eX ∧ pH 0 = (2 * Real.sqrt 2) • eX ∧
        lorentzGamma P (pL 0) = 2 ∧ lorentzGamma P (pH 0) = 3 ∧
        lorentzGamma P (pL 100) = 2 ∧ lorentzGamma P (pH 100) < lorentzGamma P (pL 100)) :=
  ⟨theorem_3a_parts12, theorem_3a_part3, theorem_3a_part4⟩

end RadiationReaction
