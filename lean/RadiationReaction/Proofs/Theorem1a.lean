-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import RadiationReaction.Defs
public import RadiationReaction.Witnesses
public import RadiationReaction.Proofs.LemmaBallCurv
public import RadiationReaction.Proofs.Kinematics

open scoped ContDiff RealInnerProductSpace
open Filter Topology

@[expose] public section

namespace RadiationReaction

/-!
# Proofs of Theorem 1(a): Model 1 3D Radiative Hillas--Curvature Ceiling,
Asymptotic Sharpness, Constructive $C^\infty$ Circle-Plus-Chord Witness, and Exact Minimax $< 1.668$
-/

/-! ### Auxiliary `PhiHat` Identities and Scaling Bounds -/

private lemma PhiHat_le_pow_four {γ : ℝ} (hγ : 1 ≤ γ) : PhiHat γ ≤ γ ^ 4 := by
  unfold PhiHat
  have hγ0 : 0 < γ := by linarith
  have hnn : 0 ≤ γ ^ 2 - 1 := by nlinarith
  have h1 : (γ ^ 2 - 1) ^ ((5 : ℝ) / 2) ≤ (γ ^ 2) ^ ((5 : ℝ) / 2) :=
    Real.rpow_le_rpow hnn (by linarith) (by norm_num)
  have h2 : (γ ^ 2) ^ ((5 : ℝ) / 2) = γ ^ 5 := by
    rw [← Real.rpow_natCast γ 2, ← Real.rpow_mul hγ0.le]
    norm_num
  rw [h2] at h1
  rw [div_le_iff₀ hγ0]
  linarith [show γ ^ 4 * γ = γ ^ 5 by ring]

private lemma PhiHat_ge_quarter_pow_four {γ : ℝ} (hγ : 2 ≤ γ) :
    (1 / 4 : ℝ) * γ ^ 4 ≤ PhiHat γ := by
  unfold PhiHat
  have hγ0 : 0 < γ := by linarith
  have hsub : (3 / 4 : ℝ) * γ ^ 2 ≤ γ ^ 2 - 1 := by nlinarith
  have hnn : 0 ≤ (3 / 4 : ℝ) * γ ^ 2 := by positivity
  have h1 : ((3 / 4 : ℝ) * γ ^ 2) ^ ((5 : ℝ) / 2) ≤ (γ ^ 2 - 1) ^ ((5 : ℝ) / 2) :=
    Real.rpow_le_rpow hnn hsub (by norm_num)
  have h2 : ((3 / 4 : ℝ) * γ ^ 2) ^ ((5 : ℝ) / 2) =
      (3 / 4 : ℝ) ^ ((5 : ℝ) / 2) * γ ^ 5 := by
    rw [Real.mul_rpow (by norm_num) (sq_nonneg γ), ← Real.rpow_natCast γ 2,
        ← Real.rpow_mul hγ0.le]
    norm_num
  have h3 : (1 / 4 : ℝ) ≤ (3 / 4 : ℝ) ^ ((5 : ℝ) / 2) := by
    have hsq : ((1 / 4 : ℝ)) ^ 2 ≤ ((3 / 4 : ℝ) ^ ((5 : ℝ) / 2)) ^ 2 := by
      have hr : ((3 / 4 : ℝ) ^ ((5 : ℝ) / 2)) ^ 2 = (3 / 4 : ℝ) ^ (5 : ℕ) := by
        rw [← Real.rpow_natCast ((3 / 4 : ℝ) ^ ((5 : ℝ) / 2)) 2,
            ← Real.rpow_mul (by norm_num)]
        norm_num
      rw [hr]
      norm_num
    exact le_of_sq_le_sq hsq (by positivity)
  rw [le_div_iff₀ hγ0]
  have h4 : (1 / 4 : ℝ) * γ ^ 5 ≤ (3 / 4 : ℝ) ^ ((5 : ℝ) / 2) * γ ^ 5 :=
    mul_le_mul_of_nonneg_right h3 (by positivity)
  linarith [show (1 / 4 : ℝ) * γ ^ 4 * γ = (1 / 4 : ℝ) * γ ^ 5 by ring]

private lemma PhiHat_scale_ge {s γ : ℝ} (hs : 1 ≤ s) (hγ : 1 ≤ γ) :
    s ^ 4 * PhiHat γ ≤ PhiHat (s * γ) := by
  unfold PhiHat
  have hs0 : 0 < s := by linarith
  have hγ0 : 0 < γ := by linarith
  have hnn : 0 ≤ γ ^ 2 - 1 := by nlinarith
  have hsub : s ^ 2 * (γ ^ 2 - 1) ≤ (s * γ) ^ 2 - 1 := by nlinarith
  have h1 : (s ^ 2 * (γ ^ 2 - 1)) ^ ((5 : ℝ) / 2) ≤ ((s * γ) ^ 2 - 1) ^ ((5 : ℝ) / 2) :=
    Real.rpow_le_rpow (by positivity) hsub (by norm_num)
  have h2 : (s ^ 2 * (γ ^ 2 - 1)) ^ ((5 : ℝ) / 2) = s ^ 5 * (γ ^ 2 - 1) ^ ((5 : ℝ) / 2) := by
    rw [Real.mul_rpow (sq_nonneg s) hnn, ← Real.rpow_natCast s 2, ← Real.rpow_mul hs0.le]
    norm_num
  rw [h2] at h1
  rw [le_div_iff₀ (mul_pos hs0 hγ0)]
  have heq : s ^ 4 * ((γ ^ 2 - 1) ^ ((5 : ℝ) / 2) / γ) * (s * γ) =
      s ^ 5 * (γ ^ 2 - 1) ^ ((5 : ℝ) / 2) := by
    field_simp [hγ0.ne']
  linarith

private lemma invOnIci_PhiHat_ge_rpow {y : ℝ} (hy : 0 ≤ y) :
    y ^ ((1 : ℝ) / 4) ≤ invOnIci PhiHat y := by
  obtain ⟨_, _, _, _, _, hright, _⟩ := theorem_1_phiHat_bijection_proof
  obtain ⟨hEq, hge⟩ := hright y hy
  have h1 : y ≤ (invOnIci PhiHat y) ^ 4 := by
    simpa only [hEq] using PhiHat_le_pow_four hge
  have h2 : y ^ ((1 : ℝ) / 4) ≤ ((invOnIci PhiHat y) ^ 4) ^ ((1 : ℝ) / 4) :=
    Real.rpow_le_rpow hy h1 (by norm_num)
  have h3 : ((invOnIci PhiHat y) ^ 4) ^ ((1 : ℝ) / 4) = invOnIci PhiHat y := by
    rw [← Real.rpow_natCast _ 4, ← Real.rpow_mul (by linarith)]
    norm_num
  linarith

private lemma invOnIci_PhiHat_le_of_le {y γ : ℝ} (hy : 0 ≤ y) (hγ : 1 ≤ γ)
    (h : y ≤ PhiHat γ) : invOnIci PhiHat y ≤ γ := by
  obtain ⟨hmono, _, _, _, _, hright, _⟩ := theorem_1_phiHat_bijection_proof
  obtain ⟨hEq, hge⟩ := hright y hy
  by_contra hlt
  push Not at hlt
  have := hmono hγ hge hlt
  linarith

private lemma hillasCeiling_bddBelow_PhiHat (γ₀ G D : ℝ) (hD : 0 ≤ D) :
    BddBelow ((fun Λ : ℝ => max γ₀ (invOnIci PhiHat (Λ * G ^ 4)) + D * hillasFactor Λ) '' Set.Ioi 1) := by
  refine ⟨γ₀, ?_⟩
  rintro _ ⟨Λ, hΛ, rfl⟩
  have hhf := (hillasFactor_pos hΛ).le
  have h1 : γ₀ ≤ max γ₀ (invOnIci PhiHat (Λ * G ^ 4)) := le_max_left _ _
  nlinarith

private lemma hillasCeiling_le_of_gt_one (γ₀ G D Λ : ℝ) (hD : 0 ≤ D) (hΛ : 1 < Λ) :
    hillasCeiling PhiHat γ₀ G D ≤ max γ₀ (invOnIci PhiHat (Λ * G ^ 4)) + D * hillasFactor Λ :=
  csInf_le (hillasCeiling_bddBelow_PhiHat γ₀ G D hD) ⟨Λ, hΛ, rfl⟩

/-! ### Proof of `theorem_1a_hillas_model1_proof` -/

theorem theorem_1a_hillas_model1_proof
    (P : PhysParams) {R E₀ t₀ t₁ : ℝ} (hR : 0 < R) (hE₀ : 0 ≤ E₀)
    {E B : Vec3 → ℝ → Vec3} {x p : ℝ → Vec3}
    (hsol : IsModel1Solution P E B t₀ t₁ x p)
    (hball : ∀ t ∈ Set.Icc t₀ t₁, ‖x t‖ ≤ R)
    (hE : ∀ t ∈ Set.Icc t₀ t₁, ‖E (x t) t‖ ≤ E₀) :
    (E₀ = 0 → AntitoneOn (fun t => lorentzGamma P (p t)) (Set.Icc t₀ t₁) ∧
      ∀ t ∈ Set.Icc t₀ t₁, lorentzGamma P (p t) ≤ lorentzGamma P (p t₀)) ∧
    (0 < E₀ → ∀ t ∈ Set.Icc t₀ t₁,
      lorentzGamma P (p t) ≤
        hillasCeiling PhiHat (lorentzGamma P (p t₀)) (gamma_curv P E₀ R) (Delta_lin P E₀ R)) := by
  have _ := hE₀
  have hp_cont : ContinuousOn p (Set.Icc t₀ t₁) := hsol.hp_c1.continuousOn
  have hγ_cont : ContinuousOn (fun t => lorentzGamma P (p t)) (Set.Icc t₀ t₁) := by
    have h1 : ContinuousOn (fun t => ‖uVec P (p t)‖) (Set.Icc t₀ t₁) :=
      continuous_norm.comp_continuousOn (hp_cont.const_smul (1 / (P.m * P.c)))
    exact Continuous.comp_continuousOn Real.continuous_sqrt
      (continuousOn_const.add (h1.pow 2))
  constructor
  · intro hE0
    have hanti : AntitoneOn (fun t => lorentzGamma P (p t)) (Set.Icc t₀ t₁) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc t₀ t₁) hγ_cont ?_ ?_
      · intro t ht
        rw [interior_Icc] at ht
        exact ((model1_gamma_deriv P hsol (Set.Ioo_subset_Icc_self ht)).hasDerivAt
          (Icc_mem_nhds ht.1 ht.2)).differentiableAt.differentiableWithinAt
      · intro t ht
        rw [interior_Icc] at ht
        have htc := Set.Ioo_subset_Icc_self ht
        have hd := (model1_gamma_deriv P hsol htc).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
        rw [hd.deriv]
        have hEt : E (x t) t = 0 := by
          have := hE t htc
          rw [hE0] at this
          exact norm_le_zero_iff.mp this
        rw [hEt, inner_zero_left, mul_zero, zero_sub]
        have hPrad := P_rad_nonneg P 0 (B (x t) t) (p t)
        have hβ2 : 0 ≤ (betaMag P (p t)) ^ 2 := sq_nonneg _
        have hden : 0 < P.m * P.c ^ 2 := mul_pos P.hm (sq_pos_of_pos P.hc)
        have : 0 ≤ (betaMag P (p t)) ^ 2 * P_rad P 0 (B (x t) t) (p t) / (P.m * P.c ^ 2) :=
          div_nonneg (mul_nonneg hβ2 hPrad) hden.le
        linarith
    exact ⟨hanti, fun t ht => hanti ⟨le_rfl, hsol.ht⟩ ht ht.1⟩
  · intro hE0 t₂ ht₂
    unfold hillasCeiling
    refine le_csInf ⟨_, ⟨2, by norm_num, rfl⟩⟩ ?_
    rintro _ ⟨Λ, hΛ, rfl⟩
    rw [Set.mem_Ioi] at hΛ
    set G := gamma_curv P E₀ R
    set D := Delta_lin P E₀ R
    set γ_star := max (lorentzGamma P (p t₀)) (invOnIci PhiHat (Λ * G ^ 4))
    have hG_pos : 0 < G := P.gamma_curv_pos hE0 hR
    have hD_pos : 0 < D := P.Delta_lin_pos hE0 hR
    have hΛG_pos : 0 < Λ * G ^ 4 := mul_pos (by linarith) (pow_pos hG_pos 4)
    obtain ⟨hmono, _, _, _, _, hright, _⟩ := theorem_1_phiHat_bijection_proof
    have hinv_spec := hright (Λ * G ^ 4) hΛG_pos.le
    have hinv_gt1 : 1 < invOnIci PhiHat (Λ * G ^ 4) := by
      rcases eq_or_lt_of_le hinv_spec.2 with h1 | hgt
      · exfalso; rw [← h1, PhiHat_one] at hinv_spec; linarith
      · exact hgt
    have hγstar_gt1 : 1 < γ_star := lt_of_lt_of_le hinv_gt1 (le_max_right _ _)
    -- If γ(t₂) ≤ γ_star, trivial
    rcases le_or_gt (lorentzGamma P (p t₂)) γ_star with hle | hgt
    · have := mul_pos hD_pos (hillasFactor_pos hΛ)
      linarith
    -- Otherwise find last exit time t₁* ∈ [t₀, t₂) where γ(t₁*) = γ_star
    set S : Set ℝ := {t ∈ Set.Icc t₀ t₂ | lorentzGamma P (p t) ≤ γ_star}
    have hS_ne : S.Nonempty := ⟨t₀, ⟨le_rfl, ht₂.1⟩, le_max_left _ _⟩
    have hS_bdd : BddAbove S := ⟨t₂, fun t ht => ht.1.2⟩
    set t₁s := sSup S
    have hS_closed : IsClosed S := by
      have hsub : Set.Icc t₀ t₂ ⊆ Set.Icc t₀ t₁ := Set.Icc_subset_Icc_right ht₂.2
      exact (hγ_cont.mono hsub).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
    have ht₁s_mem : t₁s ∈ S := hS_closed.csSup_mem hS_ne hS_bdd
    have ht₁s_lt : t₁s < t₂ := by
      rcases eq_or_lt_of_le ht₁s_mem.1.2 with heq | hlt
      · exfalso; rw [heq] at ht₁s_mem; linarith [ht₁s_mem.2]
      · exact hlt
    have hγ_ge_on_Ioc : ∀ t ∈ Set.Ioc t₁s t₂, γ_star < lorentzGamma P (p t) := by
      intro t ht
      by_contra hle'
      push Not at hle'
      have htS : t ∈ S := ⟨⟨le_trans ht₁s_mem.1.1 ht.1.le, ht.2⟩, hle'⟩
      linarith [le_csSup hS_bdd htS, ht.1]
    have hγ_t₁s_eq : lorentzGamma P (p t₁s) = γ_star := by
      refine le_antisymm ht₁s_mem.2 ?_
      have hsub : Set.Icc t₁s t₂ ⊆ Set.Icc t₀ t₁ := Set.Icc_subset_Icc ht₁s_mem.1.1 ht₂.2
      have hc : ContinuousWithinAt (fun t => lorentzGamma P (p t)) (Set.Ioc t₁s t₂) t₁s :=
        ((hγ_cont.mono hsub) t₁s ⟨le_rfl, ht₁s_lt.le⟩).mono Set.Ioc_subset_Icc_self
      have hnh : (𝓝[Set.Ioc t₁s t₂] t₁s).NeBot := by
        rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ioc ht₁s_lt.ne]
        exact ⟨le_rfl, ht₁s_lt.le⟩
      exact ge_of_tendsto hc.tendsto
        (eventually_nhdsWithin_of_forall fun t ht => (hγ_ge_on_Ioc t ht).le)
    have hγ_ge_star : ∀ t ∈ Set.Icc t₁s t₂, γ_star ≤ lorentzGamma P (p t) := by
      intro t ht
      rcases eq_or_lt_of_le ht.1 with rfl | hlt
      · exact hγ_t₁s_eq.ge
      · exact (hγ_ge_on_Ioc t ⟨hlt, ht.2⟩).le
    have hsub_full : Set.Icc t₁s t₂ ⊆ Set.Icc t₀ t₁ := Set.Icc_subset_Icc ht₁s_mem.1.1 ht₂.2
    have hβ_pos : ∀ t ∈ Set.Icc t₁s t₂, 0 < betaMag P (p t) := fun t ht =>
      (betaMag_pos_iff P (p t)).mpr (lt_of_lt_of_le hγstar_gt1 (hγ_ge_star t ht))
    -- Set up p'(t) and apply arclength_reparam_ball_curv_shifted
    let p' : ℝ → Vec3 := fun t =>
      P.q • (E (x t) t + cross3 (vVec P (p t)) (B (x t) t)) -
        (P_rad P (E (x t) t) (B (x t) t) (p t) / P.c ^ 2) • vVec P (p t)
    have hv_cont : ContinuousOn (fun t => vVec P (p t)) (Set.Icc t₁s t₂) := by
      have hcoeff : ContinuousOn (fun t => (1 : ℝ) / (lorentzGamma P (p t) * P.m)) (Set.Icc t₁s t₂) :=
        continuousOn_const.div ((hγ_cont.mono hsub_full).mul continuousOn_const) fun t _ =>
          mul_ne_zero (lorentzGamma_pos P (p t)).ne' P.hm.ne'
      exact hcoeff.smul (hp_cont.mono hsub_full)
    have hβ_cont : ContinuousOn (fun t => betaVec P (p t)) (Set.Icc t₁s t₂) :=
      hv_cont.const_smul (1 / P.c)
    have hE_cont : ContinuousOn (fun t => E (x t) t) (Set.Icc t₁s t₂) :=
      hsol.hE_cont.mono hsub_full
    have hB_cont : ContinuousOn (fun t => B (x t) t) (Set.Icc t₁s t₂) :=
      hsol.hB_cont.mono hsub_full
    have hcross_cont : ∀ {f g : ℝ → Vec3}, ContinuousOn f (Set.Icc t₁s t₂) →
        ContinuousOn g (Set.Icc t₁s t₂) → ContinuousOn (fun t => cross3 (f t) (g t)) (Set.Icc t₁s t₂) := by
      intro f g hf hg
      have hfi : ∀ i : Fin 3, ContinuousOn (fun t => f t i) (Set.Icc t₁s t₂) := fun i =>
        (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i).comp_continuousOn hf
      have hgi : ∀ i : Fin 3, ContinuousOn (fun t => g t i) (Set.Icc t₁s t₂) := fun i =>
        (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i).comp_continuousOn hg
      refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp_continuousOn ?_
      rw [continuousOn_pi]
      intro i
      fin_cases i
      · exact ((hfi 1).mul (hgi 2)).sub ((hfi 2).mul (hgi 1))
      · exact ((hfi 2).mul (hgi 0)).sub ((hfi 0).mul (hgi 2))
      · exact ((hfi 0).mul (hgi 1)).sub ((hfi 1).mul (hgi 0))
    have hPrad_cont : ContinuousOn (fun t => P_rad P (E (x t) t) (B (x t) t) (p t)) (Set.Icc t₁s t₂) := by
      have hFL : ContinuousOn (fun t => lorentzField P (E (x t) t) (B (x t) t) (p t)) (Set.Icc t₁s t₂) :=
        hE_cont.add (hcross_cont hβ_cont (hB_cont.const_smul P.c))
      have hw : ContinuousOn (fun t => wEffSq P (E (x t) t) (B (x t) t) (p t)) (Set.Icc t₁s t₂) :=
        ((continuous_norm.comp_continuousOn hFL).pow 2).sub ((hE_cont.inner hβ_cont).pow 2)
      exact (continuousOn_const.mul ((hγ_cont.mono hsub_full).pow 2)).mul hw
    have hp'_cont : ContinuousOn p' (Set.Icc t₁s t₂) :=
      ((hE_cont.add (hcross_cont hv_cont hB_cont)).const_smul P.q).sub
        ((hPrad_cont.div continuousOn_const (fun _ _ => pow_ne_zero 2 P.hc.ne')).smul hv_cont)
    obtain ⟨hL_pos, hcurv_bound⟩ := arclength_reparam_ball_curv_shifted P hR ht₁s_lt
      (fun t ht => hball t (hsub_full ht))
      (fun t ht => (hsol.hx_deriv t (hsub_full ht)).mono hsub_full)
      (fun t ht => (hsol.hp_deriv t (hsub_full ht)).mono hsub_full)
      hp'_cont hβ_pos
    set L := ∫ t in t₁s..t₂, ‖vVec P (p t)‖
    let u : ℝ → Vec3 := fun t => ‖p t‖⁻¹ • p t
    let u' : ℝ → Vec3 := fun t => ‖p t‖⁻¹ • (p' t - (inner ℝ (p' t) (u t)) • u t)
    let κ : ℝ → ℝ := fun t => ‖u' t‖ / ‖vVec P (p t)‖
    have hmax_κ : ∀ t, max (κ t) 0 = κ t := fun t =>
      max_eq_left (div_nonneg (norm_nonneg _) (norm_nonneg _))
    have hcurv0 : (max (L - 2 * R) 0) ^ 2 / (L * R ^ 2) ≤
        ∫ t in t₁s..t₂, (κ t) ^ 2 * ‖vVec P (p t)‖ := by
      have h0 := hcurv_bound 0 le_rfl (by norm_num)
      change (max ((1 - 0 * R) * L - 2 * R) 0) ^ 2 / (L * R ^ 2) ≤
          ∫ t in t₁s..t₂, (max (κ t - 0) 0) ^ 2 * ‖vVec P (p t)‖ at h0
      simp only [zero_mul, sub_zero, one_mul, hmax_κ] at h0
      exact h0
    -- Pointwise energy inequality on [t₁s, t₂]
    set calE : ℝ := |P.q| * E₀ / (P.m * P.c ^ 2)
    have hcalE_pos : 0 < calE := by
      have hq := P.q_abs_pos; have hm := P.hm; have hc := P.hc; positivity
    let γdot : ℝ → ℝ := fun t =>
      (P.q / (P.m * P.c)) * inner ℝ (E (x t) t) (betaVec P (p t)) -
        (betaMag P (p t)) ^ 2 * P_rad P (E (x t) t) (B (x t) t) (p t) / (P.m * P.c ^ 2)
    have hγdot_le : ∀ t ∈ Set.Icc t₁s t₂,
        γdot t ≤ calE * ‖vVec P (p t)‖ - Λ * calE * R ^ 2 * ((κ t) ^ 2 * ‖vVec P (p t)‖) := by
      intro t ht
      have hβt := hβ_pos t ht
      have hpt_nz : p t ≠ 0 := (p_ne_zero_iff P (p t)).mpr hβt
      have hdrive : (P.q / (P.m * P.c)) * inner ℝ (E (x t) t) (betaVec P (p t)) ≤
          calE * ‖vVec P (p t)‖ := by
        have hcs : |inner ℝ (E (x t) t) (betaVec P (p t))| ≤ E₀ * betaMag P (p t) :=
          (abs_real_inner_le_norm _ _).trans
            (mul_le_mul_of_nonneg_right (hE t (hsub_full ht)) (norm_nonneg _))
        have h1 : (P.q / (P.m * P.c)) * inner ℝ (E (x t) t) (betaVec P (p t)) ≤
            |(P.q / (P.m * P.c)) * inner ℝ (E (x t) t) (betaVec P (p t))| := le_abs_self _
        rw [abs_mul, abs_div, abs_of_pos (mul_pos P.hm P.hc)] at h1
        have h2 : |P.q| / (P.m * P.c) * |inner ℝ (E (x t) t) (betaVec P (p t))| ≤
            |P.q| / (P.m * P.c) * (E₀ * betaMag P (p t)) := by
          have hm := P.hm; have hc := P.hc
          exact mul_le_mul_of_nonneg_left hcs (by positivity)
        have h3 : |P.q| / (P.m * P.c) * (E₀ * betaMag P (p t)) = calE * ‖vVec P (p t)‖ := by
          rw [norm_vVec_eq]; dsimp only [calE]; field_simp [P.hm.ne', P.hc.ne']
        linarith
      -- Lower bound on radiation loss via curvature
      let bhat := (betaMag P (p t))⁻¹ • betaVec P (p t)
      let w_perp := E (x t) t - (inner ℝ (E (x t) t) bhat) • bhat +
        cross3 (betaVec P (p t)) (P.c • B (x t) t)
      have hκ_eq : κ t = |P.q| * ‖w_perp‖ /
          (lorentzGamma P (p t) * P.m * P.c ^ 2 * (betaMag P (p t)) ^ 2) := by
        have hu_eq : u t = bhat := unit_p_eq_unit_beta P (p t) hpt_nz
        have h := curvature_eq_wPerp_collinear_drag P (E (x t) t) (B (x t) t) (p t)
          (P_rad P (E (x t) t) (B (x t) t) (p t) / P.c ^ 2) hβt
        dsimp only [κ, u', p']
        rw [hu_eq]
        exact h
      have hw_sq_ge : ‖w_perp‖ ^ 2 ≤ wEffSq P (E (x t) t) (B (x t) t) (p t) :=
        wEffSq_ge_wPerp_sq P (E (x t) t) (B (x t) t) (p t) hβt
      have hloss_ge : (2 / 3 : ℝ) * P.r_q * PhiHat (lorentzGamma P (p t)) *
          ((κ t) ^ 2 * ‖vVec P (p t)‖) ≤
          (betaMag P (p t)) ^ 2 * P_rad P (E (x t) t) (B (x t) t) (p t) / (P.m * P.c ^ 2) := by
        have halg : (2 / 3 : ℝ) * P.r_q * PhiHat (lorentzGamma P (p t)) *
            ((κ t) ^ 2 * ‖vVec P (p t)‖) =
            (betaMag P (p t)) ^ 2 *
              (P.τ₀ * (P.q ^ 2 / P.m) * (lorentzGamma P (p t)) ^ 2 * ‖w_perp‖ ^ 2) /
              (P.m * P.c ^ 2) := by
          rw [PhiHat_eq_gamma_pow_four_mul_beta_pow_five, hκ_eq, norm_vVec_eq,
              P.τ₀_eq_two_thirds_r_q_div_c]
          have hγne : lorentzGamma P (p t) ≠ 0 := (lorentzGamma_pos P (p t)).ne'
          have hm := P.hm.ne'; have hc := P.hc.ne'; have hq := P.hq; have hβne := hβt.ne'
          have hqsq : |P.q| ^ 2 = P.q ^ 2 := sq_abs P.q
          field_simp [hγne, hm, hc, hq, hβne]
          rw [hqsq]; ring
        rw [halg]
        unfold P_rad
        have hfac : 0 ≤ (betaMag P (p t)) ^ 2 *
            (P.τ₀ * (P.q ^ 2 / P.m) * (lorentzGamma P (p t)) ^ 2) / (P.m * P.c ^ 2) := by
          have hτ := P.τ₀_pos; have hm := P.hm; have hc := P.hc; positivity
        have hmul := mul_le_mul_of_nonneg_left hw_sq_ge hfac
        have hl : (betaMag P (p t)) ^ 2 * (P.τ₀ * (P.q ^ 2 / P.m) * (lorentzGamma P (p t)) ^ 2) /
            (P.m * P.c ^ 2) * ‖w_perp‖ ^ 2 =
            (betaMag P (p t)) ^ 2 *
              (P.τ₀ * (P.q ^ 2 / P.m) * (lorentzGamma P (p t)) ^ 2 * ‖w_perp‖ ^ 2) /
              (P.m * P.c ^ 2) := by ring
        have hr : (betaMag P (p t)) ^ 2 * (P.τ₀ * (P.q ^ 2 / P.m) * (lorentzGamma P (p t)) ^ 2) /
            (P.m * P.c ^ 2) * wEffSq P (E (x t) t) (B (x t) t) (p t) =
            (betaMag P (p t)) ^ 2 *
              (P.τ₀ * (P.q ^ 2 / P.m) * (lorentzGamma P (p t)) ^ 2 *
                wEffSq P (E (x t) t) (B (x t) t) (p t)) /
              (P.m * P.c ^ 2) := by ring
        linarith
      have hPhi_ge : Λ * G ^ 4 ≤ PhiHat (lorentzGamma P (p t)) := by
        have h1 : invOnIci PhiHat (Λ * G ^ 4) ≤ lorentzGamma P (p t) :=
          le_trans (le_max_right _ _) (hγ_ge_star t ht)
        rw [← hinv_spec.1]
        exact hmono.monotoneOn hinv_spec.2 (one_le_lorentzGamma P (p t)) h1
      have hG4 : G ^ 4 = 3 * calE * R ^ 2 / (2 * P.r_q) := P.γ_curv_pow_four_eq_calE hE0.le hR.le
      have hcoeff_ge : Λ * calE * R ^ 2 ≤ (2 / 3 : ℝ) * P.r_q * PhiHat (lorentzGamma P (p t)) := by
        have hrq := P.r_q_pos
        have h1 := mul_le_mul_of_nonneg_left hPhi_ge (show 0 ≤ (2 / 3 : ℝ) * P.r_q by positivity)
        have h2 : (2 / 3 : ℝ) * P.r_q * (Λ * G ^ 4) = Λ * calE * R ^ 2 := by
          rw [hG4]; field_simp [hrq.ne']
        linarith
      have hloss2 : Λ * calE * R ^ 2 * ((κ t) ^ 2 * ‖vVec P (p t)‖) ≤
          (2 / 3 : ℝ) * P.r_q * PhiHat (lorentzGamma P (p t)) * ((κ t) ^ 2 * ‖vVec P (p t)‖) :=
        mul_le_mul_of_nonneg_right hcoeff_ge (mul_nonneg (sq_nonneg _) (norm_nonneg _))
      dsimp only [γdot]
      linarith
    -- Integrate via FTC
    have hγdot_cont : ContinuousOn γdot (Set.Icc t₁s t₂) :=
      (continuousOn_const.mul (hE_cont.inner hβ_cont)).sub
        ((((continuous_norm.comp_continuousOn hβ_cont).pow 2).mul hPrad_cont).div
          continuousOn_const (fun _ _ => mul_ne_zero P.hm.ne' (pow_ne_zero 2 P.hc.ne')))
    have hftc : (∫ t in t₁s..t₂, γdot t) = lorentzGamma P (p t₂) - lorentzGamma P (p t₁s) :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht₁s_lt.le
        (hγ_cont.mono hsub_full)
        (fun t ht => (model1_gamma_deriv P hsol (hsub_full (Set.Ioo_subset_Icc_self ht))).hasDerivAt
          (Icc_mem_nhds (lt_of_le_of_lt ht₁s_mem.1.1 ht.1) (lt_of_lt_of_le ht.2 ht₂.2)))
        (hγdot_cont.intervalIntegrable_of_Icc ht₁s_lt.le)
    have hspd_cont : ContinuousOn (fun t => ‖vVec P (p t)‖) (Set.Icc t₁s t₂) :=
      continuous_norm.comp_continuousOn hv_cont
    have hκ_cont : ContinuousOn κ (Set.Icc t₁s t₂) := by
      have hp_nz : ∀ t ∈ Set.Icc t₁s t₂, p t ≠ 0 := fun t ht => (p_ne_zero_iff P (p t)).mpr (hβ_pos t ht)
      have hu_cont : ContinuousOn u (Set.Icc t₁s t₂) :=
        ((continuous_norm.comp_continuousOn (hp_cont.mono hsub_full)).inv₀ fun t ht =>
          norm_ne_zero_iff.mpr (hp_nz t ht)).smul (hp_cont.mono hsub_full)
      have hsc : ContinuousOn (fun t => inner ℝ (p' t) (u t)) (Set.Icc t₁s t₂) :=
        hp'_cont.inner hu_cont
      have hu'_cont : ContinuousOn u' (Set.Icc t₁s t₂) :=
        ((continuous_norm.comp_continuousOn (hp_cont.mono hsub_full)).inv₀ fun t ht =>
          norm_ne_zero_iff.mpr (hp_nz t ht)).smul
          (hp'_cont.sub (hsc.smul hu_cont))
      exact (continuous_norm.comp_continuousOn hu'_cont).div hspd_cont fun t ht => by
        rw [norm_vVec_eq]; exact (mul_pos P.hc (hβ_pos t ht)).ne'
    have hspd_int : IntervalIntegrable (fun t => ‖vVec P (p t)‖) MeasureTheory.volume t₁s t₂ :=
      hspd_cont.intervalIntegrable_of_Icc ht₁s_lt.le
    have hκ2v_int : IntervalIntegrable (fun t => (κ t) ^ 2 * ‖vVec P (p t)‖) MeasureTheory.volume t₁s t₂ :=
      ((hκ_cont.pow 2).mul hspd_cont).intervalIntegrable_of_Icc ht₁s_lt.le
    have hint_le : lorentzGamma P (p t₂) - γ_star ≤
        calE * L - Λ * calE * R ^ 2 * (∫ t in t₁s..t₂, (κ t) ^ 2 * ‖vVec P (p t)‖) := by
      have hm := intervalIntegral.integral_mono_on ht₁s_lt.le
        (hγdot_cont.intervalIntegrable_of_Icc ht₁s_lt.le)
        ((hspd_int.const_mul calE).sub (hκ2v_int.const_mul (Λ * calE * R ^ 2)))
        hγdot_le
      rw [hftc, hγ_t₁s_eq, intervalIntegral.integral_sub (hspd_int.const_mul calE)
            (hκ2v_int.const_mul (Λ * calE * R ^ 2)),
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hm
      exact hm
    have hcurv_mul : Λ * calE * (max (L - 2 * R) 0) ^ 2 / L ≤
        Λ * calE * R ^ 2 * (∫ t in t₁s..t₂, (κ t) ^ 2 * ‖vVec P (p t)‖) := by
      have h1 := mul_le_mul_of_nonneg_left hcurv0 (show 0 ≤ Λ * calE * R ^ 2 by positivity)
      have h2 : Λ * calE * R ^ 2 * ((max (L - 2 * R) 0) ^ 2 / (L * R ^ 2)) =
          Λ * calE * (max (L - 2 * R) 0) ^ 2 / L := by
        field_simp [hR.ne', hL_pos.ne']
      linarith
    have hopt := hillas_length_opt hΛ hR hL_pos.le
    have hopt_mul : calE * (L - Λ * (max (L - 2 * R) 0) ^ 2 / L) ≤ D * hillasFactor Λ := by
      have h1 := mul_le_mul_of_nonneg_left hopt hcalE_pos.le
      have h2 : calE * (2 * R * hillasFactor Λ) = D * hillasFactor Λ := by
        dsimp only [calE, D]; unfold Delta_lin; ring
      linarith
    have hdiff_eq : calE * L - Λ * calE * (max (L - 2 * R) 0) ^ 2 / L =
        calE * (L - Λ * (max (L - 2 * R) 0) ^ 2 / L) := by ring
    linarith

/-! ### Smooth $C^\infty$ Cutoff / Step Function via `expNegInvGlue` -/

private noncomputable def smoothStep (t : ℝ) : ℝ :=
  expNegInvGlue (1 - t) / (expNegInvGlue t + expNegInvGlue (1 - t))

private lemma smoothStep_den_pos (t : ℝ) :
    0 < expNegInvGlue t + expNegInvGlue (1 - t) := by
  rcases le_or_gt t 0 with hle | hgt
  · have h1 : 0 < 1 - t := by linarith
    linarith [expNegInvGlue.nonneg t, expNegInvGlue.pos_of_pos h1]
  · linarith [expNegInvGlue.pos_of_pos hgt, expNegInvGlue.nonneg (1 - t)]

private lemma smoothStep_contDiff : ContDiff ℝ ∞ smoothStep := by
  unfold smoothStep
  have h1 : ContDiff ℝ ∞ (fun t : ℝ => expNegInvGlue (1 - t)) :=
    expNegInvGlue.contDiff.comp (contDiff_const.sub contDiff_id)
  have h2 : ContDiff ℝ ∞ (fun t : ℝ => expNegInvGlue t + expNegInvGlue (1 - t)) :=
    expNegInvGlue.contDiff.add h1
  exact h1.div h2 fun t => (smoothStep_den_pos t).ne'

private lemma smoothStep_mem_Icc (t : ℝ) : 0 ≤ smoothStep t ∧ smoothStep t ≤ 1 := by
  unfold smoothStep
  have hd := smoothStep_den_pos t
  have ha := expNegInvGlue.nonneg t
  have hb := expNegInvGlue.nonneg (1 - t)
  exact ⟨div_nonneg hb hd.le, (div_le_one hd).mpr (by linarith)⟩

private lemma smoothStep_eq_one_of_nonpos {t : ℝ} (ht : t ≤ 0) : smoothStep t = 1 := by
  unfold smoothStep
  rw [expNegInvGlue.zero_of_nonpos ht, zero_add]
  exact div_self (expNegInvGlue.pos_of_pos (by linarith)).ne'

private lemma smoothStep_eq_zero_of_one_le {t : ℝ} (ht : 1 ≤ t) : smoothStep t = 0 := by
  unfold smoothStep
  rw [expNegInvGlue.zero_of_nonpos (by linarith), zero_div]

/-! ### Helper for Part (3) & Part (5): Global `C^∞` Inverse of a Strictly Increasing Diffeomorphism -/

private lemma exists_smooth_global_inv {T : ℝ → ℝ} {T' : ℝ → ℝ} {c_lo : ℝ}
    (hc : 0 < c_lo)
    (hT_cinf : ContDiff ℝ ∞ T)
    (hT_deriv : ∀ s, HasDerivAt T (T' s) s)
    (hT'_cont : Continuous T')
    (hT'_ge : ∀ s, c_lo ≤ T' s)
    (hT0 : T 0 = 0) :
    ∃ s : ℝ → ℝ,
      ContDiff ℝ ∞ s ∧
      s 0 = 0 ∧
      (∀ t, T (s t) = t) ∧
      (∀ x, s (T x) = x) ∧
      (∀ t, HasDerivAt s (T' (s t))⁻¹ t) := by
  have hT_mono : StrictMono T :=
    strictMono_of_deriv_pos fun x => by rw [(hT_deriv x).deriv]; linarith [hT'_ge x]
  have hT_cont : Continuous T := hT_cinf.continuous
  have hT_top : Tendsto T atTop atTop := by
    have hge : ∀ x : ℝ, 0 ≤ x → c_lo * x ≤ T x := by
      intro x hx
      have hftc : (∫ w in (0 : ℝ)..x, T' w) = T x - T 0 :=
        intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx hT_cont.continuousOn
          (fun w _ => hT_deriv w) (hT'_cont.intervalIntegrable 0 x)
      have hle : (∫ _ in (0 : ℝ)..x, c_lo) ≤ ∫ w in (0 : ℝ)..x, T' w :=
        intervalIntegral.integral_mono_on hx intervalIntegrable_const
          (hT'_cont.intervalIntegrable 0 x) (fun w _ => hT'_ge w)
      rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, hftc, hT0, sub_zero] at hle
      linarith
    refine tendsto_atTop_mono' atTop (by filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx; exact hge x hx) ?_
    exact tendsto_id.const_mul_atTop hc
  have hT_bot : Tendsto T atBot atBot := by
    have hle : ∀ x : ℝ, x ≤ 0 → T x ≤ c_lo * x := by
      intro x hx
      have hftc : (∫ w in x..(0 : ℝ), T' w) = T 0 - T x :=
        intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx hT_cont.continuousOn
          (fun w _ => hT_deriv w) (hT'_cont.intervalIntegrable x 0)
      have hm : (∫ _ in x..(0 : ℝ), c_lo) ≤ ∫ w in x..(0 : ℝ), T' w :=
        intervalIntegral.integral_mono_on hx intervalIntegrable_const
          (hT'_cont.intervalIntegrable x 0) (fun w _ => hT'_ge w)
      rw [intervalIntegral.integral_const, zero_sub, smul_eq_mul, hftc, hT0, zero_sub] at hm
      linarith
    refine tendsto_atBot_mono' atBot (by filter_upwards [eventually_le_atBot (0 : ℝ)] with x hx; exact hle x hx) ?_
    exact tendsto_id.const_mul_atBot hc
  have hT_surj : Function.Surjective T := by
    intro y
    have hmem : y ∈ Set.range T := by
      have h1 : ∀ᶠ x in atTop, y ≤ T x := hT_top.eventually (eventually_ge_atTop y)
      have h2 : ∀ᶠ x in atBot, T x ≤ y := hT_bot.eventually (eventually_le_atBot y)
      obtain ⟨b, hb⟩ := h1.exists
      obtain ⟨a, ha⟩ := h2.exists
      have hab : a ≤ b := by
        by_contra hlt; push Not at hlt; linarith [hT_mono hlt]
      have hmem_Icc : y ∈ Set.Icc (T a) (T b) := ⟨ha, hb⟩
      have hsub := intermediate_value_Icc hab hT_cont.continuousOn hmem_Icc
      exact Set.mem_range.mpr ⟨hsub.choose, hsub.choose_spec.2⟩
    exact hmem
  let e : ℝ ≃ ℝ := Equiv.ofBijective T ⟨hT_mono.injective, hT_surj⟩
  let s : ℝ → ℝ := e.symm
  have hs_right : ∀ t, T (s t) = t := fun t => e.apply_symm_apply t
  have hs_left : ∀ x, s (T x) = x := fun x => e.symm_apply_apply x
  have hs0 : s 0 = 0 := by
    calc s 0 = s (T 0) := by rw [hT0]
      _ = 0 := hs_left 0
  have hs_cinf : ContDiff ℝ ∞ s := by
    rw [contDiff_iff_contDiffAt]
    intro t
    set x := s t
    have hT'_pos : 0 < T' x := lt_of_lt_of_le hc (hT'_ge x)
    let f' : ℝ ≃L[ℝ] ℝ := ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 (T' x) hT'_pos.ne')
    have hf' : HasFDerivAt T (f' : ℝ →L[ℝ] ℝ) x := by
      refine (hT_deriv x).hasFDerivAt.congr_fderiv ?_
      ext; simp [f', ContinuousLinearEquiv.unitsEquivAut, ContinuousLinearMap.toSpanSingleton_apply]
    have hTc : ContDiffAt ℝ ∞ T x := hT_cinf.contDiffAt
    have hloc := hTc.to_localInverse hf' (by simp)
    have hstrict := hTc.hasStrictFDerivAt hf' (by simp)
    have hagree : s =ᶠ[𝓝 t] (hTc.localInverse hf' (by simp)) := by
      have hrev := hstrict.eventually_right_inverse
      rw [hs_right t] at hrev
      filter_upwards [hrev] with z hz
      have hz' : T (hTc.localInverse hf' (by simp) z) = z := hz
      have h1 := hs_left (hTc.localInverse hf' (by simp) z)
      rw [hz'] at h1
      exact h1
    rw [hs_right t] at hloc
    exact hloc.congr_of_eventuallyEq hagree
  have hs_deriv : ∀ t, HasDerivAt s (T' (s t))⁻¹ t := by
    intro t
    have hT'_pos : 0 < T' (s t) := lt_of_lt_of_le hc (hT'_ge (s t))
    have hcomp : HasDerivAt (T ∘ s) (T' (s t) * deriv s t) t :=
      (hT_deriv (s t)).comp t (hs_cinf.differentiable (by simp) t).hasDerivAt
    have hid : T ∘ s = id := funext hs_right
    rw [hid] at hcomp
    have h1 := hcomp.unique (hasDerivAt_id t)
    have hds : deriv s t = (T' (s t))⁻¹ := by
      have : T' (s t) * deriv s t = 1 := h1
      field_simp [hT'_pos.ne']
      linarith
    rw [← hds]
    exact (hs_cinf.differentiable (by simp) t).hasDerivAt
  exact ⟨s, hs_cinf, hs0, hs_right, hs_left, hs_deriv⟩

/-! ### Part 6 Helper: Exact Minimax Global Tightness `< 1.668` -/

private lemma hillasU_eq_u_inf (η : ℝ) :
    hillasU η = sInf ((fun u : ℝ => (1 - u ^ 2) ^ (-(1 : ℝ) / 4) + η * (2 / (1 + u))) '' Set.Ioo 0 1) := by
  unfold hillasU
  congr 1
  ext y
  constructor
  · rintro ⟨Λ, hΛ, rfl⟩
    rw [Set.mem_Ioi] at hΛ
    have hΛ0 : 0 < Λ := by linarith
    set u := Real.sqrt (1 - Λ⁻¹)
    have h1m : 0 < 1 - Λ⁻¹ := by
      rw [sub_pos]; exact inv_lt_one_of_one_lt₀ hΛ
    have hu_pos : 0 < u := Real.sqrt_pos.mpr h1m
    have hu_lt1 : u < 1 := by
      rw [Real.sqrt_lt' (by norm_num)]
      linarith [inv_pos.mpr hΛ0]
    refine ⟨u, ⟨hu_pos, hu_lt1⟩, ?_⟩
    dsimp only
    have hu_sq : 1 - u ^ 2 = Λ⁻¹ := by
      dsimp only [u]; rw [Real.sq_sqrt h1m.le]; ring
    rw [hu_sq, hillasFactor_eq_two_div hΛ]
    congr 1
    rw [show (-(1 : ℝ) / 4) = -((1 : ℝ) / 4) by ring, Real.inv_rpow hΛ0.le, Real.rpow_neg hΛ0.le, inv_inv]
  · rintro ⟨u, ⟨hu0, hu1⟩, rfl⟩
    have h1u : 0 < 1 - u ^ 2 := by nlinarith
    set Λ := (1 - u ^ 2)⁻¹
    have hΛ : 1 < Λ := by
      rw [one_lt_inv₀ h1u]; nlinarith
    refine ⟨Λ, hΛ, ?_⟩
    dsimp only
    have hΛ0 : 0 < Λ := by linarith
    have hsqrt : Real.sqrt (1 - Λ⁻¹) = u := by
      dsimp only [Λ]; rw [inv_inv, show 1 - (1 - u ^ 2) = u ^ 2 by ring, Real.sqrt_sq hu0.le]
    rw [hillasFactor_eq_two_div hΛ, hsqrt]
    congr 1
    dsimp only [Λ]
    rw [show (-(1 : ℝ) / 4) = -((1 : ℝ) / 4) by ring, Real.inv_rpow h1u.le, Real.rpow_neg h1u.le]

private lemma minimaxH_two_thirds_lt : minimaxH (2 / 3) < 1.668 := by
  unfold minimaxH
  rw [Real.sqrt_lt' (by norm_num)]
  have h1 : (1 - ((2 : ℝ) / 3) ^ 2) ^ (-(1 : ℝ) / 2) = 3 / Real.sqrt 5 := by
    have hval : (1 - ((2 : ℝ) / 3) ^ 2 : ℝ) = 5 / 9 := by norm_num
    rw [hval, show (-(1 : ℝ) / 2) = -((1 : ℝ) / 2) by ring,
        Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 5 / 9), ← Real.sqrt_eq_rpow,
        Real.sqrt_div (by norm_num), show Real.sqrt 9 = 3 by norm_num, inv_div]
  rw [h1]
  have hden : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
  have hstep : 3 / Real.sqrt 5 < 1.668 ^ 2 - 4 / (1 + (2 : ℝ) / 3) ^ 2 := by
    rw [div_lt_iff₀ hden]
    have hsq : (3 : ℝ) ^ 2 < ((1.668 ^ 2 - 4 / (1 + (2 : ℝ) / 3) ^ 2) * Real.sqrt 5) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num)]
      norm_num
    exact lt_of_pow_lt_pow_left₀ 2 (by positivity) hsq
  linarith

/-! ### Proof of `theorem_1a_sharpness_and_tightness_proof` (split into 6 parts) -/

private lemma theorem_1a_sharp_part1 :
    ∀ (P : PhysParams) {E₀ R : ℝ}, 0 < E₀ → 0 < R → eps_E P E₀ < 1 →
      ∃ γ_c : ℝ, 1 < γ_c ∧
        PhiHat γ_c = (1 - eps_E P E₀ * Real.sqrt (1 - γ_c⁻¹ ^ 2)) * (gamma_curv P E₀ R) ^ 4 ∧
        ∃ (E B : Vec3 → ℝ → Vec3) (x p : ℝ → Vec3),
          IsModel1Solution P E B 0 1 x p ∧
          (∀ t ∈ Set.Icc 0 1, ‖x t‖ = R) ∧
          (∀ t ∈ Set.Icc 0 1, ‖E (x t) t‖ = E₀) ∧
          (∀ t ∈ Set.Icc 0 1, lorentzGamma P (p t) = γ_c) := by
    intro P E₀ R hE₀ hR heps
    set G := gamma_curv P E₀ R
    have hG : 0 < G := P.gamma_curv_pos hE₀ hR
    have he_nn : 0 ≤ eps_E P E₀ := P.eps_E_nonneg hE₀.le
    let f : ℝ → ℝ := fun γ => PhiHat γ + eps_E P E₀ * Real.sqrt (1 - γ⁻¹ ^ 2) * G ^ 4
    have hf_cont : ContinuousOn f (Set.Ici 1) := by
      have hPhi_c : ContinuousOn PhiHat (Set.Ici 1) :=
        (theorem_1_phiHat_bijection_proof.2.2.1).continuousOn
      have hsq_c : ContinuousOn (fun γ : ℝ => Real.sqrt (1 - γ⁻¹ ^ 2)) (Set.Ici 1) :=
        Real.continuous_sqrt.comp_continuousOn
          (continuousOn_const.sub ((continuousOn_id.inv₀ fun x hx => by
            simp only [id_eq]; linarith [Set.mem_Ici.mp hx]).pow 2))
      exact hPhi_c.add ((continuousOn_const.mul hsq_c).mul continuousOn_const)
    have hf1 : f 1 = 0 := by simp [f, PhiHat_one]
    have hf_top : Tendsto f atTop atTop := by
      refine tendsto_atTop_mono' atTop
        (by filter_upwards [eventually_ge_atTop (1 : ℝ)] with γ _; dsimp only [f]; linarith [show 0 ≤ eps_E P E₀ * Real.sqrt (1 - γ⁻¹ ^ 2) * G ^ 4 by positivity])
        PhiHat_tendsto_atTop
    obtain ⟨γ_hi, hγ_hi_ge, hγ_hi_val⟩ :=
      ((eventually_ge_atTop (1 : ℝ)).and (hf_top.eventually (eventually_ge_atTop (G ^ 4)))).exists
    have hmem : G ^ 4 ∈ Set.Icc (f 1) (f γ_hi) := ⟨by rw [hf1]; positivity, hγ_hi_val⟩
    obtain ⟨γ_c, ⟨hγc_ge1, _⟩, hγc_eq⟩ :=
      intermediate_value_Icc hγ_hi_ge (hf_cont.mono (Set.Icc_subset_Ici_self)) hmem
    have hγc_gt1 : 1 < γ_c := by
      rcases eq_or_lt_of_le hγc_ge1 with rfl | hgt
      · exfalso; rw [hf1] at hγc_eq; linarith [pow_pos hG 4]
      · exact hgt
    have hPhi_eq : PhiHat γ_c = (1 - eps_E P E₀ * Real.sqrt (1 - γ_c⁻¹ ^ 2)) * G ^ 4 := by
      dsimp only [f] at hγc_eq; linarith
    refine ⟨γ_c, hγc_gt1, hPhi_eq, ?_⟩
    set β_c := Real.sqrt (1 - γ_c⁻¹ ^ 2)
    have h1m_pos : 0 < 1 - γ_c⁻¹ ^ 2 := by
      have h1 : γ_c⁻¹ < 1 := inv_lt_one_of_one_lt₀ hγc_gt1
      nlinarith [inv_pos.mpr (show 0 < γ_c by linarith)]
    have hβc_pos : 0 < β_c := Real.sqrt_pos.mpr h1m_pos
    have hβc_sq : β_c ^ 2 = 1 - γ_c⁻¹ ^ 2 := Real.sq_sqrt h1m_pos.le
    set v_c := P.c * β_c
    have hvc_pos : 0 < v_c := mul_pos P.hc hβc_pos
    set om := v_c / R
    set p_mag := γ_c * P.m * v_c
    have hpmag_pos : 0 < p_mag := by have hm := P.hm; positivity
    let x : ℝ → Vec3 := fun t => WithLp.toLp 2 ![R * Real.cos (om * t), R * Real.sin (om * t), 0]
    let p : ℝ → Vec3 := fun t => WithLp.toLp 2 ![-p_mag * Real.sin (om * t), p_mag * Real.cos (om * t), 0]
    let E : Vec3 → ℝ → Vec3 := fun _ t =>
      WithLp.toLp 2 ![-P.sgn_q * E₀ * Real.sin (om * t), P.sgn_q * E₀ * Real.cos (om * t), 0]
    let Bz : ℝ := -(p_mag * om / (P.q * v_c))
    let B : Vec3 → ℝ → Vec3 := fun _ _ => Bz • eZ
    -- Verify γ(p t) = γ_c, vVec, betaVec, norms, and ODE
    have hnorm_u : ∀ t, ‖uVec P (p t)‖ ^ 2 = γ_c ^ 2 - 1 := by
      intro t
      rw [norm_sq_vec3]
      simp only [uVec, p, PiLp.smul_apply, smul_eq_mul,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      have hsc : Real.sin (om * t) ^ 2 + Real.cos (om * t) ^ 2 = 1 := Real.sin_sq_add_cos_sq _
      have h1 : (1 / (P.m * P.c) * (-p_mag * Real.sin (om * t))) ^ 2 +
          (1 / (P.m * P.c) * (p_mag * Real.cos (om * t))) ^ 2 + (1 / (P.m * P.c) * 0) ^ 2 =
          (p_mag / (P.m * P.c)) ^ 2 * (Real.sin (om * t) ^ 2 + Real.cos (om * t) ^ 2) := by ring
      rw [h1, hsc, mul_one]
      have h2 : p_mag / (P.m * P.c) = γ_c * β_c := by
        dsimp only [p_mag, v_c]; field_simp [P.hm.ne', P.hc.ne']
      rw [h2, mul_pow, hβc_sq]
      field_simp [(show γ_c ≠ 0 by linarith)]
    have hγ_eq : ∀ t, lorentzGamma P (p t) = γ_c := by
      intro t; unfold lorentzGamma; rw [hnorm_u t, add_sub_cancel, Real.sqrt_sq (by linarith)]
    have hv_eq : ∀ t, vVec P (p t) =
        WithLp.toLp 2 ![-v_c * Real.sin (om * t), v_c * Real.cos (om * t), 0] := by
      intro t; ext i; unfold vVec; rw [hγ_eq t]
      fin_cases i <;> simp [p, p_mag] <;> field_simp [(show γ_c ≠ 0 by linarith), P.hm.ne']
    have hβ_eq : ∀ t, betaVec P (p t) =
        WithLp.toLp 2 ![-β_c * Real.sin (om * t), β_c * Real.cos (om * t), 0] := by
      intro t; ext i; unfold betaVec; rw [hv_eq t]
      fin_cases i <;> simp [v_c] <;> field_simp [P.hc.ne']
    have hx_norm : ∀ t, ‖x t‖ = R := by
      intro t
      have hsq : ‖x t‖ ^ 2 = R ^ 2 := by
        rw [norm_sq_vec3]; simp only [x, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val]
        have hsc := Real.cos_sq_add_sin_sq (om * t)
        nlinarith
      exact (sq_eq_sq₀ (norm_nonneg _) hR.le).mp hsq
    have hE_norm : ∀ t, ‖E (x t) t‖ = E₀ := by
      intro t
      have hsq : ‖E (x t) t‖ ^ 2 = E₀ ^ 2 := by
        rw [norm_sq_vec3]; simp only [E, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        have hsc := Real.sin_sq_add_cos_sq (om * t)
        have hsqq := P.sgn_q_sq
        calc (-P.sgn_q * E₀ * Real.sin (om * t)) ^ 2 + (P.sgn_q * E₀ * Real.cos (om * t)) ^ 2 + 0 ^ 2
            = P.sgn_q ^ 2 * E₀ ^ 2 * (Real.sin (om * t) ^ 2 + Real.cos (om * t) ^ 2) := by ring
          _ = E₀ ^ 2 := by rw [hsqq, hsc]; ring
      exact (sq_eq_sq₀ (norm_nonneg _) hE₀.le).mp hsq
    have hvec_cinf : ∀ (f0 f1 f2 : ℝ → ℝ), ContDiff ℝ ∞ f0 → ContDiff ℝ ∞ f1 → ContDiff ℝ ∞ f2 →
        ContDiff ℝ ∞ (fun t => WithLp.toLp 2 ![f0 t, f1 t, f2 t] : ℝ → Vec3) := by
      intro f0 f1 f2 hf0 hf1 hf2
      refine (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).symm.toContinuousLinearEquiv.contDiff.comp ?_
      rw [contDiff_pi]
      intro i; fin_cases i
      · exact hf0
      · exact hf1
      · exact hf2
    have hvec_deriv : ∀ (f0 f1 f2 : ℝ → ℝ) (v0 v1 v2 t : ℝ),
        HasDerivAt f0 v0 t → HasDerivAt f1 v1 t → HasDerivAt f2 v2 t →
        HasDerivAt (fun s => WithLp.toLp 2 ![f0 s, f1 s, f2 s] : ℝ → Vec3)
          (WithLp.toLp 2 ![v0, v1, v2]) t := by
      intro f0 f1 f2 v0 v1 v2 t hf0 hf1 hf2
      have hpi : HasDerivAt (fun s => ![f0 s, f1 s, f2 s]) ![v0, v1, v2] t := by
        rw [hasDerivAt_pi]
        intro i; fin_cases i
        · exact hf0
        · exact hf1
        · exact hf2
      exact (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).symm.toContinuousLinearEquiv.hasFDerivAt.comp_hasDerivAt t hpi
    have hx_cinf : ContDiff ℝ ∞ x :=
      hvec_cinf _ _ _
        (contDiff_const.mul (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)))
        (contDiff_const.mul (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)))
        contDiff_const
    have hp_cinf : ContDiff ℝ ∞ p :=
      hvec_cinf _ _ _
        (contDiff_const.mul (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)))
        (contDiff_const.mul (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)))
        contDiff_const
    have hE_cinf : ContDiff ℝ ∞ (fun t => E (x t) t) :=
      hvec_cinf _ _ _
        (contDiff_const.mul (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)))
        (contDiff_const.mul (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)))
        contDiff_const
    have hx_deriv : ∀ t, HasDerivAt x (vVec P (p t)) t := by
      intro t
      rw [hv_eq t]
      have h0 : HasDerivAt (fun s => R * Real.cos (om * s)) (-v_c * Real.sin (om * t)) t := by
        have h := ((Real.hasDerivAt_cos (om * t)).comp t ((hasDerivAt_id t).const_mul om)).const_mul R
        refine h.congr_deriv ?_; dsimp only [om]; field_simp [hR.ne']
      have h1 : HasDerivAt (fun s => R * Real.sin (om * s)) (v_c * Real.cos (om * t)) t := by
        have h := ((Real.hasDerivAt_sin (om * t)).comp t ((hasDerivAt_id t).const_mul om)).const_mul R
        refine h.congr_deriv ?_; dsimp only [om]; field_simp [hR.ne']
      exact hvec_deriv _ _ _ _ _ _ t h0 h1 (hasDerivAt_const t (0 : ℝ))
    -- Compute P_rad * v_c / c^2 = |q| * E₀
    have hPrad_bal : ∀ t, P_rad P (E (x t) t) (B (x t) t) (p t) / P.c ^ 2 * v_c = |P.q| * E₀ := by
      intro t
      have hEβ : inner ℝ (E (x t) t) (betaVec P (p t)) = P.sgn_q * E₀ * β_c := by
        rw [inner_vec3, hβ_eq t]
        simp only [E, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        have hsc := Real.sin_sq_add_cos_sq (om * t)
        calc -P.sgn_q * E₀ * Real.sin (om * t) * (-β_c * Real.sin (om * t)) +
              P.sgn_q * E₀ * Real.cos (om * t) * (β_c * Real.cos (om * t)) + 0 * 0
            = P.sgn_q * E₀ * β_c * (Real.sin (om * t) ^ 2 + Real.cos (om * t) ^ 2) := by ring
          _ = P.sgn_q * E₀ * β_c := by rw [hsc, mul_one]
      have hcross : cross3 (betaVec P (p t)) (P.c • B (x t) t) =
          WithLp.toLp 2 ![P.c * β_c * Bz * Real.cos (om * t), P.c * β_c * Bz * Real.sin (om * t), 0] := by
        ext i; rw [hβ_eq t]
        fin_cases i <;> simp [cross3, B, eZ] <;> ring
      have hw : wEffSq P (E (x t) t) (B (x t) t) (p t) = E₀ ^ 2 / γ_c ^ 2 + (P.c * β_c * Bz) ^ 2 := by
        unfold wEffSq lorentzField
        rw [hcross, hEβ, norm_sq_vec3]
        simp only [E, PiLp.add_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val]
        have hsc := Real.sin_sq_add_cos_sq (om * t)
        have hsqq := P.sgn_q_sq
        have h1 : (-P.sgn_q * E₀ * Real.sin (om * t) + P.c * β_c * Bz * Real.cos (om * t)) ^ 2 +
            (P.sgn_q * E₀ * Real.cos (om * t) + P.c * β_c * Bz * Real.sin (om * t)) ^ 2 +
            (0 + 0) ^ 2 =
            (P.sgn_q ^ 2 * E₀ ^ 2 + (P.c * β_c * Bz) ^ 2) *
              (Real.sin (om * t) ^ 2 + Real.cos (om * t) ^ 2) := by ring
        rw [h1, hsc, mul_one, hsqq, one_mul]
        have h2 : (P.sgn_q * E₀ * β_c) ^ 2 = E₀ ^ 2 * β_c ^ 2 := by
          rw [mul_pow, mul_pow, hsqq, one_mul]
        rw [h2, hβc_sq]
        field_simp [(show γ_c ≠ 0 by linarith)]
        ring
      have hPhi_alg : PhiHat γ_c = γ_c ^ 4 * β_c ^ 5 := by
        have h := PhiHat_eq_gamma_pow_four_mul_beta_pow_five P (p t)
        rw [hγ_eq t] at h
        have hbm : betaMag P (p t) = β_c := by
          unfold betaMag
          have hsq : ‖betaVec P (p t)‖ ^ 2 = β_c ^ 2 := by
            rw [hβ_eq t, norm_sq_vec3]; simp only [Matrix.cons_val_zero,
              Matrix.cons_val_one, Matrix.cons_val]
            have hsc := Real.sin_sq_add_cos_sq (om * t)
            nlinarith
          exact (sq_eq_sq₀ (norm_nonneg _) hβc_pos.le).mp hsq
        rw [hbm] at h; exact h
      unfold P_rad
      rw [hγ_eq t, hw]
      have hG4 := P.γ_curv_pow_four_eq_calE hE₀.le hR.le
      have hτ := P.τ₀_eq_two_thirds_r_q_div_c
      have hqsq : |P.q| ^ 2 = P.q ^ 2 := sq_abs P.q
      have hstep : P.τ₀ * (P.q ^ 2 / P.m) * γ_c ^ 2 * (E₀ ^ 2 / γ_c ^ 2 + (P.c * β_c * Bz) ^ 2) /
          P.c ^ 2 * v_c =
          |P.q| * E₀ * (eps_E P E₀ * β_c + PhiHat γ_c / G ^ 4) := by
        rw [hPhi_alg, hG4]
        unfold eps_E
        dsimp only [Bz, p_mag, om, v_c]
        have hm := P.hm.ne'; have hc := P.hc.ne'; have hq := P.hq; have hqa := P.q_abs_pos.ne'
        have hrq := P.r_q_pos.ne'; have hγne : γ_c ≠ 0 := by linarith
        rw [hτ]
        field_simp [hm, hc, hq, hqa, hrq, hγne, hR.ne', hE₀.ne', hβc_pos.ne']
        rw [hqsq]; ring
      rw [hstep, hPhi_eq]
      have hG4ne : G ^ 4 ≠ 0 := pow_ne_zero 4 hG.ne'
      field_simp [hG4ne]
      ring
    have hp_deriv : ∀ t, HasDerivAt p
        (P.q • (E (x t) t + cross3 (vVec P (p t)) (B (x t) t)) -
          (P_rad P (E (x t) t) (B (x t) t) (p t) / P.c ^ 2) • vVec P (p t)) t := by
      intro t
      have h0 : HasDerivAt (fun s => -p_mag * Real.sin (om * s)) (-p_mag * om * Real.cos (om * t)) t := by
        have h := ((Real.hasDerivAt_sin (om * t)).comp t ((hasDerivAt_id t).const_mul om)).const_mul (-p_mag)
        refine h.congr_deriv ?_; ring
      have h1 : HasDerivAt (fun s => p_mag * Real.cos (om * s)) (-p_mag * om * Real.sin (om * t)) t := by
        have h := ((Real.hasDerivAt_cos (om * t)).comp t ((hasDerivAt_id t).const_mul om)).const_mul p_mag
        refine h.congr_deriv ?_; ring
      have hd := hvec_deriv _ _ _ _ _ _ t h0 h1 (hasDerivAt_const t (0 : ℝ))
      refine hd.congr_deriv ?_
      have hbal := hPrad_bal t
      set Pr := P_rad P (E (x t) t) (B (x t) t) (p t)
      have hqsgn : P.q * P.sgn_q = |P.q| := by
        unfold PhysParams.sgn_q
        rw [mul_div_assoc', ← sq, ← sq_abs, sq, mul_div_cancel_right₀ _ P.q_abs_pos.ne']
      ext i
      rw [hv_eq t]
      fin_cases i
      · simp [cross3, B, eZ, E]
        have hB : P.q * (v_c * Bz) = -p_mag * om := by
          dsimp only [Bz]; field_simp [P.hq, hvc_pos.ne']
        linear_combination -Real.cos (om * t) * hB - Real.sin (om * t) * hbal +
          (E₀ * Real.sin (om * t)) * hqsgn
      · simp [cross3, B, eZ, E]
        have hB : P.q * (v_c * Bz) = -p_mag * om := by
          dsimp only [Bz]; field_simp [P.hq, hvc_pos.ne']
        linear_combination -Real.sin (om * t) * hB + Real.cos (om * t) * hbal -
          (E₀ * Real.cos (om * t)) * hqsgn
      · simp [cross3, B, eZ, E]
    exact ⟨E, B, x, p,
      { ht := by norm_num
        hx_c2 := (hx_cinf.of_le (by simp)).contDiffOn
        hp_c1 := (hp_cinf.of_le (by simp)).contDiffOn
        hE_cont := hE_cinf.continuous.continuousOn
        hB_cont := continuousOn_const
        hx_deriv := fun t _ => (hx_deriv t).hasDerivWithinAt
        hp_deriv := fun t _ => (hp_deriv t).hasDerivWithinAt },
      fun t _ => hx_norm t, fun t _ => hE_norm t, fun t _ => hγ_eq t⟩

private lemma theorem_1a_sharp_part2 :
    ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ (P : PhysParams) (E₀ R γ_c : ℝ), 0 < E₀ → 0 < R →
        eps_E P E₀ < δ → Delta_lin P E₀ R / gamma_curv P E₀ R < δ →
        1 < γ_c →
        PhiHat γ_c = (1 - eps_E P E₀ * Real.sqrt (1 - γ_c⁻¹ ^ 2)) * (gamma_curv P E₀ R) ^ 4 →
        hillasCeiling PhiHat γ_c (gamma_curv P E₀ R) (Delta_lin P E₀ R) / γ_c ≤ 1 + ε := by
    intro ε hε
    -- Choose δ small enough that (1 + ε/2)^4 * (1 - δ) > 1 and 2 * δ / (1 - δ)^(1/4) ≤ ε / 2
    set α := min (ε / 2) 1
    have hα : 0 < α := lt_min (half_pos hε) zero_lt_one
    set δ := min (1 / 2) (min (1 - ((1 + α) ^ 4)⁻¹ / 2) (α / 4))
    have h1a : 1 < (1 + α) ^ 4 := one_lt_pow₀ (by linarith) (by norm_num)
    have hδ_pos : 0 < δ := by
      refine lt_min (by norm_num) (lt_min ?_ (by linarith))
      have : ((1 + α) ^ 4)⁻¹ < 1 := inv_lt_one_of_one_lt₀ h1a
      linarith
    have hδ_half : δ ≤ 1 / 2 := min_le_left _ _
    have hδ_α : δ ≤ α / 4 := le_trans (min_le_right _ _) (min_le_right _ _)
    -- Better: choose Λ = (1 + α)^4 * (1 - δ_tight) > 1!
    -- Even simpler: let δ₁ = min (1/2) (min ((1 - (1 + α)⁻⁴) / 2) (α / 4))
    let s := 1 + α
    have hs1 : 1 < s := by linarith
    have hs4 : 1 < s ^ 4 := one_lt_pow₀ hs1 (by norm_num)
    let δ₁ := min (1 / 2) (min ((1 - (s ^ 4)⁻¹) / 2) (α / 4))
    have hδ₁_pos : 0 < δ₁ := by
      refine lt_min (by norm_num) (lt_min ?_ (by linarith))
      have : (s ^ 4)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hs4
      linarith
    refine ⟨δ₁, hδ₁_pos, ?_⟩
    intro P E₀ R γ_c hE₀ hR heps hDG hγc hPhi_eq
    set G := gamma_curv P E₀ R
    set D := Delta_lin P E₀ R
    have hG : 0 < G := P.gamma_curv_pos hE₀ hR
    have hD : 0 < D := P.Delta_lin_pos hE₀ hR
    have hγc0 : 0 < γ_c := by linarith
    have hδ₁_le1 : δ₁ ≤ 1 / 2 := min_le_left _ _
    have hδ₁_le2 : δ₁ ≤ (1 - (s ^ 4)⁻¹) / 2 := le_trans (min_le_right _ _) (min_le_left _ _)
    have hδ₁_le3 : δ₁ ≤ α / 4 := le_trans (min_le_right _ _) (min_le_right _ _)
    have h1mδ : (1 / 2 : ℝ) ≤ 1 - δ₁ := by linarith
    have hβ_le1 : Real.sqrt (1 - γ_c⁻¹ ^ 2) ≤ 1 := by
      rw [Real.sqrt_le_one]; linarith [sq_nonneg (γ_c⁻¹)]
    have he_nn : 0 ≤ eps_E P E₀ := P.eps_E_nonneg hE₀.le
    have hfac_ge : 1 - δ₁ ≤ 1 - eps_E P E₀ * Real.sqrt (1 - γ_c⁻¹ ^ 2) := by
      have : eps_E P E₀ * Real.sqrt (1 - γ_c⁻¹ ^ 2) ≤ eps_E P E₀ :=
        mul_le_of_le_one_right he_nn hβ_le1
      linarith
    -- Pick Λ = s^4 * (1 - δ₁) > 1
    set Λ := s ^ 4 * (1 - δ₁)
    have hΛ_gt1 : 1 < Λ := by
      have h1 : (s ^ 4)⁻¹ < 1 - δ₁ := by
        have : (s ^ 4)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hs4
        linarith
      have h2 := mul_lt_mul_of_pos_left h1 (by positivity : 0 < s ^ 4)
      rwa [mul_inv_cancel₀ (by positivity)] at h2
    have hceil := hillasCeiling_le_of_gt_one γ_c G D Λ hD.le hΛ_gt1
    -- Bound invOnIci PhiHat (Λ * G^4) ≤ s * γ_c
    have hinv_le : invOnIci PhiHat (Λ * G ^ 4) ≤ s * γ_c := by
      refine invOnIci_PhiHat_le_of_le (by positivity) (by nlinarith) ?_
      have hsc := PhiHat_scale_ge hs1.le hγc.le
      have hstep : Λ * G ^ 4 ≤ s ^ 4 * PhiHat γ_c := by
        rw [hPhi_eq]; dsimp only [Λ]
        have : (1 - δ₁) * G ^ 4 ≤ (1 - eps_E P E₀ * Real.sqrt (1 - γ_c⁻¹ ^ 2)) * G ^ 4 :=
          mul_le_mul_of_nonneg_right hfac_ge (by positivity)
        nlinarith [show 0 < s ^ 4 by positivity]
      linarith
    -- Bound G / γ_c ≤ 2 (since γ_c^4 ≥ PhiHat γ_c ≥ (1/2) G^4 ≥ (1/16) G^4)
    have hG_le : G ≤ 2 * γ_c := by
      have h1 : (1 / 2 : ℝ) * G ^ 4 ≤ PhiHat γ_c := by
        rw [hPhi_eq]
        exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      have h2 : PhiHat γ_c ≤ γ_c ^ 4 := PhiHat_le_pow_four hγc.le
      have h3 : G ^ 4 ≤ (2 * γ_c) ^ 4 := by
        have h4 : (2 * γ_c) ^ 4 = 16 * γ_c ^ 4 := by ring
        have hnn : 0 ≤ γ_c ^ 4 := by positivity
        linarith
      exact le_of_pow_le_pow_left₀ (by norm_num) (by positivity) h3
    have hD_le : D * hillasFactor Λ ≤ α * γ_c := by
      have hDG' : D < δ₁ * G := (div_lt_iff₀ hG).mp hDG
      have hhf : hillasFactor Λ ≤ 2 := hillasFactor_le_two hΛ_gt1
      calc D * hillasFactor Λ ≤ D * 2 := mul_le_mul_of_nonneg_left hhf hD.le
        _ ≤ (δ₁ * G) * 2 := by nlinarith
        _ ≤ (δ₁ * (2 * γ_c)) * 2 := by nlinarith
        _ = 4 * δ₁ * γ_c := by ring
        _ ≤ α * γ_c := by nlinarith
    rw [div_le_iff₀ hγc0]
    have hmax_le : max γ_c (invOnIci PhiHat (Λ * G ^ 4)) ≤ s * γ_c :=
      max_le (by nlinarith) hinv_le
    have hα_le : α ≤ ε / 2 := min_le_left _ _
    dsimp only [s] at hmax_le
    nlinarith

private lemma theorem_1a_sharp_part3 :
    ∀ (P : PhysParams) {E₀ R : ℝ}, 0 < E₀ → 0 < R → eps_E P E₀ < 1 →
      ∃ (t₁ : ℝ) (E B : Vec3 → ℝ → Vec3) (x p : ℝ → Vec3),
        0 < t₁ ∧ IsModel1Solution P E B 0 t₁ x p ∧
        (∀ t ∈ Set.Icc 0 t₁, ‖x t‖ ≤ R) ∧
        (∀ t ∈ Set.Icc 0 t₁, ‖E (x t) t‖ = E₀) ∧
        (∀ y t, B y t = 0) ∧
        lorentzGamma P (p 0) = 1 ∧
        1 + (1 - eps_E P E₀) * Delta_lin P E₀ R ≤ lorentzGamma P (p t₁) := by
    intro P E₀ R hE₀ hR heps
    set a := |P.q| * E₀ / (P.m * P.c)
    have ha_pos : 0 < a := by have hq := P.q_abs_pos; have hm := P.hm; have hc := P.hc; positivity
    set e := eps_E P E₀
    have he_nn : 0 ≤ e := P.eps_E_nonneg hE₀.le
    have h1me : 0 < 1 - e := by linarith
    let g : ℝ → ℝ := fun u => a * (1 - e * (u / Real.sqrt (1 + u ^ 2)))
    have hg_cinf : ContDiff ℝ ∞ g := by
      have hsq : ContDiff ℝ ∞ (fun u : ℝ => Real.sqrt (1 + u ^ 2)) :=
        (contDiff_const.add (contDiff_id.pow 2)).sqrt fun u => by positivity
      exact contDiff_const.mul (contDiff_const.sub (contDiff_const.mul (contDiff_id.div hsq fun u =>
        (Real.sqrt_pos.mpr (by positivity)).ne')))
    have hg_ge : ∀ u, a * (1 - e) ≤ g u := by
      intro u
      have hle : u / Real.sqrt (1 + u ^ 2) ≤ 1 := by
        rw [div_le_one (Real.sqrt_pos.mpr (by positivity))]
        exact le_trans (le_abs_self u) (by rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith))
      have h1 : e * (u / Real.sqrt (1 + u ^ 2)) ≤ e := mul_le_of_le_one_right he_nn hle
      dsimp only [g]; nlinarith
    have hg_pos : ∀ u, 0 < g u := fun u => lt_of_lt_of_le (mul_pos ha_pos h1me) (hg_ge u)
    have hg_le : ∀ u, g u ≤ a * (1 + e) := by
      intro u
      have hge : -1 ≤ u / Real.sqrt (1 + u ^ 2) := by
        rw [le_div_iff₀ (Real.sqrt_pos.mpr (by positivity))]
        have h1 : |u| ≤ Real.sqrt (1 + u ^ 2) := by
          rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith)
        linarith [(abs_le.mp h1).1]
      have h1 : -e ≤ e * (u / Real.sqrt (1 + u ^ 2)) := by
        have := mul_le_mul_of_nonneg_left hge he_nn; linarith
      dsimp only [g]; nlinarith
    let T : ℝ → ℝ := fun u => ∫ w in (0 : ℝ)..u, (g w)⁻¹
    have hT_deriv : ∀ u, HasDerivAt T (g u)⁻¹ u := fun u =>
      intervalIntegral.integral_hasDerivAt_right
        ((hg_cinf.continuous.inv₀ fun w => (hg_pos w).ne').intervalIntegrable 0 u)
        ((hg_cinf.continuous.inv₀ fun w => (hg_pos w).ne').stronglyMeasurableAtFilter _ _)
        ((hg_cinf.continuous.inv₀ fun w => (hg_pos w).ne').continuousAt)
    have hT_cinf : ContDiff ℝ ∞ T := by
      rw [show (∞ : WithTop ℕ∞) = ∞ + 1 by simp, contDiff_succ_iff_deriv]
      refine ⟨fun u => (hT_deriv u).differentiableAt, by simp, ?_⟩
      have heq : deriv T = fun u => (g u)⁻¹ := funext fun u => (hT_deriv u).deriv
      rw [heq]
      exact hg_cinf.inv fun u => (hg_pos u).ne'
    have hT'_ge : ∀ u, (a * (1 + e))⁻¹ ≤ (g u)⁻¹ := fun u =>
      inv_anti₀ (hg_pos u) (hg_le u)
    obtain ⟨u, hu_cinf, hu0, hu_right, hu_left, hu_deriv⟩ :=
      exists_smooth_global_inv (inv_pos.mpr (mul_pos ha_pos (by linarith))) hT_cinf hT_deriv
        (hg_cinf.continuous.inv₀ fun w => (hg_pos w).ne') hT'_ge
        (intervalIntegral.integral_same)
    have hu_deriv' : ∀ t, HasDerivAt u (g (u t)) t := fun t => by
      simpa only [inv_inv] using hu_deriv t
    have hu_nonneg : ∀ t, 0 ≤ t → 0 ≤ u t := by
      intro t ht
      have hmono : Monotone u :=
        monotone_of_deriv_nonneg (hu_cinf.differentiable (by simp)) fun s => by
          rw [(hu_deriv' s).deriv]; exact (hg_pos _).le
      rw [← hu0]; exact hmono ht
    let spd : ℝ → ℝ := fun t => P.c * (u t / Real.sqrt (1 + (u t) ^ 2))
    have hspd_cinf : ContDiff ℝ ∞ spd := by
      have hsq : ContDiff ℝ ∞ (fun t : ℝ => Real.sqrt (1 + (u t) ^ 2)) :=
        (contDiff_const.add (hu_cinf.pow 2)).sqrt fun t => by positivity
      exact contDiff_const.mul (hu_cinf.div hsq fun t => (Real.sqrt_pos.mpr (by positivity)).ne')
    let dist : ℝ → ℝ := fun t => ∫ s in (0 : ℝ)..t, spd s
    have hdist_deriv : ∀ t, HasDerivAt dist (spd t) t := fun t =>
      intervalIntegral.integral_hasDerivAt_right
        (hspd_cinf.continuous.intervalIntegrable 0 t)
        (hspd_cinf.continuous.stronglyMeasurableAtFilter _ _)
        hspd_cinf.continuous.continuousAt
    have hdist_cinf : ContDiff ℝ ∞ dist := by
      rw [show (∞ : WithTop ℕ∞) = ∞ + 1 by simp, contDiff_succ_iff_deriv]
      refine ⟨fun t => (hdist_deriv t).differentiableAt, by simp, ?_⟩
      have heq : deriv dist = spd := funext fun t => (hdist_deriv t).deriv
      rw [heq]; exact hspd_cinf
    -- Show dist t → ∞ as t → ∞ so ∃ t₁ > 0 with dist t₁ = 2 * R
    have hu_ge_lin : ∀ t, 0 ≤ t → a * (1 - e) * t ≤ u t := by
      intro t ht
      have hftc : (∫ s in (0 : ℝ)..t, g (u s)) = u t - u 0 :=
        intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht hu_cinf.continuous.continuousOn
          (fun s _ => hu_deriv' s)
          ((hg_cinf.continuous.comp hu_cinf.continuous).intervalIntegrable 0 t)
      have hm : (∫ _ in (0 : ℝ)..t, a * (1 - e)) ≤ ∫ s in (0 : ℝ)..t, g (u s) :=
        intervalIntegral.integral_mono_on ht intervalIntegrable_const
          ((hg_cinf.continuous.comp hu_cinf.continuous).intervalIntegrable 0 t)
          (fun s _ => hg_ge (u s))
      rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, hftc, hu0, sub_zero] at hm
      linarith
    have hdist_top : Tendsto dist atTop atTop := by
      set t_ref := (a * (1 - e))⁻¹
      have ht_ref_pos : 0 < t_ref := inv_pos.mpr (mul_pos ha_pos h1me)
      have hge_after : ∀ t, t_ref ≤ t → P.c / Real.sqrt 2 * (t - t_ref) ≤ dist t := by
        intro t ht
        have hsplit : dist t = dist t_ref + ∫ s in t_ref..t, spd s :=
          (intervalIntegral.integral_add_adjacent_intervals
            (hspd_cinf.continuous.intervalIntegrable 0 t_ref)
            (hspd_cinf.continuous.intervalIntegrable t_ref t)).symm
        have hd_nn : 0 ≤ dist t_ref :=
          intervalIntegral.integral_nonneg ht_ref_pos.le fun s hs => by
            dsimp only [spd]
            exact mul_nonneg P.hc.le (div_nonneg (hu_nonneg s hs.1) (Real.sqrt_nonneg _))
        have hspd_ge : ∀ s ∈ Set.Icc t_ref t, P.c / Real.sqrt 2 ≤ spd s := by
          intro s hs
          have hus : 1 ≤ u s := by
            have hlin := hu_ge_lin s (le_trans ht_ref_pos.le hs.1)
            have h1 : a * (1 - e) * t_ref = 1 := mul_inv_cancel₀ (mul_pos ha_pos h1me).ne'
            have h2 : a * (1 - e) * t_ref ≤ a * (1 - e) * s :=
              mul_le_mul_of_nonneg_left hs.1 (mul_pos ha_pos h1me).le
            linarith
          have hsq : Real.sqrt (1 + (u s) ^ 2) ≤ Real.sqrt 2 * u s := by
            have hr : Real.sqrt 2 * u s = Real.sqrt (2 * (u s) ^ 2) := by
              rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (by linarith)]
            rw [hr]; exact Real.sqrt_le_sqrt (by nlinarith)
          dsimp only [spd]
          rw [div_le_iff₀ (Real.sqrt_pos.mpr (by norm_num)), mul_div_assoc',
              div_mul_eq_mul_div, le_div_iff₀ (Real.sqrt_pos.mpr (by positivity))]
          nlinarith [P.hc]
        have hm := intervalIntegral.integral_mono_on ht (intervalIntegrable_const (μ := MeasureTheory.volume))
          (hspd_cinf.continuous.intervalIntegrable t_ref t) hspd_ge
        rw [intervalIntegral.integral_const, smul_eq_mul] at hm
        linarith
      refine tendsto_atTop_mono' atTop (by filter_upwards [eventually_ge_atTop t_ref] with t ht; exact hge_after t ht) ?_
      exact (tendsto_atTop_add_const_right atTop (-t_ref) tendsto_id).const_mul_atTop
        (div_pos P.hc (Real.sqrt_pos.mpr (by norm_num)))
    obtain ⟨t_hi, ht_hi_nn, ht_hi_val⟩ :=
      ((eventually_ge_atTop (0 : ℝ)).and (hdist_top.eventually (eventually_ge_atTop (2 * R)))).exists
    have hdist0 : dist 0 = 0 := by simp [dist]
    obtain ⟨t₁, ⟨ht₁_nn, _⟩, ht₁_eq⟩ := intermediate_value_Icc ht_hi_nn
      hdist_cinf.continuous.continuousOn ⟨by rw [hdist0]; linarith, ht_hi_val⟩
    have ht₁_pos : 0 < t₁ := by
      rcases eq_or_lt_of_le ht₁_nn with rfl | hgt
      · exfalso; rw [hdist0] at ht₁_eq; linarith
      · exact hgt
    let E : Vec3 → ℝ → Vec3 := fun _ _ => (P.sgn_q * E₀) • eX
    let B : Vec3 → ℝ → Vec3 := fun _ _ => 0
    let x : ℝ → Vec3 := fun t => (-R + dist t) • eX
    let p : ℝ → Vec3 := fun t => (P.m * P.c * u t) • eX
    have heX_norm : ‖eX‖ = 1 := by
      have hsq : ‖eX‖ ^ 2 = 1 := by rw [norm_sq_vec3]; simp [eX]
      exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by simpa using hsq)
    have hγ_eq : ∀ t, lorentzGamma P (p t) = Real.sqrt (1 + (u t) ^ 2) := by
      intro t; unfold lorentzGamma uVec
      dsimp only [p]
      rw [smul_smul, norm_smul, heX_norm, mul_one, Real.norm_eq_abs, sq_abs]
      congr 1; congr 1
      have : 1 / (P.m * P.c) * (P.m * P.c * u t) = u t := by field_simp [P.hm.ne', P.hc.ne']
      rw [this]
    have hv_eq : ∀ t, vVec P (p t) = (spd t) • eX := by
      intro t; unfold vVec; rw [hγ_eq t]; dsimp only [p, spd]; rw [smul_smul]
      congr 1; field_simp [P.hm.ne', P.hc.ne', (Real.sqrt_pos.mpr (by positivity : 0 < 1 + (u t) ^ 2)).ne']
    have hβ_eq : ∀ t, betaVec P (p t) = (u t / Real.sqrt (1 + (u t) ^ 2)) • eX := by
      intro t; unfold betaVec; rw [hv_eq t]; dsimp only [spd]; rw [smul_smul]
      congr 1; field_simp [P.hc.ne']
    have hsol : IsModel1Solution P E B 0 t₁ x p := by
      refine
        { ht := ht₁_pos.le
          hx_c2 := (((contDiff_const.add hdist_cinf).smul contDiff_const).of_le (by simp)).contDiffOn
          hp_c1 := (((contDiff_const.mul hu_cinf).smul contDiff_const).of_le (by simp)).contDiffOn
          hE_cont := continuousOn_const
          hB_cont := continuousOn_const
          hx_deriv := fun t _ => by
            rw [hv_eq t]
            exact ((hdist_deriv t).const_add (-R)).smul_const eX |>.hasDerivWithinAt
          hp_deriv := fun t _ => ?_ }
      have hd : HasDerivAt p ((P.m * P.c * g (u t)) • eX) t :=
        ((hu_deriv' t).const_mul (P.m * P.c)).smul_const eX
      refine hd.hasDerivWithinAt.congr_deriv ?_
      rw [hv_eq t, cross3_zero_right, add_zero]
      have hw : wEffSq P (E (x t) t) 0 (p t) = E₀ ^ 2 / (1 + (u t) ^ 2) := by
        unfold wEffSq lorentzField
        rw [smul_zero, cross3_zero_right, add_zero, hβ_eq t]
        dsimp only [E]
        rw [norm_smul, heX_norm, mul_one, Real.norm_eq_abs, sq_abs,
            real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq, heX_norm,
            one_pow, mul_one]
        have hsqq := P.sgn_q_sq
        have hsq_pos : 0 < 1 + (u t) ^ 2 := by positivity
        have hsq_rt : (Real.sqrt (1 + (u t) ^ 2)) ^ 2 = 1 + (u t) ^ 2 := Real.sq_sqrt hsq_pos.le
        have h1 : (P.sgn_q * E₀) ^ 2 = E₀ ^ 2 := by rw [mul_pow, hsqq, one_mul]
        have h2 : (P.sgn_q * E₀ * (u t / Real.sqrt (1 + (u t) ^ 2))) ^ 2 =
            E₀ ^ 2 * (u t) ^ 2 / (1 + (u t) ^ 2) := by
          rw [mul_pow, mul_pow, div_pow, hsqq, one_mul, hsq_rt]; ring
        rw [h1, h2]
        field_simp [hsq_pos.ne']; ring
      have hPrad : P_rad P (E (x t) t) 0 (p t) = P.τ₀ * (P.q ^ 2 / P.m) * E₀ ^ 2 := by
        unfold P_rad
        rw [hγ_eq t, hw, Real.sq_sqrt (by positivity : 0 ≤ 1 + (u t) ^ 2)]
        field_simp [(by positivity : (1 + (u t) ^ 2) ≠ 0)]
      dsimp only [E]
      rw [hPrad, smul_smul, smul_smul, ← sub_smul]
      congr 1
      have hqsgn : P.q * P.sgn_q = |P.q| := by
        unfold PhysParams.sgn_q
        rw [mul_div_assoc', ← sq, ← sq_abs, sq, mul_div_cancel_right₀ _ P.q_abs_pos.ne']
      have hqsq : |P.q| ^ 2 = P.q ^ 2 := sq_abs P.q
      dsimp only [g, a, e, spd]; unfold eps_E
      have hm := P.hm.ne'; have hc := P.hc.ne'; have hsqne : Real.sqrt (1 + (u t) ^ 2) ≠ 0 :=
        (Real.sqrt_pos.mpr (by positivity)).ne'
      rw [← mul_assoc P.q P.sgn_q E₀, hqsgn]
      field_simp [hm, hc, hsqne]
      rw [← hqsq]; ring
    have hdist_mono : ∀ t ∈ Set.Icc 0 t₁, 0 ≤ dist t ∧ dist t ≤ 2 * R := by
      intro t ht
      have hmono : MonotoneOn dist (Set.Icc 0 t₁) :=
        monotoneOn_of_deriv_nonneg (convex_Icc 0 t₁) hdist_cinf.continuous.continuousOn
          (fun s _ => hdist_cinf.differentiable (by simp) s |>.differentiableWithinAt)
          (fun s hs => by
            rw [interior_Icc] at hs
            rw [(hdist_deriv s).deriv]; dsimp only [spd]
            exact mul_nonneg P.hc.le (div_nonneg (hu_nonneg s hs.1.le) (Real.sqrt_nonneg _)))
      exact ⟨by rw [← hdist0]; exact hmono ⟨le_rfl, ht₁_pos.le⟩ ht ht.1,
        by rw [← ht₁_eq]; exact hmono ht ⟨ht₁_pos.le, le_rfl⟩ ht.2⟩
    -- Lower bound γ(p t₁) ≥ 1 + (1 - e) * Delta_lin
    have hγ_lower : 1 + (1 - e) * Delta_lin P E₀ R ≤ lorentzGamma P (p t₁) := by
      have hγ_deriv : ∀ t ∈ Set.Icc 0 t₁,
          HasDerivAt (fun s => lorentzGamma P (p s))
            ((|P.q| * E₀ / (P.m * P.c ^ 2)) * (1 - e * (u t / Real.sqrt (1 + (u t) ^ 2))) * spd t) t := by
        intro t _
        have h1 : (fun s => lorentzGamma P (p s)) = (fun s => Real.sqrt (1 + (u s) ^ 2)) :=
          funext hγ_eq
        rw [h1]
        have hsq := ((hu_deriv' t).pow 2).const_add 1 |>.sqrt (by positivity : 1 + (u t) ^ 2 ≠ 0)
        refine hsq.congr_deriv ?_
        simp only [Pi.pow_apply, Nat.cast_ofNat, Nat.reduceSub, pow_one]
        dsimp only [g, a, spd]
        have hm := P.hm.ne'; have hc := P.hc.ne'
        have hrt : Real.sqrt (1 + (u t) ^ 2) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
        field_simp [hm, hc, hrt]
      have hftc : (∫ t in (0 : ℝ)..t₁,
          (|P.q| * E₀ / (P.m * P.c ^ 2)) * (1 - e * (u t / Real.sqrt (1 + (u t) ^ 2))) * spd t) =
          lorentzGamma P (p t₁) - lorentzGamma P (p 0) := by
        refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht₁_pos.le
          (Continuous.continuousOn (by
            have h1 : (fun s => lorentzGamma P (p s)) = (fun s => Real.sqrt (1 + (u s) ^ 2)) := funext hγ_eq
            rw [h1]; exact Real.continuous_sqrt.comp (continuous_const.add (hu_cinf.continuous.pow 2))))
          (fun t ht => hγ_deriv t (Set.Ioo_subset_Icc_self ht)) ?_
        refine Continuous.intervalIntegrable ?_ 0 t₁
        exact (continuous_const.mul (continuous_const.sub (continuous_const.mul
          (hu_cinf.continuous.div (Real.continuous_sqrt.comp (continuous_const.add (hu_cinf.continuous.pow 2)))
            fun s => (Real.sqrt_pos.mpr (add_pos_of_pos_of_nonneg zero_lt_one (sq_nonneg _))).ne')))).mul hspd_cinf.continuous
      have hge_int : (∫ t in (0 : ℝ)..t₁, (|P.q| * E₀ / (P.m * P.c ^ 2)) * (1 - e) * spd t) ≤
          lorentzGamma P (p t₁) - lorentzGamma P (p 0) := by
        rw [← hftc]
        refine intervalIntegral.integral_mono_on ht₁_pos.le
          (hspd_cinf.continuous.intervalIntegrable 0 t₁ |>.const_mul _)
          (Continuous.intervalIntegrable ((continuous_const.mul (continuous_const.sub (continuous_const.mul
            (hu_cinf.continuous.div (Real.continuous_sqrt.comp (continuous_const.add (hu_cinf.continuous.pow 2)))
              fun s => (Real.sqrt_pos.mpr (add_pos_of_pos_of_nonneg zero_lt_one (sq_nonneg _))).ne')))).mul hspd_cinf.continuous) 0 t₁)
          fun t ht => ?_
        have hspd_nn : 0 ≤ spd t := mul_nonneg P.hc.le (div_nonneg (hu_nonneg t ht.1) (Real.sqrt_nonneg _))
        have hu_le : u t / Real.sqrt (1 + (u t) ^ 2) ≤ 1 := by
          rw [div_le_one (Real.sqrt_pos.mpr (by positivity))]
          exact le_trans (le_abs_self _) (by rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith))
        have hcal : 0 ≤ |P.q| * E₀ / (P.m * P.c ^ 2) := by
          have hq := P.q_abs_pos; have hm := P.hm; have hc := P.hc; positivity
        have h1me_le : 1 - e ≤ 1 - e * (u t / Real.sqrt (1 + (u t) ^ 2)) := by
          have := mul_le_of_le_one_right he_nn hu_le; linarith
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1me_le hcal) hspd_nn
      rw [intervalIntegral.integral_const_mul] at hge_int
      have hγ0 : lorentzGamma P (p 0) = 1 := by rw [hγ_eq 0, hu0]; norm_num
      have hdist_val : (∫ t in (0 : ℝ)..t₁, spd t) = 2 * R := ht₁_eq
      rw [hdist_val, hγ0] at hge_int
      have hD_eq : (|P.q| * E₀ / (P.m * P.c ^ 2)) * (1 - e) * (2 * R) = (1 - e) * Delta_lin P E₀ R := by
        unfold Delta_lin; ring
      linarith
    refine ⟨t₁, E, B, x, p, ht₁_pos, hsol, ?_, ?_, fun _ _ => rfl, ?_, hγ_lower⟩
    · intro t ht
      dsimp only [x]
      rw [norm_smul, heX_norm, mul_one, Real.norm_eq_abs, abs_le]
      obtain ⟨h0, h2R⟩ := hdist_mono t ht
      constructor <;> linarith
    · intro t _
      dsimp only [E]
      rw [norm_smul, heX_norm, mul_one, Real.norm_eq_abs, abs_mul, P.abs_sgn_q, one_mul,
          abs_of_pos hE₀]
    · rw [hγ_eq 0, hu0]; norm_num

private lemma theorem_1a_sharp_part4 :
    ∀ ε : ℝ, 0 < ε → ∃ M δ : ℝ, 0 < M ∧ 0 < δ ∧
      ∀ (P : PhysParams) (E₀ R γ_m : ℝ), 0 < E₀ → 0 < R →
        M < Delta_lin P E₀ R → M < Delta_lin P E₀ R / gamma_curv P E₀ R →
        eps_E P E₀ < δ →
        1 + (1 - eps_E P E₀) * Delta_lin P E₀ R ≤ γ_m →
        hillasCeiling PhiHat 1 (gamma_curv P E₀ R) (Delta_lin P E₀ R) / γ_m ≤ 1 + ε := by
    intro ε hε
    set α := min (ε / 4) (1 / 4)
    have hα : 0 < α := lt_min (by linarith) (by norm_num)
    -- Pick M large enough that 4/√M ≤ α and 2/(1 + √(1 - M⁻²)) ≤ 1 + α, and δ = α / (1 + 2α)
    set M := max 4 (16 / α ^ 2)
    have hM_pos : 0 < M := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
    set δ := α / (1 + 2 * α)
    have hδ_pos : 0 < δ := div_pos hα (by linarith)
    refine ⟨M, δ, hM_pos, hδ_pos, ?_⟩
    intro P E₀ R γ_m hE₀ hR hDM hDGM heps hγm
    set G := gamma_curv P E₀ R
    set D := Delta_lin P E₀ R
    have hG : 0 < G := P.gamma_curv_pos hE₀ hR
    have hD : 0 < D := P.Delta_lin_pos hE₀ hR
    have hM4 : 4 ≤ M := le_max_left _ _
    have hMα : 16 / α ^ 2 ≤ M := le_max_right _ _
    have hD_gt4 : 4 < D := lt_of_le_of_lt hM4 hDM
    have hDG_gt4 : 4 < D / G := lt_of_le_of_lt hM4 hDGM
    have hDG_gt1 : 1 < D / G := by linarith
    set Λ := (D / G) ^ 2
    have hΛ_gt1 : 1 < Λ := by dsimp only [Λ]; nlinarith
    have hceil := hillasCeiling_le_of_gt_one 1 G D Λ hD.le hΛ_gt1
    -- Bound invOnIci PhiHat (Λ * G^4) ≤ max 2 (2 * D / √M) ≤ α * D
    have hΛG4 : Λ * G ^ 4 = D ^ 2 * G ^ 2 := by
      dsimp only [Λ]; field_simp [hG.ne']
    have hinv_le : invOnIci PhiHat (Λ * G ^ 4) ≤ max 2 (2 * D / Real.sqrt M) := by
      refine invOnIci_PhiHat_le_of_le (by positivity) (by linarith [le_max_left (2 : ℝ) (2 * D / Real.sqrt M)]) ?_
      have hge2 : 2 ≤ max 2 (2 * D / Real.sqrt M) := le_max_left _ _
      have hPhi_ge := PhiHat_ge_quarter_pow_four hge2
      have h1 : 2 * D / Real.sqrt M ≤ max 2 (2 * D / Real.sqrt M) := le_max_right _ _
      have h2 : (2 * D / Real.sqrt M) ^ 4 ≤ (max 2 (2 * D / Real.sqrt M)) ^ 4 :=
        pow_le_pow_left₀ (by positivity) h1 4
      have h3 : (1 / 4 : ℝ) * (2 * D / Real.sqrt M) ^ 4 = 4 * D ^ 4 / M ^ 2 := by
        rw [div_pow, mul_pow, show (Real.sqrt M) ^ 4 = ((Real.sqrt M) ^ 2) ^ 2 by ring,
            Real.sq_sqrt hM_pos.le]
        ring
      have hMG : G < D / M := by
        rw [lt_div_iff₀ hM_pos]
        have := (lt_div_iff₀ hG).mp hDGM
        linarith
      have h4 : D ^ 2 * G ^ 2 ≤ 4 * D ^ 4 / M ^ 2 := by
        have hG2 : G ^ 2 ≤ (D / M) ^ 2 := sq_le_sq' (by linarith [div_pos hD hM_pos]) hMG.le
        rw [div_pow] at hG2
        have hle1 : D ^ 2 * G ^ 2 ≤ D ^ 2 * (D ^ 2 / M ^ 2) := mul_le_mul_of_nonneg_left hG2 (sq_nonneg D)
        have hpos : 0 ≤ D ^ 4 / M ^ 2 := by positivity
        have heq1 : D ^ 2 * (D ^ 2 / M ^ 2) = D ^ 4 / M ^ 2 := by ring
        have heq4 : 4 * D ^ 4 / M ^ 2 = 4 * (D ^ 4 / M ^ 2) := by ring
        linarith
      rw [hΛG4]; linarith
    have hsqrtM : 4 / α ≤ Real.sqrt M := by
      rw [Real.le_sqrt (by positivity) hM_pos.le]
      rw [div_pow]; norm_num; exact hMα
    have hmax_le : max 1 (invOnIci PhiHat (Λ * G ^ 4)) ≤ α * D := by
      have h2_le : 2 ≤ α * D := by
        have h4 : 4 / α ≤ M := by
          have h1 : 4 / α ≤ 16 / α ^ 2 := by
            rw [div_le_div_iff₀ hα (sq_pos_of_pos hα)]
            have : α ≤ 1 / 4 := min_le_right _ _
            nlinarith
          linarith
        have h2 : 4 / α < D := lt_of_le_of_lt h4 hDM
        have h3 := (div_lt_iff₀ hα).mp h2
        linarith
      have h2DM : 2 * D / Real.sqrt M ≤ α * D := by
        rw [div_le_iff₀ (Real.sqrt_pos.mpr hM_pos)]
        have : 2 ≤ α * Real.sqrt M := by
          have := (div_le_iff₀ hα).mp hsqrtM
          linarith
        nlinarith
      exact max_le (by linarith) (le_trans hinv_le (max_le h2_le h2DM))
    -- Bound hillasFactor Λ ≤ 1 + α
    have hhf_le : hillasFactor Λ ≤ 1 + α := by
      rw [hillasFactor_eq_two_div hΛ_gt1]
      have hinv_Λ : Λ⁻¹ ≤ 1 / M ^ 2 := by
        dsimp only [Λ]
        rw [one_div, inv_le_inv₀ (by positivity) (sq_pos_of_pos hM_pos)]
        exact sq_le_sq' (by linarith) hDGM.le
      have h1m : 1 - 1 / M ^ 2 ≤ 1 - Λ⁻¹ := by linarith
      have hrt : 1 - α / 2 ≤ Real.sqrt (1 - Λ⁻¹) := by
        refine le_trans ?_ (Real.sqrt_le_sqrt h1m)
        rw [Real.le_sqrt (by linarith [min_le_right (ε / 4) (1 / 4 : ℝ)]) (by
          have : 1 ≤ M ^ 2 := by nlinarith
          have : 1 / M ^ 2 ≤ 1 := div_le_one_of_le₀ this (by positivity)
          linarith)]
        have hM2 : (1 / M ^ 2 : ℝ) ≤ α / 2 := by
          have h1 : 16 / α ^ 2 ≤ M := hMα
          have h2 : α ≤ 1 / 4 := min_le_right _ _
          have h3 : 2 / α ≤ M ^ 2 := by
            have : 16 / α ^ 2 ≥ 2 / α := by
              rw [ge_iff_le, div_le_div_iff₀ hα (sq_pos_of_pos hα)]; nlinarith
            nlinarith
          rw [div_le_iff₀ (sq_pos_of_pos hM_pos)]
          have := (div_le_iff₀ hα).mp h3
          nlinarith
        have hα_q : α ≤ 1 / 4 := min_le_right _ _
        nlinarith [sq_nonneg α]
      have hden : 0 < 1 + Real.sqrt (1 - Λ⁻¹) := by linarith [Real.sqrt_nonneg (1 - Λ⁻¹)]
      rw [div_le_iff₀ hden]
      have : α ≤ 1 / 4 := min_le_right _ _
      nlinarith
    have hγm_ge : (1 - δ) * D ≤ γ_m := by
      have : 1 + (1 - δ) * D ≤ 1 + (1 - eps_E P E₀) * D := by nlinarith
      linarith
    have h1mδ : 0 < 1 - δ := by
      dsimp only [δ]; rw [sub_pos, div_lt_one (by linarith)]; linarith
    have hγm_pos : 0 < γ_m := lt_of_lt_of_le (mul_pos h1mδ hD) hγm_ge
    rw [div_le_iff₀ hγm_pos]
    have hnum : hillasCeiling PhiHat 1 G D ≤ (1 + 2 * α) * D := by nlinarith
    have hratio : (1 + 2 * α) ≤ (1 + ε) * (1 - δ) := by
      dsimp only [δ]
      have hden : 0 < 1 + 2 * α := by linarith
      have h1m : 1 - α / (1 + 2 * α) = (1 + α) / (1 + 2 * α) := by field_simp [hden.ne']; ring
      rw [h1m, mul_div_assoc', le_div_iff₀ hden]
      have hα_le : α ≤ ε / 4 := min_le_left _ _
      have hα_q : α ≤ 1 / 4 := min_le_right _ _
      nlinarith
    nlinarith

private lemma chord_in_ball {ρ R_δ u : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hR : 0 < R_δ)
    (hu0 : 0 ≤ u) (hu1 : u ≤ 2 * Real.sqrt (1 - ρ) * R_δ) :
    (-(2 * (1 - ρ) ^ ((3 : ℝ) / 2) / (2 - ρ)) * R_δ + u) ^ 2 +
      ((ρ * (1 - ρ) / (2 - ρ)) * R_δ - ρ * R_δ) ^ 2 ≤ R_δ ^ 2 := by
  set x_c := -(2 * (1 - ρ) ^ ((3 : ℝ) / 2) / (2 - ρ)) * R_δ
  set y_c := (ρ * (1 - ρ) / (2 - ρ)) * R_δ
  set r_δ := ρ * R_δ
  set L_str := 2 * Real.sqrt (1 - ρ) * R_δ
  have h1mρ : 0 < 1 - ρ := by linarith
  have h2mρ : 0 < 2 - ρ := by linarith
  have hy_eq : y_c - r_δ = -(ρ / (2 - ρ)) * R_δ := by
    dsimp only [y_c, r_δ]; field_simp [h2mρ.ne']; ring
  have hright_eq : x_c + L_str = (2 * Real.sqrt (1 - ρ) / (2 - ρ)) * R_δ := by
    dsimp only [x_c, L_str]
    have h32 : (1 - ρ) ^ ((3 : ℝ) / 2) = (1 - ρ) * Real.sqrt (1 - ρ) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_one_add' h1mρ.le (by norm_num)]; norm_num
    rw [h32]; field_simp [h2mρ.ne']; ring
  have hright_sq : (x_c + L_str) ^ 2 + (y_c - r_δ) ^ 2 = R_δ ^ 2 := by
    rw [hright_eq, hy_eq]
    have hsq : (Real.sqrt (1 - ρ)) ^ 2 = 1 - ρ := Real.sq_sqrt h1mρ.le
    field_simp [h2mρ.ne']
    rw [hsq]; ring
  have hleft_sq : x_c ^ 2 + (y_c - r_δ) ^ 2 ≤ R_δ ^ 2 := by
    rw [hy_eq]; dsimp only [x_c]
    have h32 : ((1 - ρ) ^ ((3 : ℝ) / 2)) ^ 2 = (1 - ρ) ^ 3 := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul h1mρ.le]; norm_num
    have h1 : (1 - ρ) ^ 3 ≤ 1 - ρ := by
      have hsq1 : (1 - ρ) ^ 2 ≤ 1 := by nlinarith
      nlinarith
    have hden : 0 < (2 - ρ) ^ 2 := sq_pos_of_pos h2mρ
    have hnum : (4 * (1 - ρ) ^ 3 + ρ ^ 2) * R_δ ^ 2 ≤ (2 - ρ) ^ 2 * R_δ ^ 2 :=
      mul_le_mul_of_nonneg_right (by linarith [show (2 - ρ) ^ 2 = 4 * (1 - ρ) + ρ ^ 2 by ring]) (sq_nonneg R_δ)
    have hlhs : (-(2 * (1 - ρ) ^ ((3 : ℝ) / 2) / (2 - ρ)) * R_δ) ^ 2 +
        (-(ρ / (2 - ρ)) * R_δ) ^ 2 = (4 * (1 - ρ) ^ 3 + ρ ^ 2) * R_δ ^ 2 / (2 - ρ) ^ 2 := by
      field_simp [h2mρ.ne']
      rw [h32]; ring
    rw [hlhs, div_le_iff₀ hden]; linarith
  have hconv : (x_c + u) ^ 2 ≤ max (x_c ^ 2) ((x_c + L_str) ^ 2) := by
    rcases le_or_gt (x_c + u) 0 with hle | hgt
    · exact le_trans (by nlinarith) (le_max_left _ _)
    · exact le_trans (by nlinarith) (le_max_right _ _)
  rcases le_total (x_c ^ 2) ((x_c + L_str) ^ 2) with hle | hle
  · rw [max_eq_right hle] at hconv; linarith
  · rw [max_eq_left hle] at hconv; linarith

set_option maxHeartbeats 1200000 in
private lemma theorem_1a_sharp_part5 :
    ∀ {η : ℝ}, 0 < η → ∀ ε : ℝ, 0 < ε → ∃ δ₀ : ℝ, 0 < δ₀ ∧
      ∀ (P : PhysParams) (E₀ R : ℝ), 0 < E₀ → 0 < R →
        Delta_lin P E₀ R / gamma_curv P E₀ R = η →
        eps_E P E₀ < δ₀ →
        ∃ (t₁ : ℝ) (E B : Vec3 → ℝ → Vec3) (x p : ℝ → Vec3),
          0 < t₁ ∧ IsModel1Solution P E B 0 t₁ x p ∧
          ContDiff ℝ ∞ x ∧ ContDiff ℝ ∞ p ∧
          (∀ t ∈ Set.Icc 0 t₁, ‖x t‖ < R) ∧
          (∀ t ∈ Set.Icc 0 t₁, ‖E (x t) t‖ ≤ E₀) ∧
          (Real.sqrt (1 + η ^ 2) - ε) * gamma_curv P E₀ R ≤ lorentzGamma P (p t₁) := by
    intro η hη ε hε
    set ρ := (1 + η ^ 2)⁻¹
    have hρ_pos : 0 < ρ := inv_pos.mpr (by positivity)
    have hρ_lt1 : ρ < 1 := by
      rw [inv_lt_one_iff₀]; right; nlinarith
    have h1mρ_pos : 0 < 1 - ρ := by linarith
    set Sη := Real.sqrt (1 + η ^ 2)
    have hSη_pos : 0 < Sη := Real.sqrt_pos.mpr (by positivity)
    have hSη_id : Real.sqrt ρ + η * Real.sqrt (1 - ρ) = Sη := by
      have h1mρ : 1 - ρ = η ^ 2 / (1 + η ^ 2) := by
        dsimp only [ρ]; field_simp [(by positivity : 1 + η ^ 2 ≠ 0)]; ring
      rw [h1mρ, Real.sqrt_div (sq_nonneg η), Real.sqrt_sq hη.le]
      dsimp only [ρ, Sη]
      rw [Real.sqrt_inv]
      have hrt : Real.sqrt (1 + η ^ 2) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
      have hsq : Real.sqrt (1 + η ^ 2) ^ 2 = 1 + η ^ 2 := Real.sq_sqrt (by positivity)
      field_simp [hrt]; linarith
    -- Pick small δ ∈ (0, 1/4) and δ₀ ∈ (0, 1/8) so (1 - δ₀)^(1/4) √(1 - δ) √ρ + (1 - δ₀)(1 - 2δ) η √(1 - ρ) ≥ Sη - ε
    set δ := min (1 / 8) (ε / (8 * Sη))
    have hδ_pos : 0 < δ := lt_min (by norm_num) (div_pos hε (by positivity))
    have hδ_le : δ ≤ 1 / 8 := min_le_left _ _
    have hδ_ε : δ ≤ ε / (8 * Sη) := min_le_right _ _
    set δ₀ := min (1 / 8) (ε / (8 * Sη))
    have hδ₀_pos : 0 < δ₀ := lt_min (by norm_num) (div_pos hε (by positivity))
    have hδ₀_le : δ₀ ≤ 1 / 8 := min_le_left _ _
    have hδ₀_ε : δ₀ ≤ ε / (8 * Sη) := min_le_right _ _
    refine ⟨δ₀, hδ₀_pos, ?_⟩
    intro P E₀ R hE₀ hR hDG heps
    set G := gamma_curv P E₀ R
    set D := Delta_lin P E₀ R
    have hG : 0 < G := P.gamma_curv_pos hE₀ hR
    have hD : 0 < D := P.Delta_lin_pos hE₀ hR
    have hD_eq : D = η * G := (div_eq_iff hG.ne').mp hDG
    set e := eps_E P E₀
    have he_nn : 0 ≤ e := P.eps_E_nonneg hE₀.le
    have he_lt : e < 1 / 8 := lt_of_lt_of_le heps hδ₀_le
    -- Off-center circle radius r_δ = ρ * R_δ, where R_δ = (1 - δ) * R
    set R_δ := (1 - δ) * R
    have hRδ_pos : 0 < R_δ := mul_pos (by linarith) hR
    set r_δ := ρ * R_δ
    have hrδ_pos : 0 < r_δ := mul_pos hρ_pos hRδ_pos
    -- Solve circular steady-state equation for radius r_δ: PhiHat γ_c = (1 - e β_c) * G_r^4
    set G_r := gamma_curv P E₀ r_δ
    have hGr_pos : 0 < G_r := P.gamma_curv_pos hE₀ hrδ_pos
    have hGr_eq : G_r = Real.sqrt (r_δ / R) * G := by
      have h4 : G_r ^ 4 = (Real.sqrt (r_δ / R) * G) ^ 4 := by
        dsimp only [G_r, G]
        rw [P.γ_curv_pow_four hE₀.le hrδ_pos.le]
        conv_rhs => rw [mul_pow, P.γ_curv_pow_four hE₀.le hR.le]
        rw [show (Real.sqrt (r_δ / R)) ^ 4 = ((Real.sqrt (r_δ / R)) ^ 2) ^ 2 by ring,
            Real.sq_sqrt (div_nonneg hrδ_pos.le hR.le)]
        field_simp [hR.ne', P.q_abs_pos.ne']
      exact (pow_left_inj₀ hGr_pos.le (by positivity) (by norm_num)).mp h4
    let f_circ : ℝ → ℝ := fun γ => PhiHat γ + e * Real.sqrt (1 - γ⁻¹ ^ 2) * G_r ^ 4
    have hfc_cont : ContinuousOn f_circ (Set.Ici 1) := by
      have hPhi_c : ContinuousOn PhiHat (Set.Ici 1) :=
        (theorem_1_phiHat_bijection_proof.2.2.1).continuousOn
      have hsq_c : ContinuousOn (fun γ : ℝ => Real.sqrt (1 - γ⁻¹ ^ 2)) (Set.Ici 1) :=
        Real.continuous_sqrt.comp_continuousOn
          (continuousOn_const.sub ((continuousOn_id.inv₀ fun x hx => by
            simp only [id_eq]; linarith [Set.mem_Ici.mp hx]).pow 2))
      exact hPhi_c.add ((continuousOn_const.mul hsq_c).mul continuousOn_const)
    have hfc_top : Tendsto f_circ atTop atTop :=
      tendsto_atTop_mono' atTop
        (by filter_upwards [eventually_ge_atTop (1 : ℝ)] with γ _; dsimp only [f_circ]
            linarith [show 0 ≤ e * Real.sqrt (1 - γ⁻¹ ^ 2) * G_r ^ 4 by positivity])
        PhiHat_tendsto_atTop
    obtain ⟨γ_hi, hγ_hi_ge, hγ_hi_val⟩ :=
      ((eventually_ge_atTop (1 : ℝ)).and (hfc_top.eventually (eventually_ge_atTop (G_r ^ 4)))).exists
    obtain ⟨γ_c, ⟨hγc_ge1, _⟩, hγc_eq⟩ :=
      intermediate_value_Icc hγ_hi_ge (hfc_cont.mono Set.Icc_subset_Ici_self)
        ⟨by simp [f_circ, PhiHat_one]; positivity, hγ_hi_val⟩
    have hγc_gt1 : 1 < γ_c := by
      rcases eq_or_lt_of_le hγc_ge1 with rfl | hgt
      · exfalso; simp [f_circ, PhiHat_one] at hγc_eq; linarith [pow_pos hGr_pos 4]
      · exact hgt
    have hPhi_c : PhiHat γ_c = (1 - e * Real.sqrt (1 - γ_c⁻¹ ^ 2)) * G_r ^ 4 := by
      dsimp only [f_circ] at hγc_eq; linarith
    -- Geometry: chord from (x_c, y_c - r_δ, 0) of length L_str = 2 √(1 - ρ) R_δ
    set x_c := -(2 * (1 - ρ) ^ ((3 : ℝ) / 2) / (2 - ρ)) * R_δ
    set y_c := (ρ * (1 - ρ) / (2 - ρ)) * R_δ
    set L_str := 2 * Real.sqrt (1 - ρ) * R_δ
    have hLstr_pos : 0 < L_str := by positivity
    -- Choose tiny ramp length ℓ so that ramp displacement + angular drift < δ * R / 2 and ℓ ≤ δ * L_str
    set ℓ := min (δ * r_δ * R / (4 * (R + r_δ))) (δ * L_str / 2)
    have hℓ_pos : 0 < ℓ := lt_min (by positivity) (by positivity)
    -- Curvature profile κ(s) = r_δ⁻¹ * smoothStep (s / ℓ) (supported on s ≤ ℓ)
    let κ : ℝ → ℝ := fun s => r_δ⁻¹ * smoothStep (s / ℓ)
    have hκ_cinf : ContDiff ℝ ∞ κ :=
      contDiff_const.mul (smoothStep_contDiff.comp (contDiff_id.div_const ℓ))
    have hκ_bounds : ∀ s, 0 ≤ κ s ∧ κ s ≤ r_δ⁻¹ := fun s => by
      obtain ⟨h0, h1⟩ := smoothStep_mem_Icc (s / ℓ)
      exact ⟨mul_nonneg (inv_nonneg.mpr hrδ_pos.le) h0,
        by simpa using mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hrδ_pos.le)⟩
    have hκ_zero : ∀ s, ℓ ≤ s → κ s = 0 := fun s hs => by
      dsimp only [κ]
      rw [smoothStep_eq_zero_of_one_le ((one_le_div hℓ_pos).mpr hs), mul_zero]
    -- Angle θ(s) = ∫_0^s κ(σ) dσ and position X(s) = (x_c, y_c - r_δ, 0) + ∫_0^s (cos θ, sin θ, 0) dσ
    let θ : ℝ → ℝ := fun s => ∫ σ in (0 : ℝ)..s, κ σ
    have hθ_deriv : ∀ s, HasDerivAt θ (κ s) s := fun s =>
      intervalIntegral.integral_hasDerivAt_right (hκ_cinf.continuous.intervalIntegrable 0 s)
        (hκ_cinf.continuous.stronglyMeasurableAtFilter _ _) hκ_cinf.continuous.continuousAt
    have hθ_cinf : ContDiff ℝ ∞ θ := by
      rw [show (∞ : WithTop ℕ∞) = ∞ + 1 by simp, contDiff_succ_iff_deriv]
      refine ⟨fun s => (hθ_deriv s).differentiableAt, by simp, ?_⟩
      rw [show deriv θ = κ from funext fun s => (hθ_deriv s).deriv]; exact hκ_cinf
    let X0 : ℝ → ℝ := fun s => x_c + ∫ σ in (0 : ℝ)..s, Real.cos (θ σ)
    let X1 : ℝ → ℝ := fun s => (y_c - r_δ) + ∫ σ in (0 : ℝ)..s, Real.sin (θ σ)
    have hX0_deriv : ∀ s, HasDerivAt X0 (Real.cos (θ s)) s := fun s =>
      (intervalIntegral.integral_hasDerivAt_right
        ((Real.continuous_cos.comp hθ_cinf.continuous).intervalIntegrable 0 s)
        ((Real.continuous_cos.comp hθ_cinf.continuous).stronglyMeasurableAtFilter _ _)
        (Real.continuous_cos.comp hθ_cinf.continuous).continuousAt).const_add x_c
    have hX1_deriv : ∀ s, HasDerivAt X1 (Real.sin (θ s)) s := fun s =>
      (intervalIntegral.integral_hasDerivAt_right
        ((Real.continuous_sin.comp hθ_cinf.continuous).intervalIntegrable 0 s)
        ((Real.continuous_sin.comp hθ_cinf.continuous).stronglyMeasurableAtFilter _ _)
        (Real.continuous_sin.comp hθ_cinf.continuous).continuousAt).const_add (y_c - r_δ)
    have hX0_cinf : ContDiff ℝ ∞ X0 := by
      rw [show (∞ : WithTop ℕ∞) = ∞ + 1 by simp, contDiff_succ_iff_deriv]
      refine ⟨fun s => (hX0_deriv s).differentiableAt, by simp, ?_⟩
      rw [show deriv X0 = fun s => Real.cos (θ s) from funext fun s => (hX0_deriv s).deriv]
      exact Real.contDiff_cos.comp hθ_cinf
    have hX1_cinf : ContDiff ℝ ∞ X1 := by
      rw [show (∞ : WithTop ℕ∞) = ∞ + 1 by simp, contDiff_succ_iff_deriv]
      refine ⟨fun s => (hX1_deriv s).differentiableAt, by simp, ?_⟩
      rw [show deriv X1 = fun s => Real.sin (θ s) from funext fun s => (hX1_deriv s).deriv]
      exact Real.contDiff_sin.comp hθ_cinf
    let X : ℝ → Vec3 := fun s => WithLp.toLp 2 ![X0 s, X1 s, 0]
    -- Prescribed smooth Lorentz factor γ(s) = γ_c + ∫_0^s γ'(σ) dσ with
    -- γ'(s) = calE * (1 - e) * (1 - smoothStep ((s - ℓ) / ℓ)) (supported on s ≥ ℓ!)
    set calE := |P.q| * E₀ / (P.m * P.c ^ 2)
    have hcalE_pos : 0 < calE := by have hq := P.q_abs_pos; have hm := P.hm; have hc := P.hc; positivity
    let γ' : ℝ → ℝ := fun s => calE * (1 - e) * (1 - smoothStep ((s - ℓ) / ℓ))
    have hγ'_cinf : ContDiff ℝ ∞ γ' :=
      contDiff_const.mul (contDiff_const.sub (smoothStep_contDiff.comp ((contDiff_id.sub contDiff_const).div_const ℓ)))
    have hγ'_nn : ∀ s, 0 ≤ γ' s := fun s => by
      dsimp only [γ']
      have h1 := (smoothStep_mem_Icc ((s - ℓ) / ℓ)).2
      have h2 : 0 ≤ 1 - e := by linarith
      exact mul_nonneg (mul_nonneg hcalE_pos.le h2) (by linarith)
    have hγ'_zero : ∀ s, s ≤ ℓ → γ' s = 0 := fun s hs => by
      dsimp only [γ']
      rw [smoothStep_eq_one_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hℓ_pos.le), sub_self, mul_zero]
    have hγ'_top : ∀ s, 2 * ℓ ≤ s → γ' s = calE * (1 - e) := fun s hs => by
      dsimp only [γ']
      have : 1 ≤ (s - ℓ) / ℓ := (one_le_div hℓ_pos).mpr (by linarith)
      rw [smoothStep_eq_zero_of_one_le this, sub_zero, mul_one]
    let γ : ℝ → ℝ := fun s => γ_c + ∫ σ in (0 : ℝ)..s, γ' σ
    have hγ_deriv : ∀ s, HasDerivAt γ (γ' s) s := fun s =>
      (intervalIntegral.integral_hasDerivAt_right (hγ'_cinf.continuous.intervalIntegrable 0 s)
        (hγ'_cinf.continuous.stronglyMeasurableAtFilter _ _) hγ'_cinf.continuous.continuousAt).const_add γ_c
    have hγ_cinf : ContDiff ℝ ∞ γ := by
      rw [show (∞ : WithTop ℕ∞) = ∞ + 1 by simp, contDiff_succ_iff_deriv]
      refine ⟨fun s => (hγ_deriv s).differentiableAt, by simp, ?_⟩
      rw [show deriv γ = γ' from funext fun s => (hγ_deriv s).deriv]; exact hγ'_cinf
    have hγ_const : ∀ s, s ≤ ℓ → γ s = γ_c := by
      intro s hs
      dsimp only [γ]
      have h0 : (∫ σ in (0 : ℝ)..s, γ' σ) = 0 := by
        rcases le_or_gt 0 s with h0s | hs0
        · rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) fun σ hσ => by
            rw [Set.uIcc_of_le h0s] at hσ; exact hγ'_zero σ (le_trans hσ.2 hs)]
          exact intervalIntegral.integral_zero
        · rw [intervalIntegral.integral_symm]
          have : (∫ σ in s..(0 : ℝ), γ' σ) = 0 := by
            rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) fun σ hσ => by
              rw [Set.uIcc_of_le hs0.le] at hσ; exact hγ'_zero σ (le_trans hσ.2 hℓ_pos.le)]
            exact intervalIntegral.integral_zero
          linarith
      linarith
    have hγ_ge_c : ∀ s, γ_c ≤ γ s := by
      intro s
      rcases le_or_gt s ℓ with hle | hgt
      · rw [hγ_const s hle]
      · dsimp only [γ]
        have hnn : 0 ≤ ∫ σ in (0 : ℝ)..s, γ' σ :=
          intervalIntegral.integral_nonneg (le_trans hℓ_pos.le hgt.le) fun σ _ => hγ'_nn σ
        linarith
    -- β(s) = √(1 - γ(s)⁻²) ≥ β_c > 0
    let β : ℝ → ℝ := fun s => Real.sqrt (1 - (γ s)⁻¹ ^ 2)
    have hβ_pos : ∀ s, 0 < β s := fun s => by
      have hgt1 : 1 < γ s := lt_of_lt_of_le hγc_gt1 (hγ_ge_c s)
      have hinv : (γ s)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hgt1
      exact Real.sqrt_pos.mpr (by nlinarith [inv_pos.mpr (show 0 < γ s by linarith)])
    have hβ_lt1 : ∀ s, β s < 1 := fun s => by
      have hgt0 : 0 < γ s := by linarith [hγ_ge_c s]
      rw [Real.sqrt_lt' zero_lt_one]
      linarith [sq_pos_of_pos (inv_pos.mpr hgt0)]
    have hβ_cinf : ContDiff ℝ ∞ β := by
      have hγ_nz : ∀ s, γ s ≠ 0 := fun s => by linarith [hγ_ge_c s]
      have hpos : ∀ s, 1 - (γ s)⁻¹ ^ 2 ≠ 0 := fun s => by
        have hbp := hβ_pos s
        dsimp only [β] at hbp
        intro h0; rw [h0, Real.sqrt_zero] at hbp; exact lt_irrefl 0 hbp
      exact (contDiff_const.sub ((hγ_cinf.inv hγ_nz).pow 2)).sqrt hpos
    -- Time map t(s) = ∫_0^s (P.c * β σ)⁻¹ dσ is a global C^∞ diffeomorphism!
    let t_of_s : ℝ → ℝ := fun s => ∫ σ in (0 : ℝ)..s, (P.c * β σ)⁻¹
    have ht_deriv : ∀ s, HasDerivAt t_of_s (P.c * β s)⁻¹ s := fun s =>
      intervalIntegral.integral_hasDerivAt_right
        (((hβ_cinf.continuous.const_mul P.c).inv₀ fun σ => (mul_pos P.hc (hβ_pos σ)).ne').intervalIntegrable 0 s)
        (((hβ_cinf.continuous.const_mul P.c).inv₀ fun σ => (mul_pos P.hc (hβ_pos σ)).ne').stronglyMeasurableAtFilter _ _)
        ((hβ_cinf.continuous.const_mul P.c).inv₀ fun σ => (mul_pos P.hc (hβ_pos σ)).ne').continuousAt
    have ht_cinf : ContDiff ℝ ∞ t_of_s := by
      rw [show (∞ : WithTop ℕ∞) = ∞ + 1 by simp, contDiff_succ_iff_deriv]
      refine ⟨fun s => (ht_deriv s).differentiableAt, by simp, ?_⟩
      rw [show deriv t_of_s = fun s => (P.c * β s)⁻¹ from funext fun s => (ht_deriv s).deriv]
      exact (contDiff_const.mul hβ_cinf).inv fun s => (mul_pos P.hc (hβ_pos s)).ne'
    have ht'_ge : ∀ s, P.c⁻¹ ≤ (P.c * β s)⁻¹ := fun s =>
      inv_anti₀ (mul_pos P.hc (hβ_pos s)) (by nlinarith [P.hc, hβ_lt1 s])
    obtain ⟨s_of_t, hs_cinf, hs0, hs_right, hs_left, hs_deriv⟩ :=
      exists_smooth_global_inv (inv_pos.mpr P.hc) ht_cinf ht_deriv
        ((hβ_cinf.continuous.const_mul P.c).inv₀ fun σ => (mul_pos P.hc (hβ_pos σ)).ne') ht'_ge
        intervalIntegral.integral_same
    have hs_deriv' : ∀ t, HasDerivAt s_of_t (P.c * β (s_of_t t)) t := fun t => by
      simpa only [inv_inv] using hs_deriv t
    -- Define x(t), p(t), E(y, t), B(y, t)
    set S_tot := ℓ + L_str
    set t₁ := t_of_s S_tot
    have ht₁_pos : 0 < t₁ := by
      have hmono : StrictMono t_of_s :=
        strictMono_of_deriv_pos fun s => by rw [(ht_deriv s).deriv]; exact inv_pos.mpr (mul_pos P.hc (hβ_pos s))
      have hlt : t_of_s 0 < t_of_s S_tot := hmono (by positivity)
      have ht0 : t_of_s 0 = 0 := intervalIntegral.integral_same
      rw [ht0] at hlt
      exact hlt
    let x : ℝ → Vec3 := fun t => X (s_of_t t)
    let p : ℝ → Vec3 := fun t =>
      let s := s_of_t t
      let pm := γ s * P.m * P.c * β s
      WithLp.toLp 2 ![pm * Real.cos (θ s), pm * Real.sin (θ s), 0]
    -- Unified smooth drive ratio r(s) = (γ'(s) + (2/3) r_q PhiHat(γ(s)) κ(s)^2) / calE
    let r_fn : ℝ → ℝ := fun s => (γ' s + (2 / 3 : ℝ) * P.r_q * PhiHat (γ s) * (κ s) ^ 2) / calE
    have hr_bounds : ∀ s, 0 ≤ r_fn s ∧ r_fn s ≤ 1 - e * β s := by
      intro s
      rcases le_or_gt s ℓ with hle | hgt
      · have hγs : γ s = γ_c := hγ_const s hle
        have hγ's : γ' s = 0 := hγ'_zero s hle
        dsimp only [r_fn]
        rw [hγ's, zero_add, hγs]
        have hG4 := P.γ_curv_pow_four_eq_calE hE₀.le hrδ_pos.le
        have hval : (2 / 3 : ℝ) * P.r_q * PhiHat γ_c * (κ s) ^ 2 / calE =
            (1 - e * β s) * (r_δ * κ s) ^ 2 := by
          have hβs : β s = Real.sqrt (1 - γ_c⁻¹ ^ 2) := by dsimp only [β]; rw [hγs]
          have hPhi_c' : PhiHat γ_c = (1 - e * β s) * (3 * calE * r_δ ^ 2 / (2 * P.r_q)) := by
            rw [hPhi_c, ← hβs]; dsimp only [G_r, calE]; rw [hG4]
          rw [hPhi_c']
          have hrq := P.r_q_pos.ne'
          field_simp [hrq, hcalE_pos.ne']
        rw [hval]
        obtain ⟨hκ0, hκ1⟩ := hκ_bounds s
        have hrκ_le1 : r_δ * κ s ≤ 1 := by
          have := mul_le_mul_of_nonneg_left hκ1 hrδ_pos.le
          rwa [mul_inv_cancel₀ hrδ_pos.ne'] at this
        have hsq_le1 : (r_δ * κ s) ^ 2 ≤ 1 := by
          have hnn := mul_nonneg hrδ_pos.le hκ0
          nlinarith
        have h1meβ : 0 ≤ 1 - e * β s := by
          have := mul_le_of_le_one_right he_nn (hβ_lt1 s).le; linarith
        exact ⟨mul_nonneg h1meβ (sq_nonneg _), mul_le_of_le_one_right h1meβ hsq_le1⟩
      · have hκs : κ s = 0 := hκ_zero s hgt.le
        dsimp only [r_fn]
        rw [hκs, sq, mul_zero, mul_zero, add_zero]
        dsimp only [γ']
        have hsimp : calE * (1 - e) * (1 - smoothStep ((s - ℓ) / ℓ)) / calE =
            (1 - e) * (1 - smoothStep ((s - ℓ) / ℓ)) := by field_simp [hcalE_pos.ne']
        rw [hsimp]
        obtain ⟨h0, h1⟩ := smoothStep_mem_Icc ((s - ℓ) / ℓ)
        have h1me : 0 ≤ 1 - e := by linarith
        have ha : (1 - e) * (1 - smoothStep ((s - ℓ) / ℓ)) ≤ 1 - e :=
          mul_le_of_le_one_right h1me (by linarith)
        have hb : 1 - e ≤ 1 - e * β s := by
          have := mul_le_of_le_one_right he_nn (hβ_lt1 s).le; linarith
        exact ⟨mul_nonneg h1me (by linarith), le_trans ha hb⟩
    -- Smooth tangential field E_par(s) = 2 r(s) E₀ / (1 + √(1 - 4 e β(s) r(s))) ∈ [0, E₀]
    let E_par : ℝ → ℝ := fun s =>
      (2 * r_fn s / (1 + Real.sqrt (1 - 4 * e * β s * r_fn s))) * E₀
    have hdisc_pos : ∀ s, 0 < 1 - 4 * e * β s * r_fn s := fun s => by
      obtain ⟨hr0, hr1⟩ := hr_bounds s
      have hβp := hβ_pos s
      have hβ1 := (hβ_lt1 s).le
      have hr_le1 : r_fn s ≤ 1 := by
        have : 0 ≤ e * β s := mul_nonneg he_nn hβp.le
        linarith
      have hβr : β s * r_fn s ≤ 1 :=
        le_trans (mul_le_of_le_one_right hβp.le hr_le1) hβ1
      have h1 : 4 * e * β s * r_fn s ≤ 4 * e := by
        have := mul_le_of_le_one_right (show 0 ≤ 4 * e by linarith) hβr
        linarith [show 4 * e * (β s * r_fn s) = 4 * e * β s * r_fn s by ring]
      linarith
    have hEpar_bounds : ∀ s, 0 ≤ E_par s ∧ E_par s ≤ E₀ := fun s => by
      obtain ⟨hr0, hr1⟩ := hr_bounds s
      set rt := Real.sqrt (1 - 4 * e * β s * r_fn s)
      have hrt_nn : 0 ≤ rt := Real.sqrt_nonneg _
      have hrt_sq : rt ^ 2 = 1 - 4 * e * β s * r_fn s := Real.sq_sqrt (hdisc_pos s).le
      have hden : 0 < 1 + rt := by linarith
      dsimp only [E_par]
      refine ⟨mul_nonneg (div_nonneg (by linarith) hden.le) hE₀.le, ?_⟩
      refine mul_le_of_le_one_left hE₀.le ?_
      rw [div_le_one hden]
      rcases le_or_gt (2 * r_fn s) 1 with hle | hgt
      · linarith
      · have hsq : (2 * r_fn s - 1) ^ 2 ≤ rt ^ 2 := by
          rw [hrt_sq]
          have hsub : r_fn s - 1 + e * β s ≤ 0 := by linarith
          have hmul : 4 * r_fn s * (r_fn s - 1 + e * β s) ≤ 0 :=
            mul_nonpos_of_nonneg_of_nonpos (by linarith) hsub
          linarith [show (2 * r_fn s - 1) ^ 2 - (1 - 4 * e * β s * r_fn s) =
            4 * r_fn s * (r_fn s - 1 + e * β s) by ring]
        have := le_of_sq_le_sq hsq hrt_nn
        linarith
    have hEpar_quad : ∀ s, E_par s / E₀ - e * β s * (E_par s / E₀) ^ 2 = r_fn s := fun s => by
      set rt := Real.sqrt (1 - 4 * e * β s * r_fn s)
      have hrt_sq : rt ^ 2 = 1 - 4 * e * β s * r_fn s := Real.sq_sqrt (hdisc_pos s).le
      have hden : 1 + rt ≠ 0 := by linarith [Real.sqrt_nonneg (1 - 4 * e * β s * r_fn s)]
      have hu : E_par s / E₀ = 2 * r_fn s / (1 + rt) := by
        dsimp only [E_par, rt]; rw [mul_div_cancel_right₀ _ hE₀.ne']
      rw [hu]
      field_simp [hden]
      linear_combination -r_fn s * hrt_sq
    let E : Vec3 → ℝ → Vec3 := fun _ t =>
      let s := s_of_t t
      WithLp.toLp 2 ![P.sgn_q * E_par s * Real.cos (θ s), P.sgn_q * E_par s * Real.sin (θ s), 0]
    let B : Vec3 → ℝ → Vec3 := fun _ t =>
      let s := s_of_t t
      (-(γ s * P.m * P.c * β s * κ s / P.q)) • eZ
    -- Smoothness of x, p and continuity of E, B
    have hvec_cinf : ∀ (f0 f1 f2 : ℝ → ℝ), ContDiff ℝ ∞ f0 → ContDiff ℝ ∞ f1 → ContDiff ℝ ∞ f2 →
        ContDiff ℝ ∞ (fun t => WithLp.toLp 2 ![f0 t, f1 t, f2 t] : ℝ → Vec3) := by
      intro f0 f1 f2 hf0 hf1 hf2
      refine (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).symm.toContinuousLinearEquiv.contDiff.comp ?_
      rw [contDiff_pi]; intro i; fin_cases i
      · exact hf0
      · exact hf1
      · exact hf2
    have hx_cinf : ContDiff ℝ ∞ x :=
      hvec_cinf _ _ _ (hX0_cinf.comp hs_cinf) (hX1_cinf.comp hs_cinf) contDiff_const
    have hpm_cinf : ContDiff ℝ ∞ (fun t => γ (s_of_t t) * P.m * P.c * β (s_of_t t)) :=
      (((hγ_cinf.comp hs_cinf).mul contDiff_const).mul contDiff_const).mul (hβ_cinf.comp hs_cinf)
    have hp_cinf : ContDiff ℝ ∞ p :=
      hvec_cinf _ _ _
        (hpm_cinf.mul (Real.contDiff_cos.comp (hθ_cinf.comp hs_cinf)))
        (hpm_cinf.mul (Real.contDiff_sin.comp (hθ_cinf.comp hs_cinf)))
        contDiff_const
    have hr_cont : Continuous r_fn := by
      have hPhi_cont : Continuous (fun s => PhiHat (γ s)) :=
        (theorem_1_phiHat_bijection_proof.2.2.1.continuousOn).comp_continuous hγ_cinf.continuous
          fun s => (le_trans hγc_gt1.le (hγ_ge_c s))
      exact (hγ'_cinf.continuous.add ((continuous_const.mul hPhi_cont).mul (hκ_cinf.continuous.pow 2))).div_const calE
    have hEpar_cont : Continuous E_par :=
      ((continuous_const.mul hr_cont).div
        (continuous_const.add (Real.continuous_sqrt.comp
          (continuous_const.sub ((continuous_const.mul hβ_cinf.continuous).mul hr_cont))))
        fun s => (add_pos_of_pos_of_nonneg zero_lt_one (Real.sqrt_nonneg _)).ne').mul continuous_const
    have hE_cont : Continuous (fun t => E (x t) t) := by
      refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp ?_
      refine continuous_pi fun i => ?_
      fin_cases i
      · exact (continuous_const.mul (hEpar_cont.comp hs_cinf.continuous)).mul
          (Real.continuous_cos.comp (hθ_cinf.continuous.comp hs_cinf.continuous))
      · exact (continuous_const.mul (hEpar_cont.comp hs_cinf.continuous)).mul
          (Real.continuous_sin.comp (hθ_cinf.continuous.comp hs_cinf.continuous))
      · exact continuous_const
    have hB_cont : Continuous (fun t => B (x t) t) :=
      ((hpm_cinf.continuous.mul (hκ_cinf.continuous.comp hs_cinf.continuous)).div_const P.q).neg.smul continuous_const
    -- Kinematic identities along (x, p)
    have hγ_of_p : ∀ t, lorentzGamma P (p t) = γ (s_of_t t) := by
      intro t
      set s := s_of_t t
      have hγs_pos : 0 < γ s := by linarith [hγ_ge_c s]
      have hβs_sq : (β s) ^ 2 = 1 - (γ s)⁻¹ ^ 2 := by
        dsimp only [β]; refine Real.sq_sqrt ?_
        have hgt1 : 1 < γ s := lt_of_lt_of_le hγc_gt1 (hγ_ge_c s)
        have hinv : (γ s)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hgt1
        nlinarith [inv_pos.mpr hγs_pos]
      unfold lorentzGamma
      have hu2 : ‖uVec P (p t)‖ ^ 2 = (γ s) ^ 2 - 1 := by
        rw [norm_sq_vec3]
        simp only [uVec, p, PiLp.smul_apply, smul_eq_mul,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        have hsc := Real.cos_sq_add_sin_sq (θ s)
        have h1 : (1 / (P.m * P.c) * (γ s * P.m * P.c * β s * Real.cos (θ s))) ^ 2 +
            (1 / (P.m * P.c) * (γ s * P.m * P.c * β s * Real.sin (θ s))) ^ 2 +
            (1 / (P.m * P.c) * 0) ^ 2 =
            (γ s * β s) ^ 2 * (Real.cos (θ s) ^ 2 + Real.sin (θ s) ^ 2) := by
          field_simp [P.hm.ne', P.hc.ne']; ring
        rw [h1, hsc, mul_one, mul_pow, hβs_sq]
        field_simp [hγs_pos.ne']
      rw [hu2, add_sub_cancel, Real.sqrt_sq hγs_pos.le]
    have hv_of_p : ∀ t, vVec P (p t) =
        WithLp.toLp 2 ![P.c * β (s_of_t t) * Real.cos (θ (s_of_t t)),
          P.c * β (s_of_t t) * Real.sin (θ (s_of_t t)), 0] := by
      intro t; ext i; unfold vVec; rw [hγ_of_p t]
      fin_cases i <;> simp [p] <;> field_simp [(show γ (s_of_t t) ≠ 0 by linarith [hγ_ge_c (s_of_t t)]), P.hm.ne']
    have hβ_of_p : ∀ t, betaVec P (p t) =
        WithLp.toLp 2 ![β (s_of_t t) * Real.cos (θ (s_of_t t)),
          β (s_of_t t) * Real.sin (θ (s_of_t t)), 0] := by
      intro t; ext i; unfold betaVec; rw [hv_of_p t]
      fin_cases i <;> simp <;> field_simp [P.hc.ne']
    -- Check Model 1 derivatives
    have hvec_deriv : ∀ (f0 f1 f2 : ℝ → ℝ) (v0 v1 v2 t : ℝ),
        HasDerivAt f0 v0 t → HasDerivAt f1 v1 t → HasDerivAt f2 v2 t →
        HasDerivAt (fun τ => WithLp.toLp 2 ![f0 τ, f1 τ, f2 τ] : ℝ → Vec3)
          (WithLp.toLp 2 ![v0, v1, v2]) t := by
      intro f0 f1 f2 v0 v1 v2 t hf0 hf1 hf2
      have hpi : HasDerivAt (fun τ => ![f0 τ, f1 τ, f2 τ]) ![v0, v1, v2] t := by
        rw [hasDerivAt_pi]; intro i; fin_cases i
        · exact hf0
        · exact hf1
        · exact hf2
      exact (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).symm.toContinuousLinearEquiv.hasFDerivAt.comp_hasDerivAt t hpi
    have hx_deriv : ∀ t, HasDerivAt x (vVec P (p t)) t := by
      intro t
      rw [hv_of_p t]
      have h0 := (hX0_deriv (s_of_t t)).comp t (hs_deriv' t)
      have h1 := (hX1_deriv (s_of_t t)).comp t (hs_deriv' t)
      refine hvec_deriv _ _ _ _ _ _ t (h0.congr_deriv (by ring)) (h1.congr_deriv (by ring)) (hasDerivAt_const t (0 : ℝ))
    have hp_deriv : ∀ t, HasDerivAt p
        (P.q • (E (x t) t + cross3 (vVec P (p t)) (B (x t) t)) -
          (P_rad P (E (x t) t) (B (x t) t) (p t) / P.c ^ 2) • vVec P (p t)) t := by
      intro t
      set s := s_of_t t
      have hγs_pos : 0 < γ s := by linarith [hγ_ge_c s]
      have hβs_pos : 0 < β s := hβ_pos s
      have hβs_sq : (β s) ^ 2 = 1 - (γ s)⁻¹ ^ 2 := by
        dsimp only [β]; refine Real.sq_sqrt ?_
        have hgt1 : 1 < γ s := lt_of_lt_of_le hγc_gt1 (hγ_ge_c s)
        have hinv : (γ s)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hgt1
        nlinarith [inv_pos.mpr hγs_pos]
      -- Derivative of pm(s) = γ(s) * m * c * β(s) = m * c * √(γ(s)^2 - 1) w.r.t. s:
      -- d(pm)/ds = m * c * γ(s) * γ'(s) / √(γ(s)^2 - 1) = m * c * γ'(s) / β(s)
      have hpm_eq : ∀ σ, γ σ * P.m * P.c * β σ = P.m * P.c * Real.sqrt ((γ σ) ^ 2 - 1) := by
        intro σ
        have hγσ : 0 < γ σ := by linarith [hγ_ge_c σ]
        have h1 : (γ σ) ^ 2 - 1 = (γ σ) ^ 2 * (1 - (γ σ)⁻¹ ^ 2) := by
          field_simp [hγσ.ne']
        rw [h1, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hγσ.le]
        dsimp only [β]; ring
      have hpm_s_deriv : HasDerivAt (fun σ => γ σ * P.m * P.c * β σ) (P.m * P.c * γ' s / β s) s := by
        have hfun : (fun σ => γ σ * P.m * P.c * β σ) =
            (fun σ => P.m * P.c * Real.sqrt ((γ σ) ^ 2 - 1)) := funext hpm_eq
        rw [hfun]
        have hgt1 : 1 < γ s := lt_of_lt_of_le hγc_gt1 (hγ_ge_c s)
        have hpos : (γ s) ^ 2 - 1 ≠ 0 := by nlinarith
        have hsq := (((hγ_deriv s).pow 2).sub_const 1).sqrt hpos |>.const_mul (P.m * P.c)
        refine hsq.congr_deriv ?_
        simp only [Pi.pow_apply, Nat.cast_ofNat, Nat.reduceSub, pow_one]
        have hrt : Real.sqrt ((γ s) ^ 2 - 1) = γ s * β s :=
          mul_left_cancel₀ (mul_ne_zero P.hm.ne' P.hc.ne') (by
            have h1 := hpm_eq s; linarith)
        rw [hrt]
        field_simp [hγs_pos.ne', hβs_pos.ne']
      have hpm_t_deriv : HasDerivAt (fun τ => γ (s_of_t τ) * P.m * P.c * β (s_of_t τ))
          (P.m * P.c ^ 2 * γ' s) t := by
        refine (hpm_s_deriv.comp t (hs_deriv' t)).congr_deriv ?_
        change P.m * P.c * γ' s / β s * (P.c * β s) = P.m * P.c ^ 2 * γ' s
        field_simp [hβs_pos.ne']
      have hθ_t_deriv : HasDerivAt (fun τ => θ (s_of_t τ)) (P.c * β s * κ s) t :=
        ((hθ_deriv s).comp t (hs_deriv' t)).congr_deriv (by ring)
      have hd0 := hpm_t_deriv.mul ((Real.hasDerivAt_cos (θ s)).comp t hθ_t_deriv)
      have hd1 := hpm_t_deriv.mul ((Real.hasDerivAt_sin (θ s)).comp t hθ_t_deriv)
      have hdp := hvec_deriv _ _ _ _ _ _ t hd0 hd1 (hasDerivAt_const t (0 : ℝ))
      -- Compute tangential force balance: |q| * E_par s - P_rad * β s / c = m * c^2 * γ' s
      set Bz := -(γ s * P.m * P.c * β s * κ s / P.q)
      have htang : |P.q| * E_par s - P_rad P (E (x t) t) (B (x t) t) (p t) / P.c ^ 2 * (P.c * β s) =
          P.m * P.c ^ 2 * γ' s := by
        have hEβ : inner ℝ (E (x t) t) (betaVec P (p t)) = P.sgn_q * E_par s * β s := by
          rw [inner_vec3, hβ_of_p t]
          simp only [E, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
          have hsc := Real.cos_sq_add_sin_sq (θ s)
          calc P.sgn_q * E_par s * Real.cos (θ s) * (β s * Real.cos (θ s)) +
                P.sgn_q * E_par s * Real.sin (θ s) * (β s * Real.sin (θ s)) + 0 * 0
              = P.sgn_q * E_par s * β s * (Real.cos (θ s) ^ 2 + Real.sin (θ s) ^ 2) := by ring
            _ = P.sgn_q * E_par s * β s := by rw [hsc, mul_one]
        have hcross : cross3 (betaVec P (p t)) (P.c • B (x t) t) =
            WithLp.toLp 2 ![P.c * β s * Bz * Real.sin (θ s), -(P.c * β s * Bz * Real.cos (θ s)), 0] := by
          ext i; rw [hβ_of_p t]; fin_cases i <;> simp [cross3, B, eZ, Bz, s] <;> ring
        have hw : wEffSq P (E (x t) t) (B (x t) t) (p t) =
            (E_par s) ^ 2 / (γ s) ^ 2 + (P.c * β s * Bz) ^ 2 := by
          unfold wEffSq lorentzField
          rw [hcross, hEβ, norm_sq_vec3]
          simp only [E, PiLp.add_apply, Matrix.cons_val_zero,
            Matrix.cons_val_one, Matrix.cons_val]
          have hsc := Real.cos_sq_add_sin_sq (θ s)
          have hsqq := P.sgn_q_sq
          have h1 : (P.sgn_q * E_par s * Real.cos (θ s) + P.c * β s * Bz * Real.sin (θ s)) ^ 2 +
              (P.sgn_q * E_par s * Real.sin (θ s) + -(P.c * β s * Bz * Real.cos (θ s))) ^ 2 +
              (0 + 0) ^ 2 =
              (P.sgn_q ^ 2 * (E_par s) ^ 2 + (P.c * β s * Bz) ^ 2) *
                (Real.cos (θ s) ^ 2 + Real.sin (θ s) ^ 2) := by ring
          rw [h1, hsc, mul_one, hsqq, one_mul]
          have h2 : (P.sgn_q * E_par s * β s) ^ 2 = (E_par s) ^ 2 * (β s) ^ 2 := by
            rw [mul_pow, mul_pow, hsqq, one_mul]
          rw [h2, hβs_sq]; field_simp [hγs_pos.ne']; ring
        have hPhi_alg : PhiHat (γ s) = (γ s) ^ 4 * (β s) ^ 5 := by
          have h := PhiHat_eq_gamma_pow_four_mul_beta_pow_five P (p t)
          rw [hγ_of_p t] at h
          have hbm : betaMag P (p t) = β s := by
            unfold betaMag
            have hsq : ‖betaVec P (p t)‖ ^ 2 = (β s) ^ 2 := by
              rw [hβ_of_p t, norm_sq_vec3]
              simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
              have hsc := Real.cos_sq_add_sin_sq (θ s)
              calc (β s * Real.cos (θ s)) ^ 2 + (β s * Real.sin (θ s)) ^ 2 + 0 ^ 2
                  = (β s) ^ 2 * (Real.cos (θ s) ^ 2 + Real.sin (θ s) ^ 2) := by ring
                _ = (β s) ^ 2 := by rw [hsc, mul_one]
            exact (sq_eq_sq₀ (norm_nonneg _) hβs_pos.le).mp hsq
          rw [hbm] at h; exact h
        unfold P_rad
        rw [hγ_of_p t, hw]
        have hq := hEpar_quad s
        have hτ := P.τ₀_eq_two_thirds_r_q_div_c
        have hqsq : |P.q| ^ 2 = P.q ^ 2 := sq_abs P.q
        have hstep : |P.q| * E_par s -
            P.τ₀ * (P.q ^ 2 / P.m) * (γ s) ^ 2 *
              ((E_par s) ^ 2 / (γ s) ^ 2 + (P.c * β s * Bz) ^ 2) / P.c ^ 2 * (P.c * β s) =
            P.m * P.c ^ 2 * (calE * (E_par s / E₀ - e * β s * (E_par s / E₀) ^ 2) -
              (2 / 3 : ℝ) * P.r_q * PhiHat (γ s) * (κ s) ^ 2) := by
          dsimp only [calE, e, Bz]; unfold eps_E
          rw [hPhi_alg, hτ]
          have hm := P.hm.ne'; have hc := P.hc.ne'; have hqn := P.hq; have hqa := P.q_abs_pos.ne'
          field_simp [hm, hc, hqn, hqa, hE₀.ne', hγs_pos.ne']
          rw [← hqsq]; ring
        rw [hstep, hq]
        dsimp only [r_fn]
        field_simp [hcalE_pos.ne']; ring
      have hqsgn : P.q * P.sgn_q = |P.q| := by
        unfold PhysParams.sgn_q
        rw [mul_div_assoc', ← sq, ← sq_abs, sq, mul_div_cancel_right₀ _ P.q_abs_pos.ne']
      refine hdp.congr_deriv ?_
      set Pr := P_rad P (E (x t) t) (B (x t) t) (p t)
      ext i; rw [hv_of_p t]
      fin_cases i
      · simp [cross3, B, eZ, E]
        have hB : P.q * (P.c * β s * Bz) = -(γ s * P.m * P.c * β s * (P.c * β s * κ s)) := by
          dsimp only [Bz]; field_simp [P.hq]
        linear_combination -Real.cos (θ s) * htang - Real.sin (θ s) * hB -
          (E_par s * Real.cos (θ s)) * hqsgn
      · simp [cross3, B, eZ, E]
        have hB : P.q * (P.c * β s * Bz) = -(γ s * P.m * P.c * β s * (P.c * β s * κ s)) := by
          dsimp only [Bz]; field_simp [P.hq]
        linear_combination -Real.sin (θ s) * htang + Real.cos (θ s) * hB -
          (E_par s * Real.sin (θ s)) * hqsgn
      · simp [cross3, B, eZ, E]
    -- Verify ‖x t‖ < R for all t ∈ [0, t₁]
    have hx_in_ball : ∀ t ∈ Set.Icc 0 t₁, ‖x t‖ < R := by
      intro t ht
      have hs_mono : Monotone s_of_t :=
        monotone_of_deriv_nonneg (hs_cinf.differentiable (by simp)) fun τ => by
          rw [(hs_deriv' τ).deriv]; exact (mul_pos P.hc (hβ_pos _)).le
      have hs_mem : s_of_t t ∈ Set.Icc 0 S_tot :=
        ⟨by rw [← hs0]; exact hs_mono ht.1, by rw [← hs_left S_tot]; exact hs_mono ht.2⟩
      set s := s_of_t t
      -- Angle bound: for all σ ≥ 0, 0 ≤ θ σ ≤ ℓ / r_δ
      have hθ_bd : ∀ σ, 0 ≤ σ → 0 ≤ θ σ ∧ θ σ ≤ ℓ / r_δ := by
        intro σ hσ
        dsimp only [θ]
        refine ⟨intervalIntegral.integral_nonneg hσ fun u _ => (hκ_bounds u).1, ?_⟩
        rcases le_or_gt σ ℓ with hle | hgt
        · have hm := intervalIntegral.integral_mono_on hσ
            (hκ_cinf.continuous.intervalIntegrable 0 σ)
            (intervalIntegrable_const (μ := MeasureTheory.volume))
            fun u _ => (hκ_bounds u).2
          rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hm
          have : σ * r_δ⁻¹ ≤ ℓ * r_δ⁻¹ := mul_le_mul_of_nonneg_right hle (inv_nonneg.mpr hrδ_pos.le)
          linarith [show ℓ * r_δ⁻¹ = ℓ / r_δ by ring]
        · have hsplit : (∫ u in (0 : ℝ)..σ, κ u) = (∫ u in (0 : ℝ)..ℓ, κ u) + (∫ u in ℓ..σ, κ u) :=
            (intervalIntegral.integral_add_adjacent_intervals
              (hκ_cinf.continuous.intervalIntegrable 0 ℓ)
              (hκ_cinf.continuous.intervalIntegrable ℓ σ)).symm
          have htail : (∫ u in ℓ..σ, κ u) = 0 := by
            rw [intervalIntegral.integral_congr (μ := MeasureTheory.volume) (g := fun _ => (0 : ℝ))
              fun u hu => by rw [Set.uIcc_of_le hgt.le] at hu; exact hκ_zero u hu.1]
            exact intervalIntegral.integral_zero (μ := MeasureTheory.volume)
          have hm := intervalIntegral.integral_mono_on hℓ_pos.le
            (hκ_cinf.continuous.intervalIntegrable 0 ℓ)
            (intervalIntegrable_const (μ := MeasureTheory.volume))
            fun u _ => (hκ_bounds u).2
          rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hm
          linarith [show ℓ * r_δ⁻¹ = ℓ / r_δ by ring]
      -- Straight chord reference point X_ref(u) = (x_c + u, y_c - r_δ, 0) has ‖X_ref(u)‖ ≤ R_δ for u ∈ [0, L_str]
      have hchord_bd : ∀ u ∈ Set.Icc 0 L_str, (x_c + u) ^ 2 + (y_c - r_δ) ^ 2 ≤ R_δ ^ 2 :=
        fun u hu => chord_in_ball hρ_pos hρ_lt1 hRδ_pos hu.1 hu.2
      -- Compare X(s) to X_ref(max (s - ℓ) 0)
      set u_ref := max (s - ℓ) 0
      have hu_mem : u_ref ∈ Set.Icc 0 L_str :=
        ⟨le_max_right _ _, max_le (by linarith [hs_mem.2]) hLstr_pos.le⟩
      let X_ref : Vec3 := WithLp.toLp 2 ![x_c + u_ref, y_c - r_δ, 0]
      have hXref_norm : ‖X_ref‖ ≤ R_δ := by
        have hsq : ‖X_ref‖ ^ 2 ≤ R_δ ^ 2 := by
          rw [norm_sq_vec3]; simp only [X_ref, Matrix.cons_val_zero,
            Matrix.cons_val_one, Matrix.cons_val]
          linarith [hchord_bd u_ref hu_mem]
        exact le_of_sq_le_sq hsq hRδ_pos.le
      -- Estimate ‖X s - X_ref‖ ≤ ℓ + u_ref * (ℓ / r_δ) < δ * R
      have hdiff_le : ‖X s - X_ref‖ ≤ ℓ + u_ref * (ℓ / r_δ) := by
        have hnorm_step : ∀ σ, 0 ≤ σ →
            ‖(WithLp.toLp 2 ![Real.cos (θ σ) - 1, Real.sin (θ σ), 0] : Vec3)‖ ≤ ℓ / r_δ := by
          intro σ hσ
          obtain ⟨hθ0, hθ1⟩ := hθ_bd σ hσ
          have hsq : ‖(WithLp.toLp 2 ![Real.cos (θ σ) - 1, Real.sin (θ σ), 0] : Vec3)‖ ^ 2 ≤ (θ σ) ^ 2 := by
            rw [norm_sq_vec3]; simp only [Matrix.cons_val_zero,
              Matrix.cons_val_one, Matrix.cons_val]
            -- (cos θ - 1)^2 + sin^2 θ = 2 (1 - cos θ) = 4 sin^2(θ/2) ≤ θ^2
            have h2 := Real.abs_sin_le_abs (x := θ σ / 2)
            have hsq2 : (Real.sin (θ σ / 2)) ^ 2 ≤ (θ σ / 2) ^ 2 := sq_le_sq.mpr h2
            have htrig : (Real.cos (θ σ) - 1) ^ 2 + Real.sin (θ σ) ^ 2 =
                4 * Real.sin (θ σ / 2) ^ 2 := by
              have hsc := Real.cos_sq_add_sin_sq (θ σ)
              have hdbl : Real.cos (θ σ) = 1 - 2 * Real.sin (θ σ / 2) ^ 2 := by
                have := Real.cos_two_mul' (θ σ / 2)
                rw [show 2 * (θ σ / 2) = θ σ by ring] at this
                have hsc2 := Real.cos_sq_add_sin_sq (θ σ / 2)
                linarith
              linear_combination hsc + (-2) * hdbl
            have h4 : (θ σ / 2) ^ 2 = (θ σ) ^ 2 / 4 := by ring
            linarith [htrig, hsq2, h4]
          exact le_trans (le_of_sq_le_sq hsq hθ0) hθ1
        -- Split s ≤ ℓ vs s > ℓ
        rcases le_or_gt s ℓ with hle | hgt
        · have hu0 : u_ref = 0 := max_eq_right (by linarith)
          rw [hu0, zero_mul, add_zero]
          have hdiff_eq : X s - X_ref = ∫ σ in (0 : ℝ)..s,
              (WithLp.toLp 2 ![Real.cos (θ σ), Real.sin (θ σ), 0] : Vec3) := by
            -- Componentwise via FTC: X(s) - X(0) = ∫_0^s (cos θ, sin θ, 0)
            have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hs_mem.1
              (Continuous.continuousOn (by
                refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp ?_
                refine continuous_pi fun i => ?_
                fin_cases i
                · exact hX0_cinf.continuous
                · exact hX1_cinf.continuous
                · exact continuous_const))
              (fun σ _ => hvec_deriv _ _ _ _ _ _ σ (hX0_deriv σ) (hX1_deriv σ) (hasDerivAt_const σ (0 : ℝ)))
              (Continuous.intervalIntegrable (by
                refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp ?_
                refine continuous_pi fun i => ?_
                fin_cases i
                · exact Real.continuous_cos.comp hθ_cinf.continuous
                · exact Real.continuous_sin.comp hθ_cinf.continuous
                · exact continuous_const) 0 s)
            have hX0_val : X 0 = X_ref := by
              ext i; fin_cases i <;> simp [X, X_ref, X0, X1, hu0]
            change (∫ y in (0 : ℝ)..s, (WithLp.toLp 2 ![Real.cos (θ y), Real.sin (θ y), 0] : Vec3)) =
              X s - X 0 at hftc
            rw [hX0_val] at hftc; exact hftc.symm
          rw [hdiff_eq]
          refine le_trans (intervalIntegral.norm_integral_le_of_norm_le_const (C := 1) fun σ _ => ?_) ?_
          · have hsq : ‖(WithLp.toLp 2 ![Real.cos (θ σ), Real.sin (θ σ), 0] : Vec3)‖ ^ 2 = 1 := by
              rw [norm_sq_vec3]; simp only [Matrix.cons_val_zero,
                Matrix.cons_val_one, Matrix.cons_val]
              have hsc := Real.cos_sq_add_sin_sq (θ σ); linarith
            exact ((sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by simpa using hsq)).le
          · rw [sub_zero, abs_of_nonneg hs_mem.1, one_mul]; exact hle
        · have hu_eq : u_ref = s - ℓ := max_eq_left (by linarith)
          have hftc1 := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hℓ_pos.le
            (Continuous.continuousOn (by
              refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp ?_
              refine continuous_pi fun i => ?_
              fin_cases i
              · exact hX0_cinf.continuous
              · exact hX1_cinf.continuous
              · exact continuous_const))
            (fun σ _ => hvec_deriv _ _ _ _ _ _ σ (hX0_deriv σ) (hX1_deriv σ) (hasDerivAt_const σ (0 : ℝ)))
            (Continuous.intervalIntegrable (by
              refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp ?_
              refine continuous_pi fun i => ?_
              fin_cases i
              · exact Real.continuous_cos.comp hθ_cinf.continuous
              · exact Real.continuous_sin.comp hθ_cinf.continuous
              · exact continuous_const) 0 ℓ)
          let G_fn : ℝ → Vec3 := fun σ => WithLp.toLp 2 ![X0 σ - (x_c + (σ - ℓ)), X1 σ - (y_c - r_δ), 0]
          have hftc2 := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hgt.le
            (Continuous.continuousOn (by
              refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp ?_
              refine continuous_pi fun i => ?_
              fin_cases i
              · exact hX0_cinf.continuous.sub (continuous_const.add (continuous_id.sub continuous_const))
              · exact hX1_cinf.continuous.sub continuous_const
              · exact continuous_const))
            (fun σ _ => hvec_deriv _ _ _ _ _ _ σ
              ((hX0_deriv σ).sub (((hasDerivAt_id σ).sub_const ℓ).const_add x_c))
              ((hX1_deriv σ).sub_const (y_c - r_δ))
              (hasDerivAt_const σ (0 : ℝ)))
            (Continuous.intervalIntegrable (by
              refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp ?_
              refine continuous_pi fun i => ?_
              fin_cases i
              · exact (Real.continuous_cos.comp hθ_cinf.continuous).sub continuous_const
              · exact Real.continuous_sin.comp hθ_cinf.continuous
              · exact continuous_const) ℓ s)
          have hG_s : G_fn s = X s - X_ref := by
            ext i; fin_cases i <;> simp [G_fn, X, X_ref, hu_eq]
          have hG_ℓ : G_fn ℓ = X ℓ - X 0 := by
            ext i; fin_cases i <;> simp [G_fn, X, X0, X1]
          have hdecomp : X s - X_ref = (X ℓ - X 0) + (G_fn s - G_fn ℓ) := by
            rw [hG_s, hG_ℓ]; abel
          change (∫ y in (0 : ℝ)..ℓ, (WithLp.toLp 2 ![Real.cos (θ y), Real.sin (θ y), 0] : Vec3)) =
            X ℓ - X 0 at hftc1
          change (∫ y in ℓ..s, (WithLp.toLp 2 ![Real.cos (θ y) - 1, Real.sin (θ y), 0] : Vec3)) =
            G_fn s - G_fn ℓ at hftc2
          rw [hdecomp, ← hftc1, ← hftc2]
          have hb1 : ‖∫ σ in (0 : ℝ)..ℓ, (WithLp.toLp 2 ![Real.cos (θ σ), Real.sin (θ σ), 0] : Vec3)‖ ≤
              1 * |ℓ - 0| :=
            intervalIntegral.norm_integral_le_of_norm_le_const (C := 1) fun σ _ => by
              have hsq : ‖(WithLp.toLp 2 ![Real.cos (θ σ), Real.sin (θ σ), 0] : Vec3)‖ ^ 2 = 1 := by
                rw [norm_sq_vec3]; simp only [Matrix.cons_val_zero,
                  Matrix.cons_val_one, Matrix.cons_val]
                have hsc := Real.cos_sq_add_sin_sq (θ σ); linarith
              exact ((sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by simpa using hsq)).le
          have hb2 : ‖∫ σ in ℓ..s, (WithLp.toLp 2 ![Real.cos (θ σ) - 1, Real.sin (θ σ), 0] : Vec3)‖ ≤
              (ℓ / r_δ) * |s - ℓ| :=
            intervalIntegral.norm_integral_le_of_norm_le_const (C := ℓ / r_δ) fun σ hσ => by
              have hσ0 : 0 ≤ σ := by
                rw [Set.uIoc_of_le hgt.le] at hσ; linarith [hσ.1]
              exact hnorm_step σ hσ0
          rw [sub_zero, abs_of_pos hℓ_pos, one_mul] at hb1
          rw [abs_of_nonneg (by linarith)] at hb2
          calc ‖(∫ σ in (0 : ℝ)..ℓ, (WithLp.toLp 2 ![Real.cos (θ σ), Real.sin (θ σ), 0] : Vec3)) +
                  (∫ σ in ℓ..s, (WithLp.toLp 2 ![Real.cos (θ σ) - 1, Real.sin (θ σ), 0] : Vec3))‖
              ≤ ‖∫ σ in (0 : ℝ)..ℓ, (WithLp.toLp 2 ![Real.cos (θ σ), Real.sin (θ σ), 0] : Vec3)‖ +
                ‖∫ σ in ℓ..s, (WithLp.toLp 2 ![Real.cos (θ σ) - 1, Real.sin (θ σ), 0] : Vec3)‖ :=
                norm_add_le _ _
            _ ≤ ℓ + ℓ / r_δ * (s - ℓ) := add_le_add hb1 hb2
            _ = ℓ + u_ref * (ℓ / r_δ) := by rw [hu_eq]; ring
      have hℓ_bd : ℓ + u_ref * (ℓ / r_δ) < δ * R := by
        have h1 : ℓ ≤ δ * r_δ * R / (4 * (R + r_δ)) := min_le_left _ _
        have hL_le : L_str ≤ 2 * R := by
          dsimp only [L_str, R_δ]
          have hrt : Real.sqrt (1 - ρ) ≤ 1 := by rw [Real.sqrt_le_one]; linarith
          have h1md : (1 - δ) * R ≤ R := mul_le_of_le_one_left hR.le (by linarith)
          calc 2 * Real.sqrt (1 - ρ) * ((1 - δ) * R)
              ≤ 2 * 1 * R := mul_le_mul (by linarith) h1md hRδ_pos.le (by norm_num)
            _ = 2 * R := by ring
        have hu_le : u_ref ≤ 2 * R := le_trans hu_mem.2 hL_le
        have hstep : ℓ + u_ref * (ℓ / r_δ) ≤ ℓ * (1 + 2 * R / r_δ) := by
          have : u_ref * (ℓ / r_δ) ≤ (2 * R) * (ℓ / r_δ) :=
            mul_le_mul_of_nonneg_right hu_le (div_nonneg hℓ_pos.le hrδ_pos.le)
          linarith [show ℓ * (1 + 2 * R / r_δ) = ℓ + 2 * R * (ℓ / r_δ) by ring]
        have h2 : ℓ * (1 + 2 * R / r_δ) ≤ (δ * r_δ * R / (4 * (R + r_δ))) * (1 + 2 * R / r_δ) :=
          mul_le_mul_of_nonneg_right h1 (add_nonneg zero_le_one (div_nonneg (by linarith) hrδ_pos.le))
        have h3 : (δ * r_δ * R / (4 * (R + r_δ))) * (1 + 2 * R / r_δ) < δ * R := by
          have hden : 0 < 4 * (R + r_δ) := mul_pos (by norm_num) (add_pos hR hrδ_pos)
          have heq : (δ * r_δ * R / (4 * (R + r_δ))) * (1 + 2 * R / r_δ) =
              δ * R * ((r_δ + 2 * R) / (4 * (R + r_δ))) := by
            have hstep : r_δ * (1 + 2 * R / r_δ) = r_δ + 2 * R := by
              rw [mul_add, mul_one, mul_div_cancel₀ _ hrδ_pos.ne']
            calc (δ * r_δ * R / (4 * (R + r_δ))) * (1 + 2 * R / r_δ)
                = δ * R * (r_δ * (1 + 2 * R / r_δ)) / (4 * (R + r_δ)) := by ring
              _ = δ * R * (r_δ + 2 * R) / (4 * (R + r_δ)) := by rw [hstep]
              _ = δ * R * ((r_δ + 2 * R) / (4 * (R + r_δ))) := by ring
          rw [heq]
          have hlt : (r_δ + 2 * R) / (4 * (R + r_δ)) < 1 := by
            rw [div_lt_one hden]; linarith
          exact (mul_lt_iff_lt_one_right (mul_pos hδ_pos hR)).mpr hlt
        linarith
      calc ‖X s‖ = ‖X_ref + (X s - X_ref)‖ := by abel_nf
        _ ≤ ‖X_ref‖ + ‖X s - X_ref‖ := norm_add_le _ _
        _ < R_δ + δ * R := by linarith
        _ = R := by dsimp only [R_δ]; ring
    -- Lower bound γ(p t₁) = γ(S_tot) ≥ (Sη - ε) * G
    have hγ_final : (Sη - ε) * G ≤ lorentzGamma P (p t₁) := by
      rw [hγ_of_p t₁]
      have hs_t1 : s_of_t t₁ = S_tot := hs_left S_tot
      rw [hs_t1]
      -- Lower bound γ_c ≥ (1 - δ₀) * (1 - δ) * √ρ * G
      have hγc_ge : (1 - δ₀) * (1 - δ) * Real.sqrt ρ * G ≤ γ_c := by
        have hβc_le1 : Real.sqrt (1 - γ_c⁻¹ ^ 2) ≤ 1 := by
          rw [Real.sqrt_le_one]; linarith [sq_nonneg (γ_c⁻¹)]
        have h1 : (1 - δ₀) * G_r ^ 4 ≤ PhiHat γ_c := by
          rw [hPhi_c]
          have : e * Real.sqrt (1 - γ_c⁻¹ ^ 2) ≤ δ₀ :=
            le_trans (mul_le_of_le_one_right he_nn hβc_le1) heps.le
          exact mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg hGr_pos.le 4)
        have h2 : PhiHat γ_c ≤ γ_c ^ 4 := PhiHat_le_pow_four hγc_gt1.le
        have h3 : ((1 - δ₀) * (1 - δ) * Real.sqrt ρ * G) ^ 4 ≤ (1 - δ₀) * G_r ^ 4 := by
          conv_rhs => rw [hGr_eq, mul_pow]
          have hr_div : r_δ / R = ρ * (1 - δ) := by
            dsimp only [r_δ, R_δ]; field_simp [hR.ne']
          rw [hr_div, show (Real.sqrt (ρ * (1 - δ))) ^ 4 = ((Real.sqrt (ρ * (1 - δ))) ^ 2) ^ 2 by ring,
              Real.sq_sqrt (mul_nonneg hρ_pos.le (by linarith)),
              mul_pow, mul_pow, mul_pow,
              show (Real.sqrt ρ) ^ 4 = ((Real.sqrt ρ) ^ 2) ^ 2 by ring, Real.sq_sqrt hρ_pos.le]
          have ha : (1 - δ₀) ^ 4 ≤ 1 - δ₀ := by
            have h0 : 0 ≤ 1 - δ₀ := by linarith
            have h1 : 1 - δ₀ ≤ 1 := by linarith
            have hsq : (1 - δ₀) ^ 2 ≤ 1 := by
              calc (1 - δ₀) ^ 2 = (1 - δ₀) * (1 - δ₀) := sq _
                _ ≤ 1 * 1 := mul_le_mul h1 h1 h0 zero_le_one
                _ = 1 := one_mul 1
            have hcub : (1 - δ₀) ^ 3 ≤ 1 := by
              calc (1 - δ₀) ^ 3 = (1 - δ₀) ^ 2 * (1 - δ₀) := by ring
                _ ≤ 1 * 1 := mul_le_mul hsq h1 h0 zero_le_one
                _ = 1 := one_mul 1
            calc (1 - δ₀) ^ 4 = (1 - δ₀) ^ 3 * (1 - δ₀) := by ring
              _ ≤ 1 * (1 - δ₀) := mul_le_mul_of_nonneg_right hcub h0
              _ = 1 - δ₀ := one_mul _
          have hb : (1 - δ) ^ 4 ≤ (1 - δ) ^ 2 := by
            have h0 : 0 ≤ 1 - δ := by linarith
            have h1 : 1 - δ ≤ 1 := by linarith
            have hsq : (1 - δ) ^ 2 ≤ 1 := by
              calc (1 - δ) ^ 2 = (1 - δ) * (1 - δ) := sq _
                _ ≤ 1 * 1 := mul_le_mul h1 h1 h0 zero_le_one
                _ = 1 := one_mul 1
            calc (1 - δ) ^ 4 = (1 - δ) ^ 2 * (1 - δ) ^ 2 := by ring
              _ ≤ 1 * (1 - δ) ^ 2 := mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
              _ = (1 - δ) ^ 2 := one_mul _
          have hprod : (1 - δ₀) ^ 4 * (1 - δ) ^ 4 ≤ (1 - δ₀) * (1 - δ) ^ 2 :=
            mul_le_mul ha hb (pow_nonneg (by linarith) 4) (by linarith)
          have hfac : 0 ≤ ρ ^ 2 * G ^ 4 := mul_nonneg (sq_nonneg ρ) (pow_nonneg hG.le 4)
          have hmul := mul_le_mul_of_nonneg_right hprod hfac
          linarith [show (1 - δ₀) ^ 4 * (1 - δ) ^ 4 * (ρ ^ 2 * G ^ 4) =
              (1 - δ₀) ^ 4 * (1 - δ) ^ 4 * ρ ^ 2 * G ^ 4 by ring,
            show (1 - δ₀) * (1 - δ) ^ 2 * (ρ ^ 2 * G ^ 4) =
              (1 - δ₀) * ((ρ * (1 - δ)) ^ 2 * G ^ 4) by ring]
        exact le_of_pow_le_pow_left₀ (by norm_num) (by linarith) (le_trans h3 (le_trans h1 h2))
      -- Lower bound ∫_0^{S_tot} γ' ≥ calE * (1 - e) * (L_str - ℓ)
      have hint_ge : calE * (1 - e) * (L_str - ℓ) ≤ ∫ σ in (0 : ℝ)..S_tot, γ' σ := by
        have h2ℓ_le : 2 * ℓ ≤ S_tot := by
          have hℓr : ℓ ≤ δ * L_str / 2 := min_le_right _ _
          have hδL : δ * L_str ≤ L_str := mul_le_of_le_one_left hLstr_pos.le (by linarith)
          dsimp only [S_tot]; linarith
        have hsplit : (∫ σ in (0 : ℝ)..S_tot, γ' σ) =
            (∫ σ in (0 : ℝ)..(2 * ℓ), γ' σ) + (∫ σ in (2 * ℓ)..S_tot, γ' σ) :=
          (intervalIntegral.integral_add_adjacent_intervals
            (hγ'_cinf.continuous.intervalIntegrable 0 (2 * ℓ))
            (hγ'_cinf.continuous.intervalIntegrable (2 * ℓ) S_tot)).symm
        have h1_nn : 0 ≤ ∫ σ in (0 : ℝ)..(2 * ℓ), γ' σ :=
          intervalIntegral.integral_nonneg (by linarith) fun σ _ => hγ'_nn σ
        have h2_eq : (∫ σ in (2 * ℓ)..S_tot, γ' σ) = calE * (1 - e) * (L_str - ℓ) := by
          have hcongr : (∫ σ in (2 * ℓ)..S_tot, γ' σ) = ∫ _ in (2 * ℓ)..S_tot, calE * (1 - e) :=
            intervalIntegral.integral_congr (μ := MeasureTheory.volume) fun σ hσ => by
              rw [Set.uIcc_of_le h2ℓ_le] at hσ; exact hγ'_top σ hσ.1
          rw [hcongr, intervalIntegral.integral_const, smul_eq_mul]
          dsimp only [S_tot]; ring
        linarith
      have hchord_ge : (1 - δ₀) * (1 - 2 * δ) * η * Real.sqrt (1 - ρ) * G ≤
          calE * (1 - e) * (L_str - ℓ) := by
        have hℓ_le : ℓ ≤ δ * L_str / 2 := min_le_right _ _
        have hL_sub : (1 - δ) * L_str ≤ L_str - ℓ := by
          have : 0 ≤ δ * L_str := mul_nonneg hδ_pos.le hLstr_pos.le
          linarith [show (1 - δ) * L_str = L_str - δ * L_str by ring]
        have hcalL : calE * L_str = (1 - δ) * η * Real.sqrt (1 - ρ) * G := by
          have h1 : calE * (2 * R) = D := by dsimp only [calE, D]; unfold Delta_lin; ring
          calc calE * L_str = (calE * (2 * R)) * (1 - δ) * Real.sqrt (1 - ρ) := by
                dsimp only [L_str, R_δ]; ring
            _ = (1 - δ) * η * Real.sqrt (1 - ρ) * G := by rw [h1, hD_eq]; ring
        have h1m2 : 1 - 2 * δ ≤ (1 - δ) ^ 2 := by linarith [sq_nonneg δ, show (1 - δ) ^ 2 = 1 - 2 * δ + δ ^ 2 by ring]
        have h1 : (1 - δ₀) * ((1 - δ) * (calE * L_str)) ≤ calE * (1 - e) * (L_str - ℓ) := by
          have hcal_nn : 0 ≤ calE := hcalE_pos.le
          have h1me_ge : 1 - δ₀ ≤ 1 - e := by linarith
          have ha : calE * (1 - δ₀) ≤ calE * (1 - e) := mul_le_mul_of_nonneg_left h1me_ge hcal_nn
          have hb : (calE * (1 - δ₀)) * ((1 - δ) * L_str) ≤ (calE * (1 - e)) * (L_str - ℓ) :=
            mul_le_mul ha hL_sub (mul_nonneg (by linarith) hLstr_pos.le) (mul_nonneg hcal_nn (by linarith))
          linarith [show (calE * (1 - δ₀)) * ((1 - δ) * L_str) =
              (1 - δ₀) * ((1 - δ) * (calE * L_str)) by ring]
        rw [hcalL] at h1
        have h2 : (1 - δ₀) * (1 - 2 * δ) * η * Real.sqrt (1 - ρ) * G ≤
            (1 - δ₀) * ((1 - δ) * ((1 - δ) * η * Real.sqrt (1 - ρ) * G)) := by
          have hfac : 0 ≤ (1 - δ₀) * (η * Real.sqrt (1 - ρ) * G) :=
            mul_nonneg (by linarith) (mul_nonneg (mul_nonneg hη.le (Real.sqrt_nonneg _)) hG.le)
          have hm := mul_le_mul_of_nonneg_right h1m2 hfac
          linarith [show (1 - 2 * δ) * ((1 - δ₀) * (η * Real.sqrt (1 - ρ) * G)) =
              (1 - δ₀) * (1 - 2 * δ) * η * Real.sqrt (1 - ρ) * G by ring,
            show (1 - δ) ^ 2 * ((1 - δ₀) * (η * Real.sqrt (1 - ρ) * G)) =
              (1 - δ₀) * ((1 - δ) * ((1 - δ) * η * Real.sqrt (1 - ρ) * G)) by ring]
        linarith
      -- Combine both bounds: γ(S_tot) ≥ (1 - δ₀) * (1 - 2 * δ) * Sη * G ≥ (Sη - ε) * G
      have hcomb : (1 - δ₀) * (1 - 2 * δ) * Sη * G ≤ γ S_tot := by
        dsimp only [γ]
        have h1 : (1 - δ₀) * (1 - 2 * δ) * Real.sqrt ρ * G ≤ (1 - δ₀) * (1 - δ) * Real.sqrt ρ * G := by
          have hfac : 0 ≤ (1 - δ₀) * Real.sqrt ρ * G :=
            mul_nonneg (mul_nonneg (by linarith) (Real.sqrt_nonneg _)) hG.le
          have hm := mul_le_mul_of_nonneg_right (show 1 - 2 * δ ≤ 1 - δ by linarith) hfac
          linarith [show (1 - 2 * δ) * ((1 - δ₀) * Real.sqrt ρ * G) =
              (1 - δ₀) * (1 - 2 * δ) * Real.sqrt ρ * G by ring,
            show (1 - δ) * ((1 - δ₀) * Real.sqrt ρ * G) =
              (1 - δ₀) * (1 - δ) * Real.sqrt ρ * G by ring]
        have hsum : (1 - δ₀) * (1 - 2 * δ) * Real.sqrt ρ * G +
            (1 - δ₀) * (1 - 2 * δ) * η * Real.sqrt (1 - ρ) * G =
            (1 - δ₀) * (1 - 2 * δ) * Sη * G := by
          rw [← hSη_id]; ring
        linarith
      have hmargin : Sη - ε ≤ (1 - δ₀) * (1 - 2 * δ) * Sη := by
        have h1 : (1 - δ₀) * (1 - 2 * δ) ≥ 1 - δ₀ - 2 * δ := by nlinarith
        have h2 : (δ₀ + 2 * δ) * Sη ≤ ε := by
          have h3 : δ₀ * Sη ≤ ε / 8 := by
            have := mul_le_mul_of_nonneg_right hδ₀_ε hSη_pos.le
            have : ε / (8 * Sη) * Sη = ε / 8 := by field_simp [hSη_pos.ne']
            linarith
          have h4 : δ * Sη ≤ ε / 8 := by
            have := mul_le_mul_of_nonneg_right hδ_ε hSη_pos.le
            have : ε / (8 * Sη) * Sη = ε / 8 := by field_simp [hSη_pos.ne']
            linarith
          linarith
        nlinarith
      nlinarith
    refine ⟨t₁, E, B, x, p, ht₁_pos,
      { ht := ht₁_pos.le
        hx_c2 := (hx_cinf.of_le (by simp)).contDiffOn
        hp_c1 := (hp_cinf.of_le (by simp)).contDiffOn
        hE_cont := hE_cont.continuousOn
        hB_cont := hB_cont.continuousOn
        hx_deriv := fun t _ => (hx_deriv t).hasDerivWithinAt
        hp_deriv := fun t _ => (hp_deriv t).hasDerivWithinAt },
      hx_cinf, hp_cinf, hx_in_ball, ?_, hγ_final⟩
    intro t _
    dsimp only [E]
    have hsq : ‖(WithLp.toLp 2 ![P.sgn_q * E_par (s_of_t t) * Real.cos (θ (s_of_t t)),
        P.sgn_q * E_par (s_of_t t) * Real.sin (θ (s_of_t t)), 0] : Vec3)‖ ^ 2 =
        (E_par (s_of_t t)) ^ 2 := by
      rw [norm_sq_vec3]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      have hsc := Real.cos_sq_add_sin_sq (θ (s_of_t t))
      have hsqq := P.sgn_q_sq
      calc (P.sgn_q * E_par (s_of_t t) * Real.cos (θ (s_of_t t))) ^ 2 +
            (P.sgn_q * E_par (s_of_t t) * Real.sin (θ (s_of_t t))) ^ 2 + 0 ^ 2
          = P.sgn_q ^ 2 * (E_par (s_of_t t)) ^ 2 *
              (Real.cos (θ (s_of_t t)) ^ 2 + Real.sin (θ (s_of_t t)) ^ 2) := by ring
        _ = (E_par (s_of_t t)) ^ 2 := by rw [hsqq, hsc]; ring
    have hnorm : ‖(WithLp.toLp 2 ![P.sgn_q * E_par (s_of_t t) * Real.cos (θ (s_of_t t)),
        P.sgn_q * E_par (s_of_t t) * Real.sin (θ (s_of_t t)), 0] : Vec3)‖ = E_par (s_of_t t) :=
      (sq_eq_sq₀ (norm_nonneg _) (hEpar_bounds (s_of_t t)).1).mp hsq
    rw [hnorm]; exact (hEpar_bounds (s_of_t t)).2

private lemma theorem_1a_sharp_part6 :
    ∃! u_star : ℝ, u_star ∈ Set.Ioo (0 : ℝ) 1 ∧
      u_star ^ 2 * (1 + u_star) ^ 3 = 64 * (1 - u_star) ^ 3 ∧
      (∀ η : ℝ, 0 < η → hillasU η / Real.sqrt (1 + η ^ 2) ≤ minimaxH u_star) ∧
      (∃ η_star : ℝ, 0 < η_star ∧
        hillasU η_star / Real.sqrt (1 + η_star ^ 2) = minimaxH u_star) ∧
      minimaxH u_star ≤ minimaxH (2 / 3) ∧
      minimaxH (2 / 3) < 1.668 := by
    let a : ℝ → ℝ := fun u => (1 - u ^ 2) ^ (-(1 : ℝ) / 4)
    let b : ℝ → ℝ := fun u => 2 / (1 + u)
    let g : ℝ → ℝ := fun u => (1 - u ^ 2) ^ (-(1 : ℝ) / 2) + 4 / (1 + u) ^ 2
    let gp : ℝ → ℝ := fun u => u * (1 - u ^ 2) ^ (-(3 : ℝ) / 2) - 8 / (1 + u) ^ 3
    -- Algebraic equivalence on (0, 1): gp u = 0 ↔ u^2 (1 + u)^3 = 64 (1 - u)^3
    have hgp_zero_iff : ∀ u ∈ Set.Ioo (0 : ℝ) 1,
        gp u = 0 ↔ u ^ 2 * (1 + u) ^ 3 = 64 * (1 - u) ^ 3 := by
      intro u hu
      have h1u : 0 < 1 - u ^ 2 := by nlinarith [hu.1, hu.2]
      have h1pu : 0 < 1 + u := by linarith [hu.1]
      have h1mu : 0 < 1 - u := by linarith [hu.2]
      have hrp_pos : 0 < (1 - u ^ 2) ^ ((3 : ℝ) / 2) := Real.rpow_pos_of_pos h1u _
      dsimp only [gp]
      rw [sub_eq_zero, show (-(3 : ℝ) / 2) = -((3 : ℝ) / 2) by ring, Real.rpow_neg h1u.le,
          ← div_eq_mul_inv, div_eq_div_iff hrp_pos.ne' (pow_ne_zero 3 h1pu.ne')]
      have hlhs_nn : 0 ≤ u * (1 + u) ^ 3 := mul_nonneg hu.1.le (pow_nonneg h1pu.le 3)
      have hrhs_nn : 0 ≤ 8 * (1 - u ^ 2) ^ ((3 : ℝ) / 2) := by positivity
      rw [← sq_eq_sq₀ hlhs_nn hrhs_nn, mul_pow, mul_pow,
          show ((1 - u ^ 2) ^ ((3 : ℝ) / 2)) ^ 2 = (1 - u ^ 2) ^ 3 by
            rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul h1u.le]; norm_num]
      have hfac : (1 - u ^ 2) ^ 3 = (1 - u) ^ 3 * (1 + u) ^ 3 := by ring
      rw [hfac]
      constructor
      · intro h
        have hpos3 : (1 + u) ^ 3 ≠ 0 := pow_ne_zero 3 h1pu.ne'
        have h1 : (u ^ 2 * (1 + u) ^ 3) * (1 + u) ^ 3 = (64 * (1 - u) ^ 3) * (1 + u) ^ 3 := by
          linarith [show (u ^ 2 * ((1 + u) ^ 3) ^ 2) = (u ^ 2 * (1 + u) ^ 3) * (1 + u) ^ 3 by ring,
            show 8 ^ 2 * ((1 - u) ^ 3 * (1 + u) ^ 3) = (64 * (1 - u) ^ 3) * (1 + u) ^ 3 by ring]
        exact mul_right_cancel₀ hpos3 h1
      · intro h
        have h1 : (u ^ 2 * (1 + u) ^ 3) * (1 + u) ^ 3 = (64 * (1 - u) ^ 3) * (1 + u) ^ 3 := by
          rw [h]
        linarith [show (u ^ 2 * ((1 + u) ^ 3) ^ 2) = (u ^ 2 * (1 + u) ^ 3) * (1 + u) ^ 3 by ring,
          show 8 ^ 2 * ((1 - u) ^ 3 * (1 + u) ^ 3) = (64 * (1 - u) ^ 3) * (1 + u) ^ 3 by ring]
    -- Strictly increasing polynomial P(u) = u^2 (1 + u)^3 - 64 (1 - u)^3 on (0, 1)
    let poly : ℝ → ℝ := fun u => u ^ 2 * (1 + u) ^ 3 - 64 * (1 - u) ^ 3
    have hpoly_mono : StrictMonoOn poly (Set.Ioo 0 1) := by
      intro x hx y hy hxy
      dsimp only [poly]
      have h1 : x ^ 2 * (1 + x) ^ 3 < y ^ 2 * (1 + y) ^ 3 := by
        have hx2 : x ^ 2 < y ^ 2 := by nlinarith [hx.1, hy.1]
        have hx3 : (1 + x) ^ 3 < (1 + y) ^ 3 := pow_lt_pow_left₀ (by linarith) (by linarith [hx.1]) (by norm_num)
        nlinarith [pow_pos (show 0 < 1 + x by linarith [hx.1]) 3, sq_pos_of_pos hy.1]
      have h2 : (1 - y) ^ 3 < (1 - x) ^ 3 :=
        pow_lt_pow_left₀ (by linarith) (by linarith [hy.2]) (by norm_num)
      linarith
    have hpoly_cont : Continuous poly := by fun_prop
    have hpoly_lo : poly (1 / 2) < 0 := by dsimp only [poly]; norm_num
    have hpoly_hi : 0 < poly (3 / 4) := by dsimp only [poly]; norm_num
    obtain ⟨u_star, ⟨hu_lo, hu_hi⟩, hpoly_zero⟩ :=
      intermediate_value_Icc (by norm_num : (1 / 2 : ℝ) ≤ 3 / 4) hpoly_cont.continuousOn
        ⟨hpoly_lo.le, hpoly_hi.le⟩
    have hu_mem : u_star ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
    have hu_eq : u_star ^ 2 * (1 + u_star) ^ 3 = 64 * (1 - u_star) ^ 3 := by
      dsimp only [poly] at hpoly_zero; linarith
    have hgp_eq : gp u_star = 0 := (hgp_zero_iff u_star hu_mem).mpr hu_eq
    -- Derivative of g(u) = (minimaxH u)^2 is gp(u) on (0, 1)
    have hg_deriv : ∀ u ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt g (gp u) u := by
      intro u hu
      have h1u : 0 < 1 - u ^ 2 := by nlinarith [hu.1, hu.2]
      have h1pu : 0 < 1 + u := by linarith [hu.1]
      have h1 : HasDerivAt (fun x : ℝ => (1 - x ^ 2) ^ (-(1 : ℝ) / 2))
          ((-(2 * u)) * (-(1 : ℝ) / 2) * (1 - u ^ 2) ^ (-(1 : ℝ) / 2 - 1)) u :=
        HasDerivAt.rpow_const (((hasDerivAt_pow 2 u).const_sub 1).congr_deriv (by simp)) (Or.inl h1u.ne')
      have h2 : HasDerivAt (fun x : ℝ => 4 / (1 + x) ^ 2) (-(8 / (1 + u) ^ 3)) u := by
        have hp : HasDerivAt (fun x : ℝ => (1 + x) ^ 2) (2 * (1 + u)) u := by
          have := ((hasDerivAt_id u).const_add 1).pow 2
          refine this.congr_deriv ?_; simp only [id_eq]; ring
        have hd := (hasDerivAt_const u (4 : ℝ)).div hp (pow_ne_zero 2 h1pu.ne')
        refine hd.congr_deriv ?_; field_simp [h1pu.ne']; ring
      refine (h1.add h2).congr_deriv ?_
      dsimp only [gp]
      rw [show -(1 : ℝ) / 2 - 1 = -(3 : ℝ) / 2 by norm_num]; ring
    -- Sign of gp on (0, 1): negative on (0, u_star), positive on (u_star, 1)
    have hgp_strictMono : StrictMonoOn gp (Set.Ioo 0 1) := by
      intro x hx y hy hxy
      dsimp only [gp]
      have h1x : 0 < 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
      have h1y : 0 < 1 - y ^ 2 := by nlinarith [hy.1, hy.2]
      have h1 : x * (1 - x ^ 2) ^ (-(3 : ℝ) / 2) < y * (1 - y ^ 2) ^ (-(3 : ℝ) / 2) := by
        have hsub : 1 - y ^ 2 < 1 - x ^ 2 := by nlinarith [hx.1, hy.1]
        have hrp : (1 - x ^ 2) ^ (-(3 : ℝ) / 2) < (1 - y ^ 2) ^ (-(3 : ℝ) / 2) := by
          rw [show (-(3 : ℝ) / 2) = -((3 : ℝ) / 2) by ring, Real.rpow_neg h1x.le, Real.rpow_neg h1y.le]
          exact inv_strictAnti₀ (Real.rpow_pos_of_pos h1y _)
            (Real.rpow_lt_rpow h1y.le hsub (by norm_num))
        have hpos : 0 < (1 - x ^ 2) ^ (-(3 : ℝ) / 2) := Real.rpow_pos_of_pos h1x _
        nlinarith [hx.1, hy.1]
      have h2 : 8 / (1 + y) ^ 3 < 8 / (1 + x) ^ 3 :=
        div_lt_div_of_pos_left (by norm_num) (pow_pos (by linarith [hx.1]) 3)
          (pow_lt_pow_left₀ (by linarith) (by linarith [hx.1]) (by norm_num))
      linarith
    have hg_min : ∀ u ∈ Set.Ioo (0 : ℝ) 1, g u_star ≤ g u := by
      intro u hu
      have hg_cont : ContinuousOn g (Set.Ioo 0 1) :=
        fun x hx => (hg_deriv x hx).continuousAt.continuousWithinAt
      rcases le_total u u_star with hle | hle
      · have hanti : AntitoneOn g (Set.Icc u u_star) :=
          antitoneOn_of_deriv_nonpos (convex_Icc u u_star)
            (hg_cont.mono (Set.Icc_subset_Ioo hu.1 hu_mem.2))
            (fun x hx => by
              rw [interior_Icc] at hx
              exact (hg_deriv x ⟨lt_trans hu.1 hx.1, lt_trans hx.2 hu_mem.2⟩).differentiableAt.differentiableWithinAt)
            (fun x hx => by
              rw [interior_Icc] at hx
              have hxIoo : x ∈ Set.Ioo 0 1 := ⟨lt_trans hu.1 hx.1, lt_trans hx.2 hu_mem.2⟩
              rw [(hg_deriv x hxIoo).deriv, ← hgp_eq]
              exact (hgp_strictMono hxIoo hu_mem hx.2).le)
        exact hanti ⟨le_rfl, hle⟩ ⟨hle, le_rfl⟩ hle
      · have hmono : MonotoneOn g (Set.Icc u_star u) :=
          monotoneOn_of_deriv_nonneg (convex_Icc u_star u)
            (hg_cont.mono (Set.Icc_subset_Ioo hu_mem.1 hu.2))
            (fun x hx => by
              rw [interior_Icc] at hx
              exact (hg_deriv x ⟨lt_trans hu_mem.1 hx.1, lt_trans hx.2 hu.2⟩).differentiableAt.differentiableWithinAt)
            (fun x hx => by
              rw [interior_Icc] at hx
              have hxIoo : x ∈ Set.Ioo 0 1 := ⟨lt_trans hu_mem.1 hx.1, lt_trans hx.2 hu.2⟩
              rw [(hg_deriv x hxIoo).deriv, ← hgp_eq]
              exact (hgp_strictMono hu_mem hxIoo hx.1).le)
        exact hmono ⟨le_rfl, hle⟩ ⟨hle, le_rfl⟩ hle
    -- Upper bound: ∀ η > 0, hillasU η / √(1 + η^2) ≤ minimaxH u_star
    have hupper : ∀ η : ℝ, 0 < η → hillasU η / Real.sqrt (1 + η ^ 2) ≤ minimaxH u_star := by
      intro η hη
      rw [hillasU_eq_u_inf η]
      have hbdd : BddBelow ((fun u : ℝ => a u + η * b u) '' Set.Ioo 0 1) := by
        refine ⟨0, ?_⟩; rintro _ ⟨u, hu, rfl⟩
        have h1u : 0 < 1 - u ^ 2 := by nlinarith [hu.1, hu.2]
        have h1pu : 0 < 1 + u := by linarith [hu.1]
        dsimp only [a, b]; positivity
      have hinf_le : sInf ((fun u : ℝ => a u + η * b u) '' Set.Ioo 0 1) ≤
          a u_star + η * b u_star := csInf_le hbdd ⟨u_star, hu_mem, rfl⟩
      have hcs : a u_star + η * b u_star ≤ Real.sqrt (1 + η ^ 2) * minimaxH u_star := by
        have hsq : (a u_star + η * b u_star) ^ 2 ≤ (1 + η ^ 2) * g u_star := by
          have ha2 : (a u_star) ^ 2 = (1 - u_star ^ 2) ^ (-(1 : ℝ) / 2) := by
            dsimp only [a]
            rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by nlinarith [hu_mem.1, hu_mem.2])]
            norm_num
          have hb2 : (b u_star) ^ 2 = 4 / (1 + u_star) ^ 2 := by
            dsimp only [b]; rw [div_pow]; norm_num
          dsimp only [g]; rw [← ha2, ← hb2]
          nlinarith [sq_nonneg (η * a u_star - b u_star)]
        have hrhs_sq : (Real.sqrt (1 + η ^ 2) * minimaxH u_star) ^ 2 = (1 + η ^ 2) * g u_star := by
          rw [mul_pow, Real.sq_sqrt (by positivity), minimaxH, Real.sq_sqrt]
          have h1u : 0 < 1 - u_star ^ 2 := by nlinarith [hu_mem.1, hu_mem.2]
          positivity
        exact le_of_sq_le_sq (by linarith) (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
      rw [div_le_iff₀ (Real.sqrt_pos.mpr (by positivity))]
      have hcomm : minimaxH u_star * Real.sqrt (1 + η ^ 2) = Real.sqrt (1 + η ^ 2) * minimaxH u_star :=
        mul_comm _ _
      exact le_trans hinf_le (by linarith)
    -- Attainment at η_star = b u_star / a u_star
    set η_star := b u_star / a u_star
    have ha_pos : ∀ u ∈ Set.Ioo (0 : ℝ) 1, 0 < a u := fun u hu =>
      Real.rpow_pos_of_pos (by nlinarith [hu.1, hu.2]) _
    have hb_pos : ∀ u ∈ Set.Ioo (0 : ℝ) 1, 0 < b u := fun u hu =>
      div_pos (by norm_num) (by linarith [hu.1])
    have hη_star_pos : 0 < η_star := div_pos (hb_pos u_star hu_mem) (ha_pos u_star hu_mem)
    have hattain : hillasU η_star / Real.sqrt (1 + η_star ^ 2) = minimaxH u_star := by
      refine le_antisymm (hupper η_star hη_star_pos) ?_
      rw [hillasU_eq_u_inf η_star, le_div_iff₀ (Real.sqrt_pos.mpr (by positivity))]
      -- Show ∀ u ∈ (0, 1), a u_star + η_star * b u_star ≤ a u + η_star * b u
      let ψ : ℝ → ℝ := fun u => a u + η_star * b u
      let ψ' : ℝ → ℝ := fun u => (1 / 2 : ℝ) * u * (1 - u ^ 2) ^ (-(5 : ℝ) / 4) -
        η_star * (2 / (1 + u) ^ 2)
      have hψ_deriv : ∀ u ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt ψ (ψ' u) u := by
        intro u hu
        have h1u : 0 < 1 - u ^ 2 := by nlinarith [hu.1, hu.2]
        have h1pu : 0 < 1 + u := by linarith [hu.1]
        have h1 : HasDerivAt a ((-(2 * u)) * (-(1 : ℝ) / 4) * (1 - u ^ 2) ^ (-(1 : ℝ) / 4 - 1)) u :=
          HasDerivAt.rpow_const (((hasDerivAt_pow 2 u).const_sub 1).congr_deriv (by simp)) (Or.inl h1u.ne')
        have h2 : HasDerivAt b (-(2 / (1 + u) ^ 2)) u := by
          have hd := (hasDerivAt_const u (2 : ℝ)).div ((hasDerivAt_id u).const_add 1) h1pu.ne'
          refine hd.congr_deriv ?_; simp only [id_eq]; field_simp [h1pu.ne']; ring
        refine (h1.add (h2.const_mul η_star)).congr_deriv ?_
        dsimp only [ψ']
        rw [show -(1 : ℝ) / 4 - 1 = -(5 : ℝ) / 4 by norm_num]; ring
      have hψ'_zero : ψ' u_star = 0 := by
        have h1u : 0 < 1 - u_star ^ 2 := by nlinarith [hu_mem.1, hu_mem.2]
        have ha_ne : a u_star ≠ 0 := (ha_pos u_star hu_mem).ne'
        have hmul : 2 * a u_star * ψ' u_star = gp u_star := by
          dsimp only [ψ', gp, η_star, a, b]
          have hpow : (1 - u_star ^ 2) ^ (-(1 : ℝ) / 4) * (1 - u_star ^ 2) ^ (-(5 : ℝ) / 4) =
              (1 - u_star ^ 2) ^ (-(3 : ℝ) / 2) := by
            rw [← Real.rpow_add h1u]; norm_num
          have h1pu_ne : (1 + u_star) ^ 3 ≠ 0 := pow_ne_zero 3 (by linarith [hu_mem.1])
          have hlhs : 2 * (1 - u_star ^ 2) ^ (-(1 : ℝ) / 4) *
              ((1 / 2 : ℝ) * u_star * (1 - u_star ^ 2) ^ (-(5 : ℝ) / 4) -
                2 / (1 + u_star) / (1 - u_star ^ 2) ^ (-(1 : ℝ) / 4) * (2 / (1 + u_star) ^ 2)) =
              u_star * ((1 - u_star ^ 2) ^ (-(1 : ℝ) / 4) * (1 - u_star ^ 2) ^ (-(5 : ℝ) / 4)) -
                8 / (1 + u_star) ^ 3 := by
            field_simp [ha_ne, h1pu_ne]; ring
          rw [hlhs, hpow]
        rw [hgp_eq] at hmul
        exact (mul_eq_zero.mp hmul).resolve_left (mul_ne_zero (by norm_num) ha_ne)
      have hψ'_mono : StrictMonoOn ψ' (Set.Ioo 0 1) := by
        intro x hx y hy hxy
        dsimp only [ψ']
        have h1x : 0 < 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
        have h1y : 0 < 1 - y ^ 2 := by nlinarith [hy.1, hy.2]
        have h1 : (1 / 2 : ℝ) * x * (1 - x ^ 2) ^ (-(5 : ℝ) / 4) <
            (1 / 2 : ℝ) * y * (1 - y ^ 2) ^ (-(5 : ℝ) / 4) := by
          have hsub : 1 - y ^ 2 < 1 - x ^ 2 := by nlinarith [hx.1, hy.1]
          have hrp : (1 - x ^ 2) ^ (-(5 : ℝ) / 4) < (1 - y ^ 2) ^ (-(5 : ℝ) / 4) := by
            rw [show (-(5 : ℝ) / 4) = -((5 : ℝ) / 4) by ring, Real.rpow_neg h1x.le, Real.rpow_neg h1y.le]
            exact inv_strictAnti₀ (Real.rpow_pos_of_pos h1y _)
              (Real.rpow_lt_rpow h1y.le hsub (by norm_num))
          have hpos : 0 < (1 - x ^ 2) ^ (-(5 : ℝ) / 4) := Real.rpow_pos_of_pos h1x _
          nlinarith [hx.1, hy.1]
        have h2 : η_star * (2 / (1 + y) ^ 2) < η_star * (2 / (1 + x) ^ 2) :=
          mul_lt_mul_of_pos_left
            (div_lt_div_of_pos_left (by norm_num) (pow_pos (by linarith [hx.1]) 2)
              (pow_lt_pow_left₀ (by linarith) (by linarith [hx.1]) (by norm_num)))
            hη_star_pos
        linarith
      have hψ_min : ∀ u ∈ Set.Ioo (0 : ℝ) 1, ψ u_star ≤ ψ u := by
        intro u hu
        have hψ_cont : ContinuousOn ψ (Set.Ioo 0 1) :=
          fun x hx => (hψ_deriv x hx).continuousAt.continuousWithinAt
        rcases le_total u u_star with hle | hle
        · have hanti : AntitoneOn ψ (Set.Icc u u_star) :=
            antitoneOn_of_deriv_nonpos (convex_Icc u u_star)
              (hψ_cont.mono (Set.Icc_subset_Ioo hu.1 hu_mem.2))
              (fun x hx => by
                rw [interior_Icc] at hx
                exact (hψ_deriv x ⟨lt_trans hu.1 hx.1, lt_trans hx.2 hu_mem.2⟩).differentiableAt.differentiableWithinAt)
              (fun x hx => by
                rw [interior_Icc] at hx
                have hxIoo : x ∈ Set.Ioo 0 1 := ⟨lt_trans hu.1 hx.1, lt_trans hx.2 hu_mem.2⟩
                rw [(hψ_deriv x hxIoo).deriv, ← hψ'_zero]
                exact (hψ'_mono hxIoo hu_mem hx.2).le)
          exact hanti ⟨le_rfl, hle⟩ ⟨hle, le_rfl⟩ hle
        · have hmono : MonotoneOn ψ (Set.Icc u_star u) :=
            monotoneOn_of_deriv_nonneg (convex_Icc u_star u)
              (hψ_cont.mono (Set.Icc_subset_Ioo hu_mem.1 hu.2))
              (fun x hx => by
                rw [interior_Icc] at hx
                exact (hψ_deriv x ⟨lt_trans hu_mem.1 hx.1, lt_trans hx.2 hu.2⟩).differentiableAt.differentiableWithinAt)
              (fun x hx => by
                rw [interior_Icc] at hx
                have hxIoo : x ∈ Set.Ioo 0 1 := ⟨lt_trans hu_mem.1 hx.1, lt_trans hx.2 hu.2⟩
                rw [(hψ_deriv x hxIoo).deriv, ← hψ'_zero]
                exact (hψ'_mono hu_mem hxIoo hx.1).le)
          exact hmono ⟨le_rfl, hle⟩ ⟨hle, le_rfl⟩ hle
      have hψ_val : ψ u_star = Real.sqrt (1 + η_star ^ 2) * minimaxH u_star := by
        have hsq : (ψ u_star) ^ 2 = (Real.sqrt (1 + η_star ^ 2) * minimaxH u_star) ^ 2 := by
          have hg_nn : 0 ≤ (1 - u_star ^ 2) ^ (-(1 : ℝ) / 2) + 4 / (1 + u_star) ^ 2 := by
            have h1u : 0 < 1 - u_star ^ 2 := by nlinarith [hu_mem.1, hu_mem.2]
            positivity
          rw [mul_pow, Real.sq_sqrt (by positivity), minimaxH, Real.sq_sqrt hg_nn]
          have ha2 : (a u_star) ^ 2 = (1 - u_star ^ 2) ^ (-(1 : ℝ) / 2) := by
            dsimp only [a]
            rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by nlinarith [hu_mem.1, hu_mem.2])]
            norm_num
          have hb2 : (b u_star) ^ 2 = 4 / (1 + u_star) ^ 2 := by
            dsimp only [b]; rw [div_pow]; norm_num
          dsimp only [ψ, η_star]
          rw [← ha2, ← hb2]
          field_simp [(ha_pos u_star hu_mem).ne']
        have hnn : 0 ≤ ψ u_star := by
          dsimp only [ψ]; linarith [ha_pos u_star hu_mem, mul_pos hη_star_pos (hb_pos u_star hu_mem)]
        exact (sq_eq_sq₀ hnn (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))).mp hsq
      rw [mul_comm, ← hψ_val]
      refine le_csInf ⟨ψ u_star, ⟨u_star, hu_mem, rfl⟩⟩ ?_
      rintro _ ⟨u, hu, rfl⟩
      exact hψ_min u hu
    refine ⟨u_star, ⟨hu_mem, hu_eq, hupper, ⟨η_star, hη_star_pos, hattain⟩, ?_, minimaxH_two_thirds_lt⟩, ?_⟩
    · unfold minimaxH
      exact Real.sqrt_le_sqrt (hg_min (2 / 3) ⟨by norm_num, by norm_num⟩)
    · rintro v ⟨hv_mem, hv_eq, _, _, _, _⟩
      have hpv : poly v = 0 := by dsimp only [poly]; linarith
      exact hpoly_mono.injOn hv_mem hu_mem (by rw [hpv, hpoly_zero])

theorem theorem_1a_sharpness_and_tightness_proof :
    (∀ (P : PhysParams) {E₀ R : ℝ}, 0 < E₀ → 0 < R → eps_E P E₀ < 1 →
      ∃ γ_c : ℝ, 1 < γ_c ∧
        PhiHat γ_c = (1 - eps_E P E₀ * Real.sqrt (1 - γ_c⁻¹ ^ 2)) * (gamma_curv P E₀ R) ^ 4 ∧
        ∃ (E B : Vec3 → ℝ → Vec3) (x p : ℝ → Vec3),
          IsModel1Solution P E B 0 1 x p ∧
          (∀ t ∈ Set.Icc 0 1, ‖x t‖ = R) ∧
          (∀ t ∈ Set.Icc 0 1, ‖E (x t) t‖ = E₀) ∧
          (∀ t ∈ Set.Icc 0 1, lorentzGamma P (p t) = γ_c)) ∧
    (∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ (P : PhysParams) (E₀ R γ_c : ℝ), 0 < E₀ → 0 < R →
        eps_E P E₀ < δ → Delta_lin P E₀ R / gamma_curv P E₀ R < δ →
        1 < γ_c →
        PhiHat γ_c = (1 - eps_E P E₀ * Real.sqrt (1 - γ_c⁻¹ ^ 2)) * (gamma_curv P E₀ R) ^ 4 →
        hillasCeiling PhiHat γ_c (gamma_curv P E₀ R) (Delta_lin P E₀ R) / γ_c ≤ 1 + ε) ∧
    (∀ (P : PhysParams) {E₀ R : ℝ}, 0 < E₀ → 0 < R → eps_E P E₀ < 1 →
      ∃ (t₁ : ℝ) (E B : Vec3 → ℝ → Vec3) (x p : ℝ → Vec3),
        0 < t₁ ∧ IsModel1Solution P E B 0 t₁ x p ∧
        (∀ t ∈ Set.Icc 0 t₁, ‖x t‖ ≤ R) ∧
        (∀ t ∈ Set.Icc 0 t₁, ‖E (x t) t‖ = E₀) ∧
        (∀ y t, B y t = 0) ∧
        lorentzGamma P (p 0) = 1 ∧
        1 + (1 - eps_E P E₀) * Delta_lin P E₀ R ≤ lorentzGamma P (p t₁)) ∧
    (∀ ε : ℝ, 0 < ε → ∃ M δ : ℝ, 0 < M ∧ 0 < δ ∧
      ∀ (P : PhysParams) (E₀ R γ_m : ℝ), 0 < E₀ → 0 < R →
        M < Delta_lin P E₀ R → M < Delta_lin P E₀ R / gamma_curv P E₀ R →
        eps_E P E₀ < δ →
        1 + (1 - eps_E P E₀) * Delta_lin P E₀ R ≤ γ_m →
        hillasCeiling PhiHat 1 (gamma_curv P E₀ R) (Delta_lin P E₀ R) / γ_m ≤ 1 + ε) ∧
    (∀ {η : ℝ}, 0 < η → ∀ ε : ℝ, 0 < ε → ∃ δ₀ : ℝ, 0 < δ₀ ∧
      ∀ (P : PhysParams) (E₀ R : ℝ), 0 < E₀ → 0 < R →
        Delta_lin P E₀ R / gamma_curv P E₀ R = η →
        eps_E P E₀ < δ₀ →
        ∃ (t₁ : ℝ) (E B : Vec3 → ℝ → Vec3) (x p : ℝ → Vec3),
          0 < t₁ ∧ IsModel1Solution P E B 0 t₁ x p ∧
          ContDiff ℝ ∞ x ∧ ContDiff ℝ ∞ p ∧
          (∀ t ∈ Set.Icc 0 t₁, ‖x t‖ < R) ∧
          (∀ t ∈ Set.Icc 0 t₁, ‖E (x t) t‖ ≤ E₀) ∧
          (Real.sqrt (1 + η ^ 2) - ε) * gamma_curv P E₀ R ≤ lorentzGamma P (p t₁)) ∧
    (∃! u_star : ℝ, u_star ∈ Set.Ioo (0 : ℝ) 1 ∧
      u_star ^ 2 * (1 + u_star) ^ 3 = 64 * (1 - u_star) ^ 3 ∧
      (∀ η : ℝ, 0 < η → hillasU η / Real.sqrt (1 + η ^ 2) ≤ minimaxH u_star) ∧
      (∃ η_star : ℝ, 0 < η_star ∧
        hillasU η_star / Real.sqrt (1 + η_star ^ 2) = minimaxH u_star) ∧
      minimaxH u_star ≤ minimaxH (2 / 3) ∧
      minimaxH (2 / 3) < 1.668) :=
  ⟨theorem_1a_sharp_part1, theorem_1a_sharp_part2, theorem_1a_sharp_part3,
   theorem_1a_sharp_part4, theorem_1a_sharp_part5, theorem_1a_sharp_part6⟩

end RadiationReaction
