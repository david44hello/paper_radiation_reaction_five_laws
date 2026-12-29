-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import RadiationReaction.Defs
public import RadiationReaction.Witnesses

open scoped ContDiff RealInnerProductSpace
open Filter Topology

@[expose] public section

namespace RadiationReaction

/-!
# Geometric Foundation: Lemma 2.1 (Ball Total-Curvature Inequalities)
and Generic Monotone Bijection Inverse (`invOnIci`)
-/

/-- **Lemma 2.1 (Ball Total-Curvature Inequalities).**
Self-contained proof via $\phi(s) = \langle \mathbf{x}(s), \hat{\mathbf{t}}(s) \rangle$
and Cauchy--Schwarz on $[0, L]$. -/
theorem lemma_2_1_ball_curvature_proof
    {R L : ℝ} (hR : 0 < R) (hL : 0 < L)
    {x tvec avec : ℝ → Vec3}
    (hx_ball : ∀ s ∈ Set.Icc 0 L, ‖x s‖ ≤ R)
    (hx_deriv : ∀ s ∈ Set.Icc 0 L, HasDerivWithinAt x (tvec s) (Set.Icc 0 L) s)
    (ht_unit : ∀ s ∈ Set.Icc 0 L, ‖tvec s‖ = 1)
    (ht_deriv : ∀ s ∈ Set.Icc 0 L, HasDerivWithinAt tvec (avec s) (Set.Icc 0 L) s)
    (ha_cont : ContinuousOn avec (Set.Icc 0 L)) :
    let κ : ℝ → ℝ := fun s => ‖avec s‖
    (max (L - 2 * R) 0 / R ≤ ∫ s in (0 : ℝ)..L, κ s) ∧
    ((max (L - 2 * R) 0) ^ 2 / (L * R ^ 2) ≤ ∫ s in (0 : ℝ)..L, (κ s) ^ 2) ∧
    (∀ κ_D : ℝ, 0 ≤ κ_D → 0 < 1 - κ_D * R →
      let η := 1 - κ_D * R
      (max (η * L - 2 * R) 0 / R ≤ ∫ s in (0 : ℝ)..L, max (κ s - κ_D) 0) ∧
      ((max (η * L - 2 * R) 0) ^ 2 / (L * R ^ 2) ≤ ∫ s in (0 : ℝ)..L, (max (κ s - κ_D) 0) ^ 2)) := by
  intro κ
  have hκ_cont : ContinuousOn κ (Set.Icc 0 L) := continuous_norm.comp_continuousOn ha_cont
  have hx_cont : ContinuousOn x (Set.Icc 0 L) := fun s hs => (hx_deriv s hs).continuousWithinAt
  have ht_cont : ContinuousOn tvec (Set.Icc 0 L) := fun s hs => (ht_deriv s hs).continuousWithinAt
  -- Step 1: φ(s) = ⟪x s, tvec s⟫ has derivative 1 + ⟪x s, avec s⟫ on (0, L)
  let φ : ℝ → ℝ := fun s => inner ℝ (x s) (tvec s)
  let φ' : ℝ → ℝ := fun s => 1 + inner ℝ (x s) (avec s)
  have hφ_cont : ContinuousOn φ (Set.Icc 0 L) := hx_cont.inner ht_cont
  have hφ'_cont : ContinuousOn φ' (Set.Icc 0 L) :=
    continuousOn_const.add (hx_cont.inner ha_cont)
  have hφ_deriv : ∀ s ∈ Set.Ioo 0 L, HasDerivAt φ (φ' s) s := by
    intro s hs
    have hs' : s ∈ Set.Icc 0 L := Set.Ioo_subset_Icc_self hs
    have hnhds : Set.Icc 0 L ∈ 𝓝 s := Icc_mem_nhds hs.1 hs.2
    have hxd : HasDerivAt x (tvec s) s := (hx_deriv s hs').hasDerivAt hnhds
    have htd : HasDerivAt tvec (avec s) s := (ht_deriv s hs').hasDerivAt hnhds
    have hinner := hxd.inner ℝ htd
    have hself : ‖tvec s‖ ^ 2 = 1 := by rw [ht_unit s hs', one_pow]
    exact hinner.congr_deriv (by rw [real_inner_self_eq_norm_sq, hself, add_comm])
  -- Step 2: FTC gives φ(L) - φ(0) = ∫ 0..L, (1 + ⟪x s, avec s⟫)
  have hftc : (∫ s in (0 : ℝ)..L, φ' s) = φ L - φ 0 := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hL.le hφ_cont hφ_deriv ?_
    exact hφ'_cont.intervalIntegrable_of_Icc hL.le
  -- Bound φ(L) - φ(0) ≤ 2 R
  have hφ_bound : ∀ s ∈ Set.Icc 0 L, |φ s| ≤ R := by
    intro s hs
    calc |φ s| ≤ ‖x s‖ * ‖tvec s‖ := abs_real_inner_le_norm (x s) (tvec s)
      _ = ‖x s‖ := by rw [ht_unit s hs, mul_one]
      _ ≤ R := hx_ball s hs
  have hφ_diff : φ L - φ 0 ≤ 2 * R := by
    have hL_le : φ L ≤ R := (abs_le.mp (hφ_bound L ⟨hL.le, le_rfl⟩)).2
    have h0_ge : -R ≤ φ 0 := (abs_le.mp (hφ_bound 0 ⟨le_rfl, hL.le⟩)).1
    linarith
  -- Pointwise lower bound 1 - R * κ(s) ≤ φ'(s)
  have hφ'_ge : ∀ s ∈ Set.Icc 0 L, 1 - R * κ s ≤ φ' s := by
    intro s hs
    have hcs : |inner ℝ (x s) (avec s)| ≤ R * κ s := by
      calc |inner ℝ (x s) (avec s)| ≤ ‖x s‖ * ‖avec s‖ := abs_real_inner_le_norm _ _
        _ ≤ R * ‖avec s‖ := mul_le_mul_of_nonneg_right (hx_ball s hs) (norm_nonneg _)
    have hneg : -(R * κ s) ≤ inner ℝ (x s) (avec s) := (abs_le.mp hcs).1
    dsimp only [φ']
    linarith
  have hκ_int : IntervalIntegrable κ MeasureTheory.volume 0 L :=
    hκ_cont.intervalIntegrable_of_Icc hL.le
  -- Integrate 1 - R * κ(s) ≤ φ'(s) over [0, L]
  have hint_main : L - R * (∫ s in (0 : ℝ)..L, κ s) ≤ 2 * R := by
    have hmono : (∫ s in (0 : ℝ)..L, (1 - R * κ s)) ≤ ∫ s in (0 : ℝ)..L, φ' s := by
      refine intervalIntegral.integral_mono_on hL.le ?_ (hφ'_cont.intervalIntegrable_of_Icc hL.le) hφ'_ge
      exact intervalIntegrable_const.sub (hκ_int.const_mul R)
    rw [intervalIntegral.integral_sub intervalIntegrable_const (hκ_int.const_mul R),
        intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
        sub_zero, smul_eq_mul, mul_one, hftc] at hmono
    linarith
  -- Helper: Cauchy-Schwarz on [0, L] for any nonnegative continuous function f
  have hcs_L2 : ∀ (f : ℝ → ℝ), ContinuousOn f (Set.Icc 0 L) →
      (∫ s in (0 : ℝ)..L, f s) ^ 2 ≤ L * ∫ s in (0 : ℝ)..L, (f s) ^ 2 := by
    intro f hf_cont
    have hf_int : IntervalIntegrable f MeasureTheory.volume 0 L :=
      hf_cont.intervalIntegrable_of_Icc hL.le
    have hf2_int : IntervalIntegrable (fun s => (f s) ^ 2) MeasureTheory.volume 0 L :=
      (hf_cont.pow 2).intervalIntegrable_of_Icc hL.le
    -- Expand 0 ≤ ∫ (f s - avg)^2 = ∫ f^2 - (∫ f)^2 / L
    set avg : ℝ := (∫ s in (0 : ℝ)..L, f s) / L
    have hsq_nn : 0 ≤ ∫ s in (0 : ℝ)..L, (f s - avg) ^ 2 := by
      refine intervalIntegral.integral_nonneg hL.le fun s _ => sq_nonneg _
    have hexpand : (∫ s in (0 : ℝ)..L, (f s - avg) ^ 2) =
        (∫ s in (0 : ℝ)..L, (f s) ^ 2) - 2 * avg * (∫ s in (0 : ℝ)..L, f s) + avg ^ 2 * L := by
      have heq : (fun s => (f s - avg) ^ 2) =
          (fun s => (f s) ^ 2 - (2 * avg) * f s + avg ^ 2) := by
        ext s; ring
      rw [heq, intervalIntegral.integral_add (hf2_int.sub (hf_int.const_mul _)) intervalIntegrable_const,
          intervalIntegral.integral_sub hf2_int (hf_int.const_mul _),
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const,
          sub_zero, smul_eq_mul]
      ring
    rw [hexpand] at hsq_nn
    have hmul := mul_nonneg hL.le hsq_nn
    have hLne : L ≠ 0 := hL.ne'
    have halg : L * ((∫ s in (0 : ℝ)..L, (f s) ^ 2) - 2 * avg * (∫ s in (0 : ℝ)..L, f s) + avg ^ 2 * L) =
        L * (∫ s in (0 : ℝ)..L, (f s) ^ 2) - (∫ s in (0 : ℝ)..L, f s) ^ 2 := by
      dsimp only [avg]
      field_simp [hLne]
      ring
    linarith
  -- Shifted L1 and L2 (for arbitrary κ_D ≥ 0 with η = 1 - κ_D * R > 0)
  have hshifted : ∀ κ_D : ℝ, 0 ≤ κ_D → 0 < 1 - κ_D * R →
      let η := 1 - κ_D * R
      (max (η * L - 2 * R) 0 / R ≤ ∫ s in (0 : ℝ)..L, max (κ s - κ_D) 0) ∧
      ((max (η * L - 2 * R) 0) ^ 2 / (L * R ^ 2) ≤ ∫ s in (0 : ℝ)..L, (max (κ s - κ_D) 0) ^ 2) := by
    intro κ_D hκD hη η
    let f : ℝ → ℝ := fun s => max (κ s - κ_D) 0
    have hf_cont : ContinuousOn f (Set.Icc 0 L) :=
      (hκ_cont.sub continuousOn_const).sup continuousOn_const
    have hf_int : IntervalIntegrable f MeasureTheory.volume 0 L :=
      hf_cont.intervalIntegrable_of_Icc hL.le
    have hL1_nonneg : 0 ≤ ∫ s in (0 : ℝ)..L, f s :=
      intervalIntegral.integral_nonneg hL.le fun s _ => le_max_right _ _
    have hL1_raw : (η * L - 2 * R) / R ≤ ∫ s in (0 : ℝ)..L, f s := by
      have hmono : (∫ s in (0 : ℝ)..L, (κ s - κ_D)) ≤ ∫ s in (0 : ℝ)..L, f s :=
        intervalIntegral.integral_mono_on hL.le (hκ_int.sub intervalIntegrable_const) hf_int
          fun s _ => le_max_left _ _
      rw [intervalIntegral.integral_sub hκ_int intervalIntegrable_const,
          intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hmono
      rw [div_le_iff₀ hR]
      dsimp only [η]
      nlinarith
    have hL1 : max (η * L - 2 * R) 0 / R ≤ ∫ s in (0 : ℝ)..L, f s := by
      rcases le_or_gt (η * L - 2 * R) 0 with hle | hgt
      · rw [max_eq_right hle, zero_div]; exact hL1_nonneg
      · rw [max_eq_left hgt.le]; exact hL1_raw
    have hL2 : (max (η * L - 2 * R) 0) ^ 2 / (L * R ^ 2) ≤ ∫ s in (0 : ℝ)..L, (f s) ^ 2 := by
      have hsq : (max (η * L - 2 * R) 0 / R) ^ 2 ≤ (∫ s in (0 : ℝ)..L, f s) ^ 2 := by
        have hnn : 0 ≤ max (η * L - 2 * R) 0 / R := div_nonneg (le_max_right _ _) hR.le
        exact sq_le_sq' (by linarith) hL1
      have hcs := hcs_L2 f hf_cont
      rw [div_pow] at hsq
      rw [div_le_iff₀ (by positivity : 0 < L * R ^ 2)]
      have hR2 : 0 < R ^ 2 := sq_pos_of_pos hR
      have h1 : (max (η * L - 2 * R) 0) ^ 2 ≤ R ^ 2 * (∫ s in (0 : ℝ)..L, f s) ^ 2 := by
        rw [div_le_iff₀ hR2] at hsq
        nlinarith
      nlinarith
    exact ⟨hL1, hL2⟩
  -- Specialize κ_D = 0 to get the base bounds
  have hbase := hshifted 0 le_rfl (by linarith)
  simp only [zero_mul, sub_zero, one_mul] at hbase
  have hf0 : ∀ s, max (κ s) 0 = κ s := fun s => max_eq_left (norm_nonneg _)
  have hbase1 : max (L - 2 * R) 0 / R ≤ ∫ s in (0 : ℝ)..L, κ s := by
    simpa only [hf0] using hbase.1
  have hbase2 : (max (L - 2 * R) 0) ^ 2 / (L * R ^ 2) ≤ ∫ s in (0 : ℝ)..L, (κ s) ^ 2 := by
    simpa only [hf0] using hbase.2
  exact ⟨hbase1, hbase2, hshifted⟩

/-! ### Generic Monotone Bijection Inverse on `[1, ∞) → [0, ∞)` -/

/-- If `f : ℝ → ℝ` is continuous and strictly increasing on `[1, ∞)` with `f 1 = 0`
and `f → +∞` as `γ → +∞`, then `invOnIci f` is its exact continuous, strictly increasing
inverse from `[0, ∞)` onto `[1, ∞)`. -/
theorem invOnIci_spec {f : ℝ → ℝ}
    (hcont : ContinuousOn f (Set.Ici 1))
    (hmono : StrictMonoOn f (Set.Ici 1))
    (h1 : f 1 = 0)
    (htop : Tendsto f atTop atTop) :
    Set.BijOn f (Set.Ici 1) (Set.Ici 0) ∧
    (∀ y ∈ Set.Ici (0 : ℝ), f (invOnIci f y) = y ∧ 1 ≤ invOnIci f y) ∧
    (∀ γ ∈ Set.Ici (1 : ℝ), invOnIci f (f γ) = γ) ∧
    StrictMonoOn (invOnIci f) (Set.Ici 0) ∧
    ContinuousOn (invOnIci f) (Set.Ici 0) := by
  have hsurj : Set.SurjOn f (Set.Ici 1) (Set.Ici 0) := by
    intro y hy
    rcases eq_or_lt_of_le hy with rfl | hypos
    · exact ⟨1, le_rfl, h1⟩
    · obtain ⟨M, hM⟩ := (tendsto_atTop.mp htop y).exists_forall_of_atTop
      let b := max 1 M
      have hb1 : 1 ≤ b := le_max_left _ _
      have hfb : y ≤ f b := hM b (le_max_right _ _)
      have hivt := intermediate_value_Icc hb1 (hcont.mono Set.Icc_subset_Ici_self)
      have hy_mem : y ∈ Set.Icc (f 1) (f b) := ⟨by rw [h1]; exact hy, hfb⟩
      obtain ⟨γ, hγ_icc, hγ_eq⟩ := hivt hy_mem
      exact ⟨γ, hγ_icc.1, hγ_eq⟩
  have hmaps : Set.MapsTo f (Set.Ici 1) (Set.Ici 0) := by
    intro γ hγ
    rcases eq_or_lt_of_le hγ with rfl | hgt
    · rw [Set.mem_Ici, h1]
    · exact le_of_lt (h1 ▸ hmono (le_rfl : (1 : ℝ) ∈ Set.Ici 1) hγ hgt)
  have hbij : Set.BijOn f (Set.Ici 1) (Set.Ici 0) := ⟨hmaps, hmono.injOn, hsurj⟩
  have hleft : ∀ γ ∈ Set.Ici (1 : ℝ), invOnIci f (f γ) = γ := by
    intro γ hγ
    unfold invOnIci
    refine le_antisymm ?_ ?_
    · exact csInf_le ⟨1, fun _ hx => hx.1⟩ ⟨hγ, le_rfl⟩
    · refine le_csInf ⟨γ, hγ, le_rfl⟩ fun x hx => ?_
      by_contra hlt
      push Not at hlt
      exact not_le_of_gt (hmono hx.1 hγ hlt) hx.2
  have hright : ∀ y ∈ Set.Ici (0 : ℝ), f (invOnIci f y) = y ∧ 1 ≤ invOnIci f y := by
    intro y hy
    obtain ⟨γ, hγ, rfl⟩ := hsurj hy
    rw [hleft γ hγ]
    exact ⟨rfl, hγ⟩
  have hinv_mono : StrictMonoOn (invOnIci f) (Set.Ici 0) := by
    intro y₁ hy₁ y₂ hy₂ hlt
    obtain ⟨h1eq, h1ge⟩ := hright y₁ hy₁
    obtain ⟨h2eq, h2ge⟩ := hright y₂ hy₂
    by_contra hle
    push Not at hle
    rcases eq_or_lt_of_le hle with heq | hgt
    · rw [← heq] at h1eq; linarith
    · exact not_lt_of_ge (le_of_lt (hmono h2ge h1ge hgt)) (by rwa [h1eq, h2eq])
  have hinv_cont : ContinuousOn (invOnIci f) (Set.Ici 0) := by
    intro y hy
    rw [Metric.continuousWithinAt_iff]
    intro ε hε
    set g := invOnIci f y
    have hg1 : 1 ≤ g := (hright y hy).2
    have hfg : f g = y := (hright y hy).1
    have hge_add : (1 : ℝ) ≤ g + ε / 2 := by linarith
    have hup : y < f (g + ε / 2) := by
      rw [← hfg]
      exact hmono hg1 hge_add (by linarith)
    rcases eq_or_lt_of_le hg1 with h1eq | h1lt
    · refine ⟨f (g + ε / 2) - y, by linarith, fun z hz hdist => ?_⟩
      have hzg : invOnIci f z < g + ε / 2 := by
        have hfz : f (invOnIci f z) < f (g + ε / 2) := by
          rw [(hright z hz).1]
          rw [Real.dist_eq] at hdist
          linarith [(abs_lt.mp hdist).2]
        by_contra hge
        push Not at hge
        rcases eq_or_lt_of_le hge with heq | hgt
        · rw [heq] at hfz; exact lt_irrefl _ hfz
        · exact not_lt_of_ge (le_of_lt (hmono hge_add (hright z hz).2 hgt)) hfz
      have hzl : g ≤ invOnIci f z := by rw [← h1eq]; exact (hright z hz).2
      rw [Real.dist_eq, abs_lt]
      constructor <;> linarith
    · let d := min (ε / 2) ((g - 1) / 2)
      have hd_pos : 0 < d := lt_min (by linarith) (by linarith)
      have hgm1 : 1 ≤ g - d := by
        have : d ≤ (g - 1) / 2 := min_le_right _ _
        linarith
      have hlo : f (g - d) < y := by
        rw [← hfg]
        exact hmono hgm1 hg1 (by linarith)
      refine ⟨min (f (g + ε / 2) - y) (y - f (g - d)), lt_min (by linarith) (by linarith),
        fun z hz hdist => ?_⟩
      rw [Real.dist_eq] at hdist
      have h1d : z < f (g + ε / 2) := by linarith [(abs_lt.mp hdist).2, min_le_left (f (g + ε / 2) - y) (y - f (g - d))]
      have h2d : f (g - d) < z := by linarith [(abs_lt.mp hdist).1, min_le_right (f (g + ε / 2) - y) (y - f (g - d))]
      have hzg_hi : invOnIci f z < g + ε / 2 := by
        by_contra hge; push Not at hge
        have hfz := (hright z hz).1
        rcases eq_or_lt_of_le hge with heq | hgt
        · rw [← heq] at hfz; linarith
        · exact not_lt_of_ge (le_of_lt (hmono hge_add (hright z hz).2 hgt)) (by rwa [hfz])
      have hzg_lo : g - d < invOnIci f z := by
        by_contra hle; push Not at hle
        have hfz := (hright z hz).1
        rcases eq_or_lt_of_le hle with heq | hlt
        · rw [heq] at hfz; linarith
        · exact not_lt_of_ge (le_of_lt (hmono (hright z hz).2 hgm1 hlt)) (by rwa [hfz])
      have hd_le : d ≤ ε / 2 := min_le_left _ _
      rw [Real.dist_eq, abs_lt]
      constructor <;> linarith
  exact ⟨hbij, hright, hleft, hinv_mono, hinv_cont⟩

end RadiationReaction
