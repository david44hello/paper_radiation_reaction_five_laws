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
# Proof of Theorem 4(a): 6D Full-LL Maxwell Phase-Space Contraction and Exact Vacuum Magnetic Jacobian
-/

set_option maxHeartbeats 1600000

noncomputable section

private def diag3 (f : Vec3 → Vec3) : ℝ :=
  f eX 0 + f eY 1 + f eZ 2

private lemma trace_vec3 (L : Vec3 →L[ℝ] Vec3) :
    LinearMap.trace ℝ Vec3 L.toLinearMap = diag3 L := by
  let b := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
  have bx : b 0 = eX := by
    ext i
    fin_cases i <;> simp [b, eX, EuclideanSpace.basisFun_apply]
  have by' : b 1 = eY := by
    ext i
    fin_cases i <;> simp [b, eY, EuclideanSpace.basisFun_apply]
  have bz : b 2 = eZ := by
    ext i
    fin_cases i <;> simp [b, eZ, EuclideanSpace.basisFun_apply]
  have hr (v : Vec3) (i : Fin 3) : b.repr v i = v i := by
    simp [b]
  rw [LinearMap.trace_eq_matrix_trace (R := ℝ) (M := Vec3) (b := b)]
  simp only [Matrix.trace, Matrix.diag_apply, LinearMap.toMatrix_apply,
    Fin.sum_univ_three, hr, bx, by', bz, ContinuousLinearMap.coe_coe, diag3]

private lemma diag3_add (f g : Vec3 → Vec3) :
    diag3 (fun h => f h + g h) = diag3 f + diag3 g := by
  simp [diag3]
  ring

private lemma diag3_sub (f g : Vec3 → Vec3) :
    diag3 (fun h => f h - g h) = diag3 f - diag3 g := by
  simp [diag3]
  ring

private lemma diag3_smul (a : ℝ) (f : Vec3 → Vec3) :
    diag3 (fun h => a • f h) = a * diag3 f := by
  simp [diag3]
  ring

private lemma diag3_rank (b v : Vec3) :
    diag3 (fun h => inner ℝ b h • v) = inner ℝ b v := by
  simp [diag3, inner_vec3, eX, eY, eZ]

private def tangentB (b h : Vec3) : Vec3 :=
  h - inner ℝ b h • b

private lemma diag3_tangent (b : Vec3) :
    diag3 (tangentB b) = 3 - ‖b‖ ^ 2 := by
  simp [diag3, tangentB, inner_vec3, norm_sq_vec3, eX, eY, eZ]
  ring

private lemma diag3_tangent_rank (b r : Vec3) :
    diag3 (fun h => inner ℝ r (tangentB b h) • b) =
      inner ℝ r b * (1 - ‖b‖ ^ 2) := by
  simp [diag3, tangentB, inner_vec3, norm_sq_vec3, eX, eY, eZ]
  ring

private lemma diag3_cross_const (v : Vec3) :
    diag3 (fun h => cross3 h v) = 0 := by
  simp [diag3, cross3, eX, eY, eZ]

private lemma diag3_cross_tangent (b v : Vec3) :
    diag3 (fun h => cross3 (tangentB b h) v) = 0 := by
  simp [diag3, tangentB, inner_vec3, cross3, eX, eY, eZ]
  ring

private lemma diag3_cross_field (b : Vec3) (F : Vec3 → Vec3) (x : Vec3) :
    diag3 (fun h => cross3 b (fderiv ℝ F x (tangentB b h))) =
      -inner ℝ b (spatialCurl F x) := by
  simp only [tangentB, map_sub, map_smul, cross3_sub_right,
    cross3_smul_right, diag3_sub, diag3_rank, inner_cross3_self_left,
    sub_zero]
  simp [diag3, spatialCurl, cross3, inner_vec3]
  ring

private def crossCLM : Vec3 →L[ℝ] Vec3 →L[ℝ] Vec3 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun u =>
        LinearMap.toContinuousLinearMap
          { toFun := cross3 u
            map_add' := fun v w => cross3_add_right u v w
            map_smul' := fun a v => cross3_smul_right a u v }
      map_add' := by
        intro u v
        ext w : 1
        exact cross3_add_left u v w
      map_smul' := by
        intro a u
        ext w : 1
        exact cross3_smul_left a u w }

private lemma crossCLM_apply (u v : Vec3) : crossCLM u v = cross3 u v := rfl

private lemma line_deriv (p h : Vec3) :
    HasDerivAt (fun s : ℝ => p + s • h) h 0 := by
  simpa using (((hasDerivAt_id' (0 : ℝ)).smul_const h).const_add p)

private def MomentumJet {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (p : Vec3) (f : Vec3 → X) (d : Vec3 → X) : Prop :=
  DifferentiableAt ℝ f p ∧
    ∀ h : Vec3, HasDerivAt (fun s : ℝ => f (p + s • h)) (d h) 0

private lemma MomentumJet.eval {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {p : Vec3} {f d : Vec3 → X} (hf : MomentumJet p f d) (h : Vec3) :
    fderiv ℝ f p h = d h := by
  have hl := line_deriv p h
  have hc : HasFDerivAt f (fderiv ℝ f p) (p + (0 : ℝ) • h) := by
    simpa using hf.1.hasFDerivAt
  exact (hc.comp_hasDerivAt 0 hl).unique (hf.2 h)

private lemma MomentumJet.diag {p : Vec3} {f d : Vec3 → Vec3}
    (hf : MomentumJet p f d) :
    LinearMap.trace ℝ Vec3 (fderiv ℝ f p).toLinearMap = diag3 d := by
  rw [trace_vec3]
  simp only [diag3, hf.eval]

private lemma jet_const {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (p : Vec3) (a : X) : MomentumJet p (fun _ => a) (fun _ => 0) := by
  exact ⟨differentiableAt_const _, fun _ => hasDerivAt_const _ _⟩

private lemma jet_id (p : Vec3) : MomentumJet p (fun y => y) (fun h => h) :=
  ⟨differentiableAt_id, line_deriv p⟩

private lemma MomentumJet.replace {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {p : Vec3} {f d : Vec3 → X} (hf : MomentumJet p f d)
    {d' : Vec3 → X} (he : ∀ h, d h = d' h) :
    MomentumJet p f d' := by
  rw [← funext he]
  exact hf

private lemma MomentumJet.add {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {p : Vec3} {f g d e : Vec3 → X}
    (hf : MomentumJet p f d) (hg : MomentumJet p g e) :
    MomentumJet p (fun y => f y + g y) (fun h => d h + e h) :=
  ⟨hf.1.add hg.1, fun h => (hf.2 h).add (hg.2 h)⟩

private lemma MomentumJet.sub {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {p : Vec3} {f g d e : Vec3 → X}
    (hf : MomentumJet p f d) (hg : MomentumJet p g e) :
    MomentumJet p (fun y => f y - g y) (fun h => d h - e h) :=
  ⟨hf.1.sub hg.1, fun h => (hf.2 h).sub (hg.2 h)⟩

private lemma MomentumJet.smul {p : Vec3} {f d : Vec3 → ℝ} {g e : Vec3 → Vec3}
    (hf : MomentumJet p f d) (hg : MomentumJet p g e) :
    MomentumJet p (fun y => f y • g y)
      (fun h => f p • e h + d h • g p) := by
  refine ⟨hf.1.smul hg.1, fun h => ?_⟩
  simpa only [zero_smul, add_zero, add_comm] using! (hf.2 h).smul (hg.2 h)

private lemma MomentumJet.scale {p : Vec3} {f d : Vec3 → Vec3}
    (hf : MomentumJet p f d) (a : ℝ) :
    MomentumJet p (fun y => a • f y) (fun h => a • d h) := by
  simpa only [zero_smul, add_zero] using (jet_const p a).smul hf

private lemma MomentumJet.mul {p : Vec3} {f g d e : Vec3 → ℝ}
    (hf : MomentumJet p f d) (hg : MomentumJet p g e) :
    MomentumJet p (fun y => f y * g y)
      (fun h => d h * g p + f p * e h) := by
  refine ⟨hf.1.mul hg.1, fun h => ?_⟩
  simpa only [zero_smul, add_zero, add_comm, mul_comm] using!
    (hf.2 h).mul (hg.2 h)

private lemma MomentumJet.sq {p : Vec3} {f d : Vec3 → ℝ}
    (hf : MomentumJet p f d) :
    MomentumJet p (fun y => f y ^ 2) (fun h => 2 * f p * d h) := by
  simp only [pow_two]
  apply (hf.mul hf).replace
  intro h
  ring

private lemma MomentumJet.innerR {p : Vec3} {f g d e : Vec3 → Vec3}
    (hf : MomentumJet p f d) (hg : MomentumJet p g e) :
    MomentumJet p (fun y => inner ℝ (f y) (g y))
      (fun h => inner ℝ (d h) (g p) + inner ℝ (f p) (e h)) := by
  refine ⟨hf.1.inner ℝ hg.1, fun h => ?_⟩
  simpa only [zero_smul, add_zero, add_comm] using (hf.2 h).inner ℝ (hg.2 h)

private lemma MomentumJet.post {p : Vec3} {f d : Vec3 → Vec3}
    (hf : MomentumJet p f d) (L : Vec3 →L[ℝ] Vec3) :
    MomentumJet p (fun y => L (f y)) (fun h => L (d h)) := by
  refine ⟨L.differentiableAt.comp p hf.1, fun h => ?_⟩
  exact L.hasFDerivAt.comp_hasDerivAt 0 (hf.2 h)

private lemma MomentumJet.cross {p : Vec3} {f g d e : Vec3 → Vec3}
    (hf : MomentumJet p f d) (hg : MomentumJet p g e) :
    MomentumJet p (fun y => cross3 (f y) (g y))
      (fun h => cross3 (d h) (g p) + cross3 (f p) (e h)) := by
  refine ⟨?_, fun h => ?_⟩
  · exact (crossCLM.differentiableAt.comp p hf.1).clm_apply hg.1
  · have hl := crossCLM.hasFDerivAt.comp_hasDerivAt 0 (hf.2 h)
    simpa only [Function.comp_def, zero_smul, add_zero, crossCLM_apply,
      add_comm] using hl.clm_apply (hg.2 h)

private def momScale (P : PhysParams) : ℝ := 1 / (P.m * P.c)

private def betaScale (P : PhysParams) (p : Vec3) : ℝ :=
  momScale P / lorentzGamma P p

private lemma jet_u (P : PhysParams) (p : Vec3) :
    MomentumJet p (uVec P) (fun h => momScale P • h) :=
  (jet_id p).scale (momScale P)

private lemma jet_gamma (P : PhysParams) (p : Vec3) :
    MomentumJet p (lorentzGamma P)
      (fun h => momScale P * inner ℝ (betaVec P p) h) := by
  constructor
  · have hu := (jet_u P p).1
    have hn : (1 : ℝ) + inner ℝ (uVec P p) (uVec P p) ≠ 0 := by
      rw [real_inner_self_eq_norm_sq]
      positivity
    unfold lorentzGamma
    simp only [← real_inner_self_eq_norm_sq]
    exact ((differentiableAt_const _).add (hu.inner ℝ hu)).sqrt hn
  · intro h
    have hd := hasDerivWithinAt_lorentzGamma P
      ((line_deriv p h).hasDerivWithinAt (s := Set.univ))
    have hd' := hd.hasDerivAt Filter.univ_mem
    simpa only [zero_smul, add_zero, momScale, div_eq_mul_inv, one_mul,
      mul_one, mul_comm] using! hd'

private lemma u_eq_gamma_beta (P : PhysParams) (p : Vec3) :
    uVec P p = lorentzGamma P p • betaVec P p := by
  rw [betaVec_eq_uVec_div_gamma, smul_smul]
  have hg := (lorentzGamma_pos P p).ne'
  rw [show lorentzGamma P p * (1 / lorentzGamma P p) = 1 by
    field_simp, one_smul]

private lemma jet_beta (P : PhysParams) (p : Vec3) :
    MomentumJet p (betaVec P)
      (fun h => betaScale P p • tangentB (betaVec P p) h) := by
  have hg := jet_gamma P p
  have hn := (lorentzGamma_pos P p).ne'
  have hi : MomentumJet p (fun y => 1 / lorentzGamma P y)
      (fun h => -(momScale P * inner ℝ (betaVec P p) h) /
        lorentzGamma P p ^ 2) := by
    have hg' := hg.1
    refine ⟨by fun_prop (disch := exact hn), fun h => ?_⟩
    have hz : lorentzGamma P (p + (0 : ℝ) • h) ≠ 0 := by simpa using hn
    simpa only [zero_smul, add_zero, zero_mul, one_mul, zero_sub] using!
      (hasDerivAt_const (0 : ℝ) (1 : ℝ)).div (hg.2 h) hz
  have he : betaVec P = fun y => (1 / lorentzGamma P y) • uVec P y :=
    funext (betaVec_eq_uVec_div_gamma P)
  have hj := hi.smul (jet_u P p)
  have hh : MomentumJet p (fun y => (1 / lorentzGamma P y) • uVec P y)
      (fun h => betaScale P p • tangentB (betaVec P p) h) := by
    apply hj.replace
    intro h
    rw [u_eq_gamma_beta P p]
    simp only [tangentB, betaScale, smul_sub, smul_smul]
    rw [show 1 / lorentzGamma P p * momScale P =
      momScale P / lorentzGamma P p by ring]
    rw [show -(momScale P * inner ℝ (betaVec P p) h) /
        lorentzGamma P p ^ 2 * lorentzGamma P p =
      -(momScale P / lorentzGamma P p * inner ℝ (betaVec P p) h) by
      field_simp
]
    rw [neg_smul, sub_eq_add_neg]
  exact he.symm ▸ hh

private lemma jet_velocity (P : PhysParams) (p : Vec3) :
    MomentumJet p (vVec P)
      (fun h => P.c • betaScale P p • tangentB (betaVec P p) h) := by
  have he : vVec P = fun y => P.c • betaVec P y :=
    funext (vVec_eq_c_smul_betaVec P)
  rw [he]
  exact (jet_beta P p).scale P.c

private lemma jet_lorentz (P : PhysParams) (E B p : Vec3) :
    MomentumJet p (lorentzField P E B)
      (fun h => betaScale P p • cross3 (tangentB (betaVec P p) h) (P.c • B)) := by
  apply ((jet_const p E).add ((jet_beta P p).cross
    (jet_const p (P.c • B)))).replace
  intro h
  simp [cross3_zero_right, cross3_smul_left]

private def quadR (E C b : Vec3) : Vec3 :=
  inner ℝ E b • E + cross3 (E + cross3 b C) C

private def quadA (E C b h : Vec3) : Vec3 :=
  inner ℝ E (tangentB b h) • E + cross3 (cross3 (tangentB b h) C) C

private lemma quadA_trace (E C b : Vec3) :
    diag3 (quadA E C b) =
      2 * (‖E‖ ^ 2 - ‖C‖ ^ 2) -
        (‖E + cross3 b C‖ ^ 2 - inner ℝ E b ^ 2) -
        2 * inner ℝ (quadR E C b) b := by
  simp [diag3, quadA, quadR, tangentB, norm_sq_vec3, inner_vec3,
    cross3, eX, eY, eZ]
  ring

private lemma quadW_direction (E C b v : Vec3) :
    inner ℝ (cross3 v C) (E + cross3 b C) +
      inner ℝ (E + cross3 b C) (cross3 v C) -
      2 * inner ℝ E b * inner ℝ E v =
      -2 * inner ℝ (quadR E C b) v := by
  simp [quadR, inner_vec3, cross3]
  ring

private lemma jet_quadR (P : PhysParams) (E B p : Vec3) :
    MomentumJet p (fun y => quadR E (P.c • B) (betaVec P y))
      (fun h => betaScale P p • quadA E (P.c • B) (betaVec P p) h) := by
  have hd := ((jet_const p E).innerR (jet_beta P p)).smul (jet_const p E)
  have hl := (jet_lorentz P E B p).cross (jet_const p (P.c • B))
  apply (hd.add hl).replace
  intro h
  simp only [quadA, inner_zero_left, zero_add, smul_zero, cross3_zero_right,
    add_zero, real_inner_smul_right, cross3_smul_left, smul_add, smul_smul]

private lemma jet_w (P : PhysParams) (E B p : Vec3) :
    MomentumJet p (wEffSq P E B)
      (fun h => -2 * betaScale P p *
        inner ℝ (quadR E (P.c • B) (betaVec P p)) (tangentB (betaVec P p) h)) := by
  have hl := jet_lorentz P E B p
  have hd := (jet_const p E).innerR (jet_beta P p)
  have he : wEffSq P E B = fun y =>
      inner ℝ (lorentzField P E B y) (lorentzField P E B y) -
        inner ℝ E (betaVec P y) ^ 2 := by
    funext y
    rw [real_inner_self_eq_norm_sq]
    rfl
  rw [he]
  apply ((hl.innerR hl).sub hd.sq).replace
  intro h
  simp only [inner_zero_left, zero_add, real_inner_smul_left,
    real_inner_smul_right, lorentzField]
  linear_combination betaScale P p *
    quadW_direction E (P.c • B) (betaVec P p) (tangentB (betaVec P p) h)

private def quadD (P : PhysParams) (E B p h : Vec3) : Vec3 :=
  let g := lorentzGamma P p
  let b := betaVec P p
  let a := betaScale P p
  let w := wEffSq P E B p
  let C := P.c • B
  let r := quadR E C b
  (P.τ₀ * (P.q ^ 2 / (P.m * P.c))) •
    (a • quadA E C b h -
      ((g ^ 2 * w) • a • tangentB b h +
        ((2 * g * momScale P * w) * inner ℝ b h -
          (2 * g ^ 2 * a) * inner ℝ r (tangentB b h)) • b))

private lemma jet_quad (P : PhysParams) (E B p : Vec3) :
    MomentumJet p (F_LL_quad P E B) (quadD P E B p) := by
  have hw := (jet_gamma P p).sq.mul (jet_w P E B p)
  have hb := hw.smul (jet_beta P p)
  have hr := jet_quadR P E B p
  apply ((hr.sub hb).scale (P.τ₀ * (P.q ^ 2 / (P.m * P.c)))).replace
  intro h
  dsimp only [quadD]
  congr 4
  ring

private lemma quad_scalar (g m c q τ w e b r : ℝ)
    (hg : 0 < g) (hm : 0 < m) (hc : 0 < c) :
    let k := 1 / (m * c)
    let a := k / g
    let n := 1 - g⁻¹ ^ 2
    τ * (q ^ 2 / (m * c)) *
      (a * (2 * (e - c ^ 2 * b) - w - 2 * r) -
        (g ^ 2 * w * (a * (3 - n)) +
          (2 * g * k * w * n - 2 * g ^ 2 * a * (r * (1 - n))))) =
      -(4 * (τ * (q ^ 2 / m) * g ^ 2 * w) / (g * m * c ^ 2)) -
        (2 * τ * q ^ 2 / (m ^ 2 * c ^ 2)) * ((c ^ 2 * b - e) / g) := by
  dsimp only
  field_simp
  ring

private lemma quad_trace (P : PhysParams) (E B p : Vec3) :
    diag3 (quadD P E B p) =
      -(4 * P_rad P E B p / (lorentzGamma P p * P.m * P.c ^ 2)) -
        (2 * P.τ₀ * P.q ^ 2 / (P.m ^ 2 * P.c ^ 2)) *
          ((P.c ^ 2 * ‖B‖ ^ 2 - ‖E‖ ^ 2) / lorentzGamma P p) := by
  have hn : ‖betaVec P p‖ ^ 2 = 1 - (lorentzGamma P p)⁻¹ ^ 2 :=
    betaMag_sq P p
  have ha : diag3 (quadA E (P.c • B) (betaVec P p)) =
      2 * (‖E‖ ^ 2 - P.c ^ 2 * ‖B‖ ^ 2) - wEffSq P E B p -
        2 * inner ℝ (quadR E (P.c • B) (betaVec P p)) (betaVec P p) := by
    rw [quadA_trace, norm_smul, Real.norm_eq_abs, abs_of_pos P.hc, mul_pow]
    rfl
  have hr (a : ℝ) (b v : Vec3) :
      diag3 (fun h => (a * inner ℝ b h) • v) = a * inner ℝ b v := by
    simp only [← smul_smul, diag3_smul, diag3_rank]
  have ht (a : ℝ) (b r : Vec3) :
      diag3 (fun h => (a * inner ℝ r (tangentB b h)) • b) =
        a * (inner ℝ r b * (1 - ‖b‖ ^ 2)) := by
    simp only [← smul_smul, diag3_smul, diag3_tangent_rank]
  unfold quadD
  simp only [sub_smul, diag3_smul, diag3_sub, diag3_add, diag3_tangent,
    hr, ht, ha, real_inner_self_eq_norm_sq, hn]
  exact quad_scalar (lorentzGamma P p) P.m P.c P.q P.τ₀
    (wEffSq P E B p) (‖E‖ ^ 2) (‖B‖ ^ 2)
    (inner ℝ (quadR E (P.c • B) (betaVec P p)) (betaVec P p))
    (lorentzGamma_pos P p) P.hm P.hc

private lemma precomp_fderiv {X Y Z : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {x : X} {f : X → Y} {g : Y → Z}
    {A : X →L[ℝ] Y} {L : Y →L[ℝ] Z}
    (hf : HasFDerivAt f A x) (hg : HasFDerivAt g L (f x)) :
    HasFDerivAt (fun y => g (f y)) (L.comp A) x :=
  hg.comp x hf

private lemma precomp_deriv {Y Z : Type*}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {s : ℝ} {f : ℝ → Y} {g : Y → Z}
    {v : Y} {L : Y →L[ℝ] Z}
    (hf : HasDerivAt f v s) (hg : HasFDerivAt g L (f s)) :
    HasDerivAt (fun u => g (f u)) (L v) s :=
  hg.comp_hasDerivAt s hf

private lemma total_split (F : Vec3 → ℝ → Vec3) (x v : Vec3) (t : ℝ)
    (hF : ContDiffAt ℝ 1 (fun z : Vec3 × ℝ => F z.1 z.2) (x, t)) :
    totalDerivField F x v t =
      fderiv ℝ (fun y => F y t) x v + timeDeriv F x t := by
  let G : Vec3 × ℝ → Vec3 := fun z => F z.1 z.2
  let L := fderiv ℝ G (x, t)
  have hL : HasFDerivAt G L (x, t) :=
    (hF.differentiableAt one_ne_zero).hasFDerivAt
  have hx : HasFDerivAt (fun y : Vec3 => (y, t))
      (ContinuousLinearMap.inl ℝ Vec3 ℝ) x := by
    simpa using! (hasFDerivAt_id x).prodMk (hasFDerivAt_const t x)
  have ht : HasDerivAt (fun u : ℝ => (x, u)) (0, 1) t := by
    simpa using (hasDerivAt_const t x).prodMk (hasDerivAt_id' t)
  have hspace := precomp_fderiv hx hL
  have htime := precomp_deriv ht hL
  have he : fderiv ℝ (fun y => F y t) x =
      L.comp (ContinuousLinearMap.inl ℝ Vec3 ℝ) :=
    hspace.fderiv
  have hd : timeDeriv F x t = L (0, 1) :=
    htime.deriv
  rw [he, hd]
  change L (v, 1) = L (v, 0) + L (0, 1)
  rw [← map_add]
  simp

private def derivD (P : PhysParams) (E B : Vec3 → ℝ → Vec3)
    (x p : Vec3) (t : ℝ) (h : Vec3) : Vec3 :=
  let b := betaVec P p
  let U := fderiv ℝ (fun y => E y t) x
  let W := fderiv ℝ (fun y => B y t) x
  (P.τ₀ * P.q) •
    (((1 / P.m) • U h +
      (momScale P * inner ℝ b h) • timeDeriv E x t) +
      (cross3 (momScale P • h)
          (P.c • (W (vVec P p) + timeDeriv B x t)) +
        cross3 (uVec P p)
          (P.c • W (P.c • betaScale P p • tangentB b h))))

private lemma deriv_force_eq (P : PhysParams) (E B : Vec3 → ℝ → Vec3)
    (x p : Vec3) (t : ℝ)
    (hE : ContDiffAt ℝ 1 (fun z : Vec3 × ℝ => E z.1 z.2) (x, t))
    (hB : ContDiffAt ℝ 1 (fun z : Vec3 × ℝ => B z.1 z.2) (x, t)) :
    F_LL_deriv P E B x p t =
      (P.τ₀ * P.q) •
        (((1 / P.m) • fderiv ℝ (fun y => E y t) x p +
          lorentzGamma P p • timeDeriv E x t) +
          cross3 (uVec P p)
            (P.c • (fderiv ℝ (fun y => B y t) x (vVec P p) + timeDeriv B x t))) := by
  have hg := (lorentzGamma_pos P p).ne'
  have hm := P.hm.ne'
  have hv : lorentzGamma P p • vVec P p = (1 / P.m) • p := by
    unfold vVec
    rw [smul_smul]
    congr 1
    field_simp
  unfold F_LL_deriv
  rw [total_split E x _ t hE, total_split B x _ t hB, ← smul_smul,
    smul_add (lorentzGamma P p), smul_add (lorentzGamma P p),
    ← map_smul, hv, map_smul, ← cross3_smul_left, ← u_eq_gamma_beta]

private lemma jet_deriv_force (P : PhysParams) (E B : Vec3 → ℝ → Vec3)
    (x p : Vec3) (t : ℝ)
    (hE : ContDiffAt ℝ 1 (fun z : Vec3 × ℝ => E z.1 z.2) (x, t))
    (hB : ContDiffAt ℝ 1 (fun z : Vec3 × ℝ => B z.1 z.2) (x, t)) :
    MomentumJet p (fun y => F_LL_deriv P E B x y t) (derivD P E B x p t) := by
  let U := fderiv ℝ (fun y => E y t) x
  let W := fderiv ℝ (fun y => B y t) x
  have he : (fun y => F_LL_deriv P E B x y t) =
      fun y => (P.τ₀ * P.q) •
        (((1 / P.m) • U y + lorentzGamma P y • timeDeriv E x t) +
          cross3 (uVec P y)
            (P.c • (W (vVec P y) + timeDeriv B x t))) :=
    funext fun y => deriv_force_eq P E B x y t hE hB
  rw [he]
  have ha := ((jet_id p).post U).scale (1 / P.m)
  have hb := (jet_gamma P p).smul (jet_const p (timeDeriv E x t))
  have hc := (((jet_velocity P p).post W).add
    (jet_const p (timeDeriv B x t))).scale P.c
  apply (((ha.add hb).add ((jet_u P p).cross hc)).scale
    (P.τ₀ * P.q)).replace
  intro h
  simp only [derivD, U, W, smul_zero, zero_add, add_zero]

private lemma deriv_trace (P : PhysParams) (E B : Vec3 → ℝ → Vec3)
    (x p : Vec3) (t : ℝ) :
    diag3 (derivD P E B x p t) =
      P.τ₀ * P.q *
        ((1 / P.m) * spatialDiv (fun y => E y t) x +
          momScale P * inner ℝ (betaVec P p) (timeDeriv E x t) -
          P.c / P.m * inner ℝ (betaVec P p)
            (spatialCurl (fun y => B y t) x)) := by
  let W := fderiv ℝ (fun y => B y t) x
  let b := betaVec P p
  let g := lorentzGamma P p
  have hm := P.hm.ne'
  have hc := P.hc.ne'
  have hg := (lorentzGamma_pos P p).ne'
  have he : diag3 (fun h => cross3 (uVec P p)
      (P.c • W (P.c • betaScale P p • tangentB b h))) =
      -(P.c / P.m * inner ℝ b (spatialCurl (fun y => B y t) x)) := by
    rw [u_eq_gamma_beta]
    simp only [W, b, map_smul, cross3_smul_right, cross3_smul_left,
      diag3_smul, diag3_cross_field]
    unfold betaScale momScale
    field_simp
  have hr : diag3 (fun h =>
      (momScale P * inner ℝ b h) • timeDeriv E x t) =
      momScale P * inner ℝ b (timeDeriv E x t) := by
    simp only [← smul_smul, diag3_smul, diag3_rank]
  have hz (v : Vec3) :
      diag3 (fun h => cross3 (momScale P • h) v) = 0 := by
    simp only [cross3_smul_left, diag3_smul, diag3_cross_const, mul_zero]
  dsimp only [b, W] at he hr
  unfold derivD
  simp only [diag3_smul, diag3_add, hz, he, hr, zero_add]
  rw [spatialDiv, trace_vec3]
  ring

private lemma divergence_identity (P : PhysParams)
    {E B : Vec3 → ℝ → Vec3} {ρ : Vec3 → ℝ → ℝ} {J : Vec3 → ℝ → Vec3}
    {x p : Vec3} {t : ℝ}
    (hE : ContDiffAt ℝ 1 (fun z : Vec3 × ℝ => E z.1 z.2) (x, t))
    (hB : ContDiffAt ℝ 1 (fun z : Vec3 × ℝ => B z.1 z.2) (x, t))
    (hM : SatisfiesMaxwellAt P E B ρ J x t) :
    div6D (V_LL P E B) (x, p) t =
      (P.τ₀ * P.q / (P.ε₀ * P.m)) * (ρ x t - inner ℝ (vVec P p) (J x t) / P.c ^ 2) -
      4 * P_rad P (E x t) (B x t) p / (lorentzGamma P p * P.m * P.c ^ 2) -
      (2 * P.τ₀ * P.q ^ 2 / (P.m ^ 2 * P.c ^ 2)) *
        ((P.c ^ 2 * ‖B x t‖ ^ 2 - ‖E x t‖ ^ 2) / lorentzGamma P p) := by
  have hl := (jet_lorentz P (E x t) (B x t) p).scale P.q
  have hd := jet_deriv_force P E B x p t hE hB
  have hq := jet_quad P (E x t) (B x t) p
  have hj := ((hl.add hd).add hq).diag
  have hs : LinearMap.trace ℝ Vec3
      (fderiv ℝ (fun y => (V_LL P E B (y, p) t).1) x).toLinearMap = 0 := by
    simp [V_LL]
  unfold div6D
  rw [hs, zero_add]
  change LinearMap.trace ℝ Vec3
    (fderiv ℝ (fun y => P.q • lorentzField P (E x t) (B x t) y +
      F_LL_deriv P E B x y t + F_LL_quad P (E x t) (B x t) y) p).toLinearMap = _
  rw [hj]
  simp only [diag3_add, diag3_smul, diag3_cross_tangent, mul_zero, zero_add,
    quad_trace, deriv_trace]
  rw [hM.1, hM.2.2.2, inner_sub_right, real_inner_smul_right,
    real_inner_smul_right, vVec_eq_c_smul_betaVec, real_inner_smul_left]
  have hm := P.hm.ne'
  have hc := P.hc.ne'
  have he := P.hε₀.ne'
  have hg := (lorentzGamma_pos P p).ne'
  unfold momScale
  field_simp
  ring

private def contractionCost (P : PhysParams) (E B p : Vec3) : ℝ :=
  4 * P_rad P E B p / (lorentzGamma P p * P.m * P.c ^ 2) +
    (2 * P.τ₀ * P.q ^ 2 / (P.m ^ 2 * P.c ^ 2)) *
      ((P.c ^ 2 * ‖B‖ ^ 2 - ‖E‖ ^ 2) / lorentzGamma P p)

private def parallelSq (P : PhysParams) (E B n : Vec3) : ℝ :=
  inner ℝ E n ^ 2 + P.c ^ 2 * inner ℝ B n ^ 2

private def transverseSq (P : PhysParams) (E B n : Vec3) : ℝ :=
  ‖E - inner ℝ E n • n‖ ^ 2 + P.c ^ 2 * ‖B - inner ℝ B n • n‖ ^ 2

private def boostDenom (g : ℝ) : ℝ :=
  2 * g ^ 2 - 1 + 2 * g * Real.sqrt (g ^ 2 - 1)

private lemma norm_add_real3 (u v : Vec3) :
    ‖u + v‖ ^ 2 = ‖u‖ ^ 2 + 2 * inner ℝ u v + ‖v‖ ^ 2 := by
  simp [norm_sq_vec3, inner_vec3]
  ring

private lemma norm_projection (u n : Vec3) (hn : ‖n‖ = 1) :
    ‖u - inner ℝ u n • n‖ ^ 2 = ‖u‖ ^ 2 - inner ℝ u n ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right,
    inner_sub_right, real_inner_smul_left, real_inner_smul_left,
    real_inner_smul_right, real_inner_smul_right,
    real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hn]
  have hcomm : inner ℝ n u = inner ℝ u n := real_inner_comm _ _
  rw [hcomm]
  ring

private lemma parallel_transverse (P : PhysParams) (E B n : Vec3) (hn : ‖n‖ = 1) :
    parallelSq P E B n + transverseSq P E B n =
      ‖E‖ ^ 2 + P.c ^ 2 * ‖B‖ ^ 2 := by
  unfold parallelSq transverseSq
  rw [norm_projection E n hn, norm_projection B n hn]
  ring

private lemma transverse_cross_bound (P : PhysParams) (E B n : Vec3) (hn : ‖n‖ = 1) :
    0 ≤ transverseSq P E B n + 2 * P.c * inner ℝ E (cross3 n B) := by
  have hc := norm_cross3_sq_add_inner_sq n B
  rw [hn, one_pow, one_mul] at hc
  have hcomm : inner ℝ n B = inner ℝ B n := real_inner_comm _ _
  rw [hcomm] at hc
  have h := sq_nonneg ‖E - inner ℝ E n • n + P.c • cross3 n B‖
  rw [norm_add_real3, inner_sub_left, real_inner_smul_left,
    real_inner_smul_right, real_inner_smul_right, inner_cross3_self_left,
    norm_smul, Real.norm_eq_abs, abs_of_pos P.hc, mul_pow] at h
  unfold transverseSq
  rw [norm_projection B n hn]
  nlinarith only [h, congrArg (fun x : ℝ => P.c ^ 2 * x) hc]

private lemma beta_along_axis (P : PhysParams) (p n : Vec3)
    (ha : p ≠ 0 → n = (betaMag P p)⁻¹ • betaVec P p) :
    betaVec P p =
      (Real.sqrt (lorentzGamma P p ^ 2 - 1) / lorentzGamma P p) • n := by
  have hr : Real.sqrt (lorentzGamma P p ^ 2 - 1) =
      lorentzGamma P p * betaMag P p := by
    rw [← norm_uVec_eq, ← norm_uVec_sq, Real.sqrt_sq (norm_nonneg _)]
  rw [hr]
  by_cases hp : p = 0
  · subst p
    simp [betaMag, betaVec, vVec]
  · have hg := (lorentzGamma_pos P p).ne'
    have hb := ((p_ne_zero_iff P p).mp hp).ne'
    rw [ha hp, smul_smul]
    rw [show lorentzGamma P p * betaMag P p / lorentzGamma P p *
        (betaMag P p)⁻¹ = 1 by field_simp, one_smul]

private lemma boost_denom_facts {g : ℝ} (hg : 1 ≤ g) :
    1 ≤ boostDenom g ∧
      (boostDenom g)⁻¹ = 2 * g ^ 2 - 1 - 2 * g * Real.sqrt (g ^ 2 - 1) := by
  have hgg : 0 ≤ g ^ 2 - 1 := by nlinarith
  have hgp : 0 ≤ g := by linarith
  have hr := Real.sq_sqrt hgg
  have hd : 1 ≤ boostDenom g := by
    unfold boostDenom
    have hp : 0 ≤ 2 * g * Real.sqrt (g ^ 2 - 1) := by positivity
    linarith
  refine ⟨hd, ?_⟩
  apply inv_eq_of_mul_eq_one_right
  unfold boostDenom
  linear_combination -4 * g ^ 2 * hr

private lemma boosted_field_formula (P : PhysParams) (E B p n : Vec3)
    (hn : ‖n‖ = 1)
    (ha : p ≠ 0 → n = (betaMag P p)⁻¹ • betaVec P p) :
    let g := lorentzGamma P p
    let r := Real.sqrt (g ^ 2 - 1)
    2 * g ^ 2 * wEffSq P E B p + P.c ^ 2 * ‖B‖ ^ 2 - ‖E‖ ^ 2 =
      parallelSq P E B n + (2 * g ^ 2 - 1) * transverseSq P E B n +
        4 * g * r * P.c * inner ℝ E (cross3 n B) := by
  let g := lorentzGamma P p
  let r := Real.sqrt (g ^ 2 - 1)
  have hg : 0 < g := lorentzGamma_pos P p
  have h1 : 1 ≤ g := one_le_lorentzGamma P p
  have hr : r ^ 2 = g ^ 2 - 1 := Real.sq_sqrt (by nlinarith)
  have hb : betaVec P p = (r / g) • n := beta_along_axis P p n ha
  have hc := norm_cross3_sq_add_inner_sq n B
  rw [hn, one_pow, one_mul] at hc
  have hcomm : inner ℝ n B = inner ℝ B n := real_inner_comm _ _
  rw [hcomm] at hc
  have hx : ‖cross3 n B‖ ^ 2 = ‖B‖ ^ 2 - inner ℝ B n ^ 2 := by
    linarith
  have hw : g ^ 2 * wEffSq P E B p =
      g ^ 2 * ‖E‖ ^ 2 + 2 * g * r * P.c * inner ℝ E (cross3 n B) +
        r ^ 2 * (P.c ^ 2 * ‖cross3 n B‖ ^ 2 - inner ℝ E n ^ 2) := by
    unfold wEffSq lorentzField
    rw [hb, cross3_smul_left, cross3_smul_right, smul_smul,
      norm_add_real3, real_inner_smul_right, real_inner_smul_right,
      norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    field_simp
    ring
  change 2 * g ^ 2 * wEffSq P E B p + P.c ^ 2 * ‖B‖ ^ 2 - ‖E‖ ^ 2 =
    parallelSq P E B n + (2 * g ^ 2 - 1) * transverseSq P E B n +
      4 * g * r * P.c * inner ℝ E (cross3 n B)
  rw [mul_assoc 2 (g ^ 2), hw, hx, hr]
  unfold parallelSq transverseSq
  rw [norm_projection E n hn, norm_projection B n hn]
  ring

private lemma boosted_field_lower (P : PhysParams) (E B p n : Vec3)
    (hn : ‖n‖ = 1)
    (ha : p ≠ 0 → n = (betaMag P p)⁻¹ • betaVec P p) :
    parallelSq P E B n + transverseSq P E B n / boostDenom (lorentzGamma P p) ≤
      2 * lorentzGamma P p ^ 2 * wEffSq P E B p +
        P.c ^ 2 * ‖B‖ ^ 2 - ‖E‖ ^ 2 := by
  have h := boosted_field_formula P E B p n hn ha
  dsimp only at h
  rw [h, div_eq_mul_inv, (boost_denom_facts (one_le_lorentzGamma P p)).2]
  have hg := lorentzGamma_pos P p
  have hp := mul_nonneg
    (show 0 ≤ 2 * lorentzGamma P p * Real.sqrt (lorentzGamma P p ^ 2 - 1) by
      positivity)
    (transverse_cross_bound P E B n hn)
  linarith only [hp]

private lemma contraction_factor (P : PhysParams) (E B p : Vec3) :
    contractionCost P E B p =
      (2 * P.τ₀ * P.q ^ 2 / (P.m ^ 2 * P.c ^ 2 * lorentzGamma P p)) *
        (2 * lorentzGamma P p ^ 2 * wEffSq P E B p +
          P.c ^ 2 * ‖B‖ ^ 2 - ‖E‖ ^ 2) := by
  have hm := P.hm.ne'
  have hc := P.hc.ne'
  have hg := (lorentzGamma_pos P p).ne'
  unfold contractionCost P_rad
  field_simp
  ring

private lemma contraction_factor_pos (P : PhysParams) (p : Vec3) :
    0 < 2 * P.τ₀ * P.q ^ 2 / (P.m ^ 2 * P.c ^ 2 * lorentzGamma P p) := by
  have hτ := P.τ₀_pos
  have hq := P.hq
  have hm := P.hm
  have hc := P.hc
  have hg := lorentzGamma_pos P p
  positivity

private lemma contraction_lower (P : PhysParams) (E B p n : Vec3)
    (hn : ‖n‖ = 1)
    (ha : p ≠ 0 → n = (betaMag P p)⁻¹ • betaVec P p) :
    (2 * P.τ₀ * P.q ^ 2 / (P.m ^ 2 * P.c ^ 2 * lorentzGamma P p)) *
      (parallelSq P E B n + transverseSq P E B n / boostDenom (lorentzGamma P p)) ≤
        contractionCost P E B p := by
  rw [contraction_factor]
  exact mul_le_mul_of_nonneg_left (boosted_field_lower P E B p n hn ha)
    (contraction_factor_pos P p).le

private lemma contraction_signs (P : PhysParams) (E B p n : Vec3)
    (hn : ‖n‖ = 1)
    (ha : p ≠ 0 → n = (betaMag P p)⁻¹ • betaVec P p) :
    0 ≤ contractionCost P E B p ∧
      ((E ≠ 0 ∨ B ≠ 0) → 0 < contractionCost P E B p) := by
  let a := parallelSq P E B n
  let b := transverseSq P E B n
  let d := boostDenom (lorentzGamma P p)
  have hd : 1 ≤ d := (boost_denom_facts (one_le_lorentzGamma P p)).1
  have hd' : 0 < d := by linarith
  have ha' : 0 ≤ a := by unfold a parallelSq; positivity
  have hb' : 0 ≤ b := by unfold b transverseSq; positivity
  have hf : 0 ≤ a + b / d := by positivity
  have hlow := contraction_lower P E B p n hn ha
  have hk := contraction_factor_pos P p
  constructor
  · exact le_trans (mul_nonneg hk.le hf) hlow
  · intro hne
    have hsum : 0 < a + b := by
      change 0 < parallelSq P E B n + transverseSq P E B n
      rw [parallel_transverse P E B n hn]
      have hc := P.hc
      rcases hne with he | hb
      · have he' := norm_pos_iff.mpr he
        positivity
      · have hb'' := norm_pos_iff.mpr hb
        positivity
    have hf' : 0 < a + b / d := by
      rcases lt_or_eq_of_le ha' with hpa | hza
      · exact add_pos_of_pos_of_nonneg hpa (div_nonneg hb' hd'.le)
      · have hpb : 0 < b := by linarith
        exact add_pos_of_nonneg_of_pos ha' (div_pos hpb hd')
    exact lt_of_lt_of_le (mul_pos hk hf') hlow

private lemma axis_exists (P : PhysParams) (p : Vec3) :
    ∃ n : Vec3, ‖n‖ = 1 ∧ (p ≠ 0 → n = (betaMag P p)⁻¹ • betaVec P p) := by
  by_cases hp : p = 0
  · refine ⟨eX, ?_, fun h => (h hp).elim⟩
    have hs : ‖eX‖ ^ 2 = 1 := by simp [norm_sq_vec3, eX]
    nlinarith [norm_nonneg eX]
  · have hb := (p_ne_zero_iff P p).mp hp
    refine ⟨(betaMag P p)⁻¹ • betaVec P p, ?_, fun _ => rfl⟩
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hb)]
    change (betaMag P p)⁻¹ * betaMag P p = 1
    exact inv_mul_cancel₀ hb.ne'

private lemma contraction_nonneg (P : PhysParams) (E B p : Vec3) :
    0 ≤ contractionCost P E B p := by
  obtain ⟨n, hn, ha⟩ := axis_exists P p
  exact (contraction_signs P E B p n hn ha).1

private lemma source_prefactor_pos (P : PhysParams) :
    0 < P.τ₀ / (P.ε₀ * P.m) :=
  div_pos P.τ₀_pos (mul_pos P.hε₀ P.hm)

private lemma source_sign (P : PhysParams) (ρ d : ℝ) (v j : Vec3)
    (h : 0 < P.τ₀ * P.q / (P.ε₀ * P.m) *
        (ρ - inner ℝ v j / P.c ^ 2) - d)
    (hd : 0 ≤ d) :
    0 < P.q * (ρ - inner ℝ v j / P.c ^ 2) := by
  have hs : 0 < (P.τ₀ / (P.ε₀ * P.m)) *
      (P.q * (ρ - inner ℝ v j / P.c ^ 2)) := by
    rw [show P.τ₀ / (P.ε₀ * P.m) * (P.q * (ρ - inner ℝ v j / P.c ^ 2)) =
      P.τ₀ * P.q / (P.ε₀ * P.m) * (ρ - inner ℝ v j / P.c ^ 2) by ring]
    linarith
  exact pos_of_mul_pos_right hs (source_prefactor_pos P).le

private lemma source_velocity_factor (P : PhysParams) (p v : Vec3) (hv : ‖v‖ ≤ P.c) :
    0 < 1 - inner ℝ (vVec P p) v / P.c ^ 2 := by
  have hvel : ‖vVec P p‖ < P.c := by
    rw [norm_vVec_eq]
    simpa using mul_lt_mul_of_pos_left (betaMag_lt_one P p) P.hc
  have hdot : inner ℝ (vVec P p) v < P.c ^ 2 := by
    calc
      inner ℝ (vVec P p) v ≤ ‖vVec P p‖ * ‖v‖ := by
        apply (le_abs_self _).trans
        rw [← Real.norm_eq_abs]
        exact norm_inner_le_norm _ _
      _ ≤ ‖vVec P p‖ * P.c := mul_le_mul_of_nonneg_left hv (norm_nonneg _)
      _ < P.c * P.c := mul_lt_mul_of_pos_right hvel P.hc
      _ = P.c ^ 2 := (sq P.c).symm
  have hc := P.hc
  exact sub_pos.mpr ((div_lt_one (by positivity : 0 < P.c ^ 2)).mpr hdot)

private lemma moving_source_neg (P : PhysParams) (p v : Vec3) (ρ : ℝ)
    (hv : ‖v‖ ≤ P.c) (hq : P.q * ρ < 0) :
    P.τ₀ * P.q / (P.ε₀ * P.m) *
      (ρ - inner ℝ (vVec P p) (ρ • v) / P.c ^ 2) < 0 := by
  rw [real_inner_smul_right]
  have h := mul_neg_of_pos_of_neg (source_prefactor_pos P)
    (mul_neg_of_neg_of_pos hq (source_velocity_factor P p v hv))
  convert h using 1
  ring

private abbrev Phase := Vec3 × Vec3

private def magneticV (P : PhysParams) (B : Vec3 → Vec3) (s : ℝ) (z : Phase) : Phase :=
  V_LL P (fun _ _ => 0) (fun y _ => B y) z s

private lemma magnetic_maxwell (P : PhysParams) (B : Vec3 → Vec3) (x : Vec3) (s : ℝ)
    (hB : spatialDiv B x = 0 ∧ spatialCurl B x = 0) :
    SatisfiesMaxwellAt P (fun _ _ => 0) (fun y _ => B y)
      (fun _ _ => 0) (fun _ _ => 0) x s := by
  have hcurl : spatialCurl (fun _ : Vec3 => (0 : Vec3)) x = 0 := by
    ext i
    fin_cases i <;> simp [spatialCurl]
  refine ⟨?_, hB.1, ?_, ?_⟩
  · simp [spatialDiv]
  · simp [timeDeriv, hcurl]
  · simp [timeDeriv, hB.2]

private lemma magnetic_field_smooth {B : Vec3 → Vec3} {x : Vec3} {s : ℝ}
    (hB : ContDiffAt ℝ 2 B x) :
    ContDiffAt ℝ 2 (fun z : Vec3 × ℝ => B z.1) (x, s) :=
  hB.comp (x, s) contDiffAt_fst

private lemma magnetic_divergence (P : PhysParams) (B : Vec3 → Vec3) (z : Phase) (s : ℝ)
    (hB : ContDiffAt ℝ 2 B z.1)
    (hM : spatialDiv B z.1 = 0 ∧ spatialCurl B z.1 = 0) :
    div6D (V_LL P (fun _ _ => 0) (fun y _ => B y)) z s =
      -4 * P_rad P 0 (B z.1) z.2 / (lorentzGamma P z.2 * P.m * P.c ^ 2) -
        (2 * P.τ₀ * P.q ^ 2 / P.m ^ 2) * (‖B z.1‖ ^ 2 / lorentzGamma P z.2) := by
  have hb : ContDiffAt ℝ 1 (fun w : Vec3 × ℝ => B w.1) (z.1, s) :=
    (magnetic_field_smooth hB).of_le (by norm_num)
  have hd := divergence_identity P (p := z.2)
    (E := fun _ _ => 0) (B := fun y _ => B y)
    (ρ := fun _ _ => 0) (J := fun _ _ => 0)
    (x := z.1) (t := s) contDiffAt_const hb (magnetic_maxwell P B z.1 s hM)
  rw [show z = (z.1, z.2) from rfl] at *
  rw [hd]
  simp only [inner_zero_right, zero_div, sub_zero, mul_zero, zero_sub,
    norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
  have hm := P.hm.ne'
  have hc := P.hc.ne'
  have hg := (lorentzGamma_pos P z.2).ne'
  field_simp

private lemma magnetic_power_identity (P : PhysParams) (B : Vec3 → Vec3)
    (z : Phase) (s : ℝ) :
    inner ℝ (betaVec P z.2) (magneticV P B s z).2 / (P.m * P.c) =
      -P_rad P 0 (B z.1) z.2 / (P.m * P.c ^ 2) := by
  let b := betaVec P z.2
  let C := P.c • B z.1
  let g := lorentzGamma P z.2
  have hg : 0 < g := lorentzGamma_pos P z.2
  have hn : inner ℝ b b = 1 - g⁻¹ ^ 2 := by
    rw [real_inner_self_eq_norm_sq]
    exact betaMag_sq P z.2
  have hx : inner ℝ b (cross3 (cross3 b C) C) = -‖cross3 b C‖ ^ 2 := by
    rw [inner_cross3_cycle, cross3_anticomm C b, inner_neg_right,
      real_inner_self_eq_norm_sq]
  have hw : wEffSq P 0 (B z.1) z.2 = ‖cross3 b C‖ ^ 2 := by
    simp [wEffSq, lorentzField, b, C]
  have he : totalDerivField (fun _ _ => 0) z.1 (vVec P z.2) s = 0 := by
    simp [totalDerivField]
  change inner ℝ b (P.q • lorentzField P 0 (B z.1) z.2 +
    F_LL_deriv P (fun _ _ => 0) (fun y _ => B y) z.1 z.2 s +
    F_LL_quad P 0 (B z.1) z.2) / (P.m * P.c) = _
  unfold F_LL_deriv F_LL_quad P_rad
  rw [he, hw]
  change inner ℝ b (P.q • (0 + cross3 b C) +
    (P.τ₀ * P.q * g) •
      (0 + cross3 b (P.c • totalDerivField (fun y _ => B y) z.1 (vVec P z.2) s)) +
    (P.τ₀ * (P.q ^ 2 / (P.m * P.c))) •
      (inner ℝ (0 : Vec3) b • (0 : Vec3) + cross3 (0 + cross3 b C) C -
        (g ^ 2 * ‖cross3 b C‖ ^ 2) • b)) / (P.m * P.c) =
    -(P.τ₀ * (P.q ^ 2 / P.m) * g ^ 2 * ‖cross3 b C‖ ^ 2) / (P.m * P.c ^ 2)
  simp only [zero_add, smul_zero, inner_add_right, inner_sub_right,
    real_inner_smul_right, inner_cross3_self_left, hx, hn, mul_zero]
  have hm := P.hm.ne'
  have hc := P.hc.ne'
  field_simp
  ring

private lemma magnetic_gamma_deriv (P : PhysParams) (B : Vec3 → Vec3)
    {z : ℝ → Phase} {s : ℝ}
    (hz : HasDerivAt z (magneticV P B s (z s)) s) :
    HasDerivAt (fun u => lorentzGamma P (z u).2)
      (-P_rad P 0 (B (z s).1) (z s).2 / (P.m * P.c ^ 2)) s := by
  have hp : HasDerivAt (fun u => (z u).2) (magneticV P B s (z s)).2 s := by
    exact (ContinuousLinearMap.snd ℝ Vec3 Vec3).hasFDerivAt.comp_hasDerivAt s hz
  have hg := hasDerivWithinAt_lorentzGamma P (hp.hasDerivWithinAt (s := Set.univ))
  rw [← magnetic_power_identity P B (z s) s]
  exact hg.hasDerivAt Filter.univ_mem

private lemma magnetic_differentiable (P : PhysParams) (B : Vec3 → Vec3)
    (z : Phase) (s : ℝ) (hB : ContDiffAt ℝ 2 B z.1) :
    DifferentiableAt ℝ (magneticV P B s) z := by
  have hb : DifferentiableAt ℝ B z.1 := hB.differentiableAt (by norm_num)
  have hjoint : ContDiffAt ℝ 2 (fun w : Vec3 × ℝ => B w.1) (z.1, s) :=
    magnetic_field_smooth hB
  have hd : ContDiffAt ℝ 1
      (fderiv ℝ (fun w : Vec3 × ℝ => B w.1)) (z.1, s) :=
    hjoint.fderiv_right (by norm_num)
  have hd' := hd.differentiableAt one_ne_zero
  have hx : DifferentiableAt ℝ (fun w : Phase => w.1) z := by fun_prop
  have hp : DifferentiableAt ℝ (fun w : Phase => w.2) z := by fun_prop
  have dc (a : ℝ) : DifferentiableAt ℝ (fun _ : Phase => a) z :=
    differentiableAt_const _
  have hE : DifferentiableAt ℝ (fun _ : Phase => (0 : Vec3)) z :=
    differentiableAt_const _
  have hv := (precomp_fderiv hp.hasFDerivAt
    (jet_velocity P z.2).1.hasFDerivAt).differentiableAt
  have hβ := (precomp_fderiv hp.hasFDerivAt
    (jet_beta P z.2).1.hasFDerivAt).differentiableAt
  have hg := (precomp_fderiv hp.hasFDerivAt
    (jet_gamma P z.2).1.hasFDerivAt).differentiableAt
  have hC := (dc P.c).smul
    (precomp_fderiv hx.hasFDerivAt hb.hasFDerivAt).differentiableAt
  have hcross {a b : Phase → Vec3}
      (ha : DifferentiableAt ℝ a z) (hb' : DifferentiableAt ℝ b z) :
      DifferentiableAt ℝ (fun w => cross3 (a w) (b w)) z :=
    (crossCLM.differentiableAt.comp z ha).clm_apply hb'
  have hL : DifferentiableAt ℝ
      (fun w : Phase => lorentzField P 0 (B w.1) w.2) z :=
    hE.add (hcross hβ hC)
  have hw : DifferentiableAt ℝ
      (fun w : Phase => wEffSq P 0 (B w.1) w.2) z := by
    unfold wEffSq
    simp only [← real_inner_self_eq_norm_sq]
    exact (hL.inner ℝ hL).sub ((hE.inner ℝ hβ).pow 2)
  have hEt : DifferentiableAt ℝ
      (fun w : Phase =>
        totalDerivField (fun _ _ => 0) w.1 (vVec P w.2) s) z := by
    have he (x v : Vec3) :
        totalDerivField (fun _ _ => 0) x v s = 0 := by
      simp [totalDerivField]
    simp only [he]
    exact hE
  have hBt : DifferentiableAt ℝ
      (fun w : Phase =>
        totalDerivField (fun y _ => B y) w.1 (vVec P w.2) s) z := by
    have hi := hx.prodMk (dc s)
    have hf := precomp_fderiv hi.hasFDerivAt hd'.hasFDerivAt
    exact hf.differentiableAt.clm_apply (hv.prodMk (dc 1))
  have hder := ((dc (P.τ₀ * P.q)).mul hg).smul
    (hEt.add (hcross hβ ((dc P.c).smul hBt)))
  have hquad := (dc (P.τ₀ * (P.q ^ 2 / (P.m * P.c)))).smul
    ((((hE.inner ℝ hβ).smul hE).add (hcross hL hC)).sub
      (((hg.pow 2).mul hw).smul hβ))
  exact hv.prodMk ((((dc P.q).smul hL).add hder).add hquad)

private lemma trace_phase (L : Phase →L[ℝ] Phase) :
    LinearMap.trace ℝ Phase L.toLinearMap =
      LinearMap.trace ℝ Vec3
        (((ContinuousLinearMap.fst ℝ Vec3 Vec3).comp
          (L.comp (ContinuousLinearMap.inl ℝ Vec3 Vec3))).toLinearMap) +
      LinearMap.trace ℝ Vec3
        (((ContinuousLinearMap.snd ℝ Vec3 Vec3).comp
          (L.comp (ContinuousLinearMap.inr ℝ Vec3 Vec3))).toLinearMap) := by
  let i : Vec3 →ₗ[ℝ] Phase := (ContinuousLinearMap.inl ℝ Vec3 Vec3).toLinearMap
  let j : Vec3 →ₗ[ℝ] Phase := (ContinuousLinearMap.inr ℝ Vec3 Vec3).toLinearMap
  let f : Phase →ₗ[ℝ] Vec3 := (ContinuousLinearMap.fst ℝ Vec3 Vec3).toLinearMap
  let g : Phase →ₗ[ℝ] Vec3 := (ContinuousLinearMap.snd ℝ Vec3 Vec3).toLinearMap
  have he : L.toLinearMap =
      (L.toLinearMap.comp i).comp f + (L.toLinearMap.comp j).comp g := by
    apply LinearMap.ext
    intro z
    change L z = L (z.1, 0) + L (0, z.2)
    rw [← map_add]
    simp
  calc
    LinearMap.trace ℝ Phase L.toLinearMap =
        LinearMap.trace ℝ Phase
          ((L.toLinearMap.comp i).comp f + (L.toLinearMap.comp j).comp g) :=
      congrArg (LinearMap.trace ℝ Phase) he
    _ = _ := by
      rw [map_add]
      apply congrArg₂ (· + ·)
      · exact LinearMap.trace_comp_comm' (R := ℝ)
          (f := f) (g := L.toLinearMap.comp i)
      · exact LinearMap.trace_comp_comm' (R := ℝ)
          (f := g) (g := L.toLinearMap.comp j)

private lemma phase_divergence (V : Phase → ℝ → Phase) (z : Phase) (s : ℝ)
    (hV : DifferentiableAt ℝ (fun y => V y s) z) :
    LinearMap.trace ℝ Phase (fderiv ℝ (fun y => V y s) z).toLinearMap =
      div6D V z s := by
  rcases z with ⟨x, p⟩
  let L := fderiv ℝ (fun y => V y s) (x, p)
  have hx : HasFDerivAt (fun y : Vec3 => (y, p))
      (ContinuousLinearMap.inl ℝ Vec3 Vec3) x := by
    simpa using! (hasFDerivAt_id x).prodMk (hasFDerivAt_const p x)
  have hp : HasFDerivAt (fun y : Vec3 => (x, y))
      (ContinuousLinearMap.inr ℝ Vec3 Vec3) p := by
    simpa using! (hasFDerivAt_const x p).prodMk (hasFDerivAt_id p)
  have hL : HasFDerivAt (fun y => V y s) L (x, p) := hV.hasFDerivAt
  have hLx := precomp_fderiv hx hL
  have hLp := precomp_fderiv hp hL
  have ha : fderiv ℝ (fun y => (V (y, p) s).1) x =
      (ContinuousLinearMap.fst ℝ Vec3 Vec3).comp
        (L.comp (ContinuousLinearMap.inl ℝ Vec3 Vec3)) :=
    ((ContinuousLinearMap.fst ℝ Vec3 Vec3).hasFDerivAt.comp x hLx).fderiv
  have hb : fderiv ℝ (fun y => (V (x, y) s).2) p =
      (ContinuousLinearMap.snd ℝ Vec3 Vec3).comp
        (L.comp (ContinuousLinearMap.inr ℝ Vec3 Vec3)) :=
    ((ContinuousLinearMap.snd ℝ Vec3 Vec3).hasFDerivAt.comp p hLp).fderiv
  unfold div6D
  dsimp only
  rw [ha, hb]
  exact trace_phase L

private lemma variational_equation
    (Φ : ℝ → Phase → Phase) (z₀ : Phase) (s : ℝ) (V : Phase → Phase)
    (hΦ : ContDiffAt ℝ 2 (Function.uncurry Φ) (s, z₀))
    (hV : DifferentiableAt ℝ V (Φ s z₀))
    (hode : ∀ᶠ z in 𝓝 z₀, HasDerivAt (fun u => Φ u z) (V (Φ s z)) s) :
    HasDerivAt (fun u => fderiv ℝ (Φ u) z₀)
      ((fderiv ℝ V (Φ s z₀)).comp (fderiv ℝ (Φ s) z₀)) s := by
  let F := Function.uncurry Φ
  let D := fderiv ℝ F
  let H := fderiv ℝ D (s, z₀)
  let i := ContinuousLinearMap.inr ℝ ℝ Phase
  let e : ℝ × Phase := (1, 0)
  have hD₁ : ContDiffAt ℝ 1 D (s, z₀) :=
    hΦ.fderiv_right (by norm_num)
  have hD : HasFDerivAt D H (s, z₀) :=
    (hD₁.differentiableAt one_ne_zero).hasFDerivAt
  have hsym : ∀ a b : ℝ × Phase, H a b = H b a :=
    hΦ.isSymmSndFDerivAt (by norm_num)
  have hnear : ∀ᶠ w in 𝓝 (s, z₀), DifferentiableAt ℝ F w := by
    filter_upwards [hΦ.eventually (by norm_num)] with w hw
    exact hw.differentiableAt (by norm_num)
  have ht (z : Phase) : HasDerivAt (fun u : ℝ => (u, z)) e s := by
    exact (hasDerivAt_id' s).prodMk (hasDerivAt_const s z)
  have hx (u : ℝ) : HasFDerivAt (fun z : Phase => (u, z)) i z₀ := by
    simpa [i] using! (hasFDerivAt_const u z₀).prodMk (hasFDerivAt_id z₀)
  have hslice (u : ℝ) (hu : DifferentiableAt ℝ F (u, z₀)) :
      HasFDerivAt (Φ u) ((D (u, z₀)).comp i) z₀ :=
    hu.hasFDerivAt.comp z₀ (hx u)
  have htime : HasDerivAt (fun u => fderiv ℝ (Φ u) z₀)
      ((H e).comp i) s := by
    have haux : HasDerivAt (fun u => (D (u, z₀)).comp i)
        ((H e).comp i) s := by
      simpa [Function.comp_def] using!
        (hD.comp_hasDerivAt s (ht z₀)).clm_comp (hasDerivAt_const s i)
    apply haux.congr_of_eventuallyEq
    filter_upwards [(ht z₀).continuousAt.eventually hnear] with u hu
    exact (hslice u hu).fderiv
  have hΦs : HasFDerivAt (Φ s) (fderiv ℝ (Φ s) z₀) z₀ :=
    (hslice s hnear.self_of_nhds).differentiableAt.hasFDerivAt
  have hv : HasFDerivAt (fun z => V (Φ s z))
      ((fderiv ℝ V (Φ s z₀)).comp (fderiv ℝ (Φ s) z₀)) z₀ :=
    hV.hasFDerivAt.comp z₀ hΦs
  have hdt : HasFDerivAt (fun z => D (s, z) e)
      ((fderiv ℝ V (Φ s z₀)).comp (fderiv ℝ (Φ s) z₀)) z₀ := by
    apply hv.congr_of_eventuallyEq
    filter_upwards [hode, (hx s).continuousAt.eventually hnear] with z ho hz
    have hc := precomp_deriv (ht z) hz.hasFDerivAt
    exact hc.unique ho
  have he : HasFDerivAt (fun _ : Phase => e)
      (0 : Phase →L[ℝ] (ℝ × Phase)) z₀ :=
    hasFDerivAt_const _ _
  have hmix := (hD.comp z₀ (hx s)).clm_apply he
  have heq : (H e).comp i =
      (fderiv ℝ V (Φ s z₀)).comp (fderiv ℝ (Φ s) z₀) := by
    rw [hdt.unique hmix]
    apply ContinuousLinearMap.ext
    intro v
    simpa using! hsym e (i v)
  rw [← heq]
  exact htime

private lemma scalar_prod_diff {X ι : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    (t : Finset ι) (a : ι → X → ℝ) (x : X)
    (ha : ∀ i, DifferentiableAt ℝ (a i) x) :
    DifferentiableAt ℝ (fun y => ∏ i ∈ t, a i y) x := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty]
    exact differentiableAt_const _
  | @insert i t hi ih =>
    simp only [Finset.prod_insert hi]
    exact (ha i).mul ih

private lemma scalar_sum_diff {X ι : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    (t : Finset ι) (a : ι → X → ℝ) (x : X)
    (ha : ∀ i, DifferentiableAt ℝ (a i) x) :
    DifferentiableAt ℝ (fun y => ∑ i ∈ t, a i y) x := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact differentiableAt_const _
  | @insert i t hi ih =>
    simp only [Finset.sum_insert hi]
    exact (ha i).add ih

private lemma phase_det_diff (M : Phase →L[ℝ] Phase) :
    DifferentiableAt ℝ
      (fun L : Phase →L[ℝ] Phase => LinearMap.det L.toLinearMap) M := by
  classical
  let b := Module.finBasis ℝ Phase
  simp only [← LinearMap.det_toMatrix b, Matrix.det_apply']
  apply scalar_sum_diff
  intro σ
  apply DifferentiableAt.mul
  · exact differentiableAt_const _
  · apply scalar_prod_diff
    intro j
    have he : DifferentiableAt ℝ
        (fun L : Phase →L[ℝ] Phase => L (b j)) M :=
      differentiableAt_id.clm_apply (differentiableAt_const _)
    simp only [LinearMap.toMatrix_apply]
    exact (b.coord (σ j)).toContinuousLinearMap.differentiableAt.comp M he

private lemma prod_deriv_at_ones {ι : Type*}
    (t : Finset ι) (a : ι → ℝ → ℝ) (d : ι → ℝ) (s : ℝ)
    (ha : ∀ i, HasDerivAt (a i) (d i) s)
    (hone : ∀ i, a i s = 1) :
    HasDerivAt (fun u => ∏ i ∈ t, a i u) (∑ i ∈ t, d i) s := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty, Finset.sum_empty]
    exact hasDerivAt_const _ _
  | @insert i t hi ih =>
    simp only [Finset.prod_insert hi, Finset.sum_insert hi]
    simpa only [hone, Finset.prod_const_one, mul_one, one_mul] using!
      (ha i).mul ih

private lemma det_identity_line {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (s : ℝ) :
    HasDerivAt (fun u : ℝ => (1 + (u - s) • A).det) A.trace s := by
  classical
  let a (σ : Equiv.Perm ι) (i : ι) (u : ℝ) :=
    (1 + (u - s) • A) (σ i) i
  have ha (σ : Equiv.Perm ι) (i : ι) :
      HasDerivAt (a σ i) (A (σ i) i) s := by
    simpa [a, Matrix.one_apply] using!
      (((hasDerivAt_id' s).sub_const s).mul_const (A (σ i) i)).const_add
        ((1 : Matrix ι ι ℝ) (σ i) i)
  have hp (σ : Equiv.Perm ι) :
      HasDerivAt (fun u => ∏ i, a σ i u)
        (if σ = 1 then A.trace else 0) s := by
    by_cases hσ : σ = 1
    · subst σ
      simp only [↓reduceIte]
      exact prod_deriv_at_ones Finset.univ (a 1) (fun i => A i i) s
        (ha 1) (by
          intro i
          change (1 + (s - s) • A) i i = 1
          rw [sub_self, zero_smul, add_zero]
          simp)
    · simp only [hσ, ↓reduceIte]
      obtain ⟨i, hi⟩ : ∃ i, σ i ≠ i := by
        by_contra! h
        exact hσ (Equiv.ext h)
      let t := Finset.univ.erase i
      have hj : σ i ∈ t := Finset.mem_erase.mpr ⟨hi, Finset.mem_univ _⟩
      have hj' : σ (σ i) ≠ σ i := fun h => hi (σ.injective h)
      have hi0 : a σ i s = 0 := by simp [a, Matrix.one_apply, hi]
      have hj0 : a σ (σ i) s = 0 := by simp [a, Matrix.one_apply, hj']
      have hr := scalar_prod_diff (t.erase (σ i)) (a σ) s
        (fun k => (ha σ k).differentiableAt)
      have he : (fun u => ∏ k, a σ k u) =
          (fun u => a σ i u *
            (a σ (σ i) u * ∏ k ∈ t.erase (σ i), a σ k u)) := by
        funext u
        rw [Finset.mul_prod_erase t (fun k => a σ k u) hj]
        exact (Finset.mul_prod_erase Finset.univ (fun k => a σ k u)
          (Finset.mem_univ i)).symm
      rw [he]
      simpa only [Pi.mul_apply, hi0, hj0, zero_mul, mul_zero, add_zero] using!
        (ha σ i).mul ((ha σ (σ i)).mul hr.hasDerivAt)
  have hsum (w : Equiv.Perm ι → ℝ) :
      HasDerivAt (fun u => ∑ σ, w σ * ∏ i, a σ i u) (w 1 * A.trace) s := by
    have hd := HasDerivAt.fun_sum
      (u := Finset.univ)
      (A := fun σ u => w σ * ∏ i, a σ i u)
      (A' := fun σ => w σ * (if σ = 1 then A.trace else 0))
      (x := s) (fun σ _ => (hp σ).const_mul (w σ))
    simpa [mul_ite] using! hd
  simpa [Matrix.det_apply', a] using!
    hsum (fun σ => ((Equiv.Perm.sign σ : ℤ) : ℝ))

private lemma determinant_variation
    (M : ℝ → Phase →L[ℝ] Phase) (A : Phase →L[ℝ] Phase) (s : ℝ)
    (hM : HasDerivAt M (A.comp (M s)) s) :
    HasDerivAt (fun u => LinearMap.det (M u).toLinearMap)
      (LinearMap.trace ℝ Phase A.toLinearMap * LinearMap.det (M s).toLinearMap) s := by
  classical
  let b := Module.finBasis ℝ Phase
  let D := fun L : Phase →L[ℝ] Phase => LinearMap.det L.toLinearMap
  let N := fun u : ℝ =>
    (ContinuousLinearMap.id ℝ Phase + (u - s) • A).comp (M s)
  have hn : N s = M s := by
    apply ContinuousLinearMap.ext
    intro v
    change M s v + (s - s) • (A (M s v)) = M s v
    simp
  have hdN : HasDerivAt N (A.comp (M s)) s := by
    have h := ((((hasDerivAt_id' s).sub_const s).smul_const A).const_add
      (ContinuousLinearMap.id ℝ Phase)).clm_comp (hasDerivAt_const s (M s))
    simpa [N] using! h
  have he (u : ℝ) : D (N u) =
      (1 + (u - s) • LinearMap.toMatrix b b A.toLinearMap).det *
        D (M s) := by
    change LinearMap.det
      (((LinearMap.id : Module.End ℝ Phase) + (u - s) • A.toLinearMap) *
        (M s).toLinearMap) = _
    rw [map_mul, ← LinearMap.det_toMatrix b
      ((LinearMap.id : Module.End ℝ Phase) + (u - s) • A.toLinearMap),
      map_add, map_smul, LinearMap.toMatrix_id]
  have hline : HasDerivAt (fun u => D (N u))
      (LinearMap.trace ℝ Phase A.toLinearMap * D (M s)) s := by
    simp only [he, LinearMap.trace_eq_matrix_trace
      (R := ℝ) (M := Phase) (b := b)]
    exact (det_identity_line (LinearMap.toMatrix b b A.toLinearMap) s).mul_const
      (D (M s))
  have hD : HasFDerivAt D (fderiv ℝ D (M s)) (M s) :=
    (phase_det_diff (M s)).hasFDerivAt
  have hDN : HasFDerivAt D (fderiv ℝ D (M s)) (N s) := by
    rw [hn]
    exact hD
  have hval := (hDN.comp_hasDerivAt s hdN).unique hline
  change HasDerivAt (fun u => D (M u))
    (LinearMap.trace ℝ Phase A.toLinearMap * D (M s)) s
  rw [← hval]
  exact hD.comp_hasDerivAt s hM

private lemma flow_det_deriv (P : PhysParams) (B : Vec3 → Vec3)
    (Φ : ℝ → Phase → Phase) (z₀ : Phase) (s : ℝ)
    (hΦ : ContDiffAt ℝ 2 (Function.uncurry Φ) (s, z₀))
    (hB : ContDiffAt ℝ 2 B (Φ s z₀).1)
    (hM : spatialDiv B (Φ s z₀).1 = 0 ∧ spatialCurl B (Φ s z₀).1 = 0)
    (hode : ∀ᶠ z in 𝓝 z₀, HasDerivAt (fun u => Φ u z) (magneticV P B s (Φ s z)) s) :
    let z := Φ s z₀
    let J := fun u => LinearMap.det (fderiv ℝ (Φ u) z₀).toLinearMap
    HasDerivAt J
      ((-4 * P_rad P 0 (B z.1) z.2 / (lorentzGamma P z.2 * P.m * P.c ^ 2) -
        (2 * P.τ₀ * P.q ^ 2 / P.m ^ 2) * (‖B z.1‖ ^ 2 / lorentzGamma P z.2)) * J s) s := by
  have hv := magnetic_differentiable P B (Φ s z₀) s hB
  have hm := variational_equation Φ z₀ s (magneticV P B s) hΦ hv hode
  have hd := determinant_variation (fun u => fderiv ℝ (Φ u) z₀)
    (fderiv ℝ (magneticV P B s) (Φ s z₀)) s hm
  have ht : LinearMap.trace ℝ Phase (fderiv ℝ (magneticV P B s) (Φ s z₀)).toLinearMap =
      div6D (V_LL P (fun _ _ => 0) (fun y _ => B y)) (Φ s z₀) s :=
    phase_divergence _ _ _ hv
  rw [ht, magnetic_divergence P B (Φ s z₀) s hB hM] at hd
  exact hd

private lemma integrating_factor_deriv
    {J g I : ℝ → ℝ} {s k w r : ℝ}
    (hg : 0 < g s)
    (hJ : HasDerivAt J ((4 * r / g s - k * w) * J s) s)
    (hdg : HasDerivAt g r s)
    (hI : HasDerivAt I w s) :
    HasDerivAt (fun u => J u / g u ^ 4 * Real.exp (k * I u)) 0 s := by
  have hd := (hJ.div (hdg.pow 4) (pow_ne_zero 4 hg.ne')).mul
    (hI.const_mul k).exp
  simp only [Pi.div_apply, Pi.pow_apply] at hd
  convert hd using 1
  field_simp
  ring

private lemma integral_factor_solution
    (J g W r : ℝ → ℝ) (k T : ℝ) (hT : 0 ≤ T)
    (hJ0 : J 0 = 1)
    (hg : ∀ s ∈ Set.Icc 0 T, 0 < g s)
    (hW : ContinuousOn W (Set.Icc 0 T))
    (hWn : ∀ s ∈ Set.Icc 0 T, 0 ≤ W s)
    (hk : 0 ≤ k)
    (hJ : ∀ s ∈ Set.Icc 0 T,
      HasDerivAt J ((4 * r s / g s - k * W s) * J s) s)
    (hdg : ∀ s ∈ Set.Icc 0 T, HasDerivAt g (r s) s)
    (t : ℝ) (ht : t ∈ Set.Icc 0 T) :
    J t = (g t / g 0) ^ 4 * Real.exp (-k * ∫ s in (0 : ℝ)..t, W s) ∧
      J t ≤ (g t / g 0) ^ 4 := by
  let clamp : ℝ → ℝ := fun u => max 0 (min u T)
  have hclamp : Continuous clamp := by unfold clamp; fun_prop
  have hmem (u : ℝ) : clamp u ∈ Set.Icc 0 T :=
    ⟨le_max_left _ _, max_le hT (min_le_right _ _)⟩
  have hfix (u : ℝ) (hu : u ∈ Set.Icc 0 T) : clamp u = u := by
    unfold clamp
    rw [min_eq_left hu.2, max_eq_right hu.1]
  let W' : ℝ → ℝ := fun u => W (clamp u)
  have hcont : Continuous W' := by
    apply continuous_iff_continuousAt.mpr
    intro u
    have ht : Tendsto clamp (𝓝 u) (𝓝[Set.Icc 0 T] (clamp u)) :=
      tendsto_nhdsWithin_iff.mpr
        ⟨hclamp.continuousAt, Eventually.of_forall hmem⟩
    exact (hW (clamp u) (hmem u)).tendsto.comp ht
  let I : ℝ → ℝ := fun u => ∫ s in (0 : ℝ)..u, W' s
  have hi (u : ℝ) : HasDerivAt I (W' u) u := by
    exact intervalIntegral.integral_hasDerivAt_right
      (hcont.intervalIntegrable 0 u)
      (hcont.stronglyMeasurableAtFilter _ _) hcont.continuousAt
  let F : ℝ → ℝ := fun u => J u / g u ^ 4 * Real.exp (k * I u)
  have hsub : Set.uIcc 0 t ⊆ Set.Icc 0 T := by
    rw [Set.uIcc_of_le ht.1]
    exact Set.Icc_subset_Icc le_rfl ht.2
  have hf (u : ℝ) (hu : u ∈ Set.uIcc 0 t) : HasDerivAt F 0 u := by
    have hu' := hsub hu
    have hdu : HasDerivAt I (W u) u := by
      have hd := hi u
      simpa only [W', hfix u hu'] using hd
    exact integrating_factor_deriv (hg u hu') (hJ u hu') (hdg u hu') hdu
  have hconst : F t = F 0 := by
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := F) (f' := fun _ => (0 : ℝ)) hf
      (intervalIntegrable_const (μ := MeasureTheory.volume))
    rw [intervalIntegral.integral_zero] at h
    exact sub_eq_zero.mp h.symm
  have hIt : I t = ∫ s in (0 : ℝ)..t, W s := by
    apply intervalIntegral.integral_congr
    intro u hu
    exact congrArg W (hfix u (hsub hu))
  have hI0 : I 0 = 0 := by simp [I]
  have hg0 := hg 0 ⟨le_rfl, hT⟩
  have hgt := hg t ht
  have hsol : J t = (g t / g 0) ^ 4 * Real.exp (-k * ∫ s in (0 : ℝ)..t, W s) := by
    change J t / g t ^ 4 * Real.exp (k * I t) =
      J 0 / g 0 ^ 4 * Real.exp (k * I 0) at hconst
    rw [hJ0, hI0, mul_zero, Real.exp_zero, mul_one, hIt] at hconst
    rw [neg_mul, Real.exp_neg]
    have hexp := (Real.exp_pos (k * ∫ s in (0 : ℝ)..t, W s)).ne'
    field_simp at hconst ⊢
    nlinarith only [hconst]
  refine ⟨hsol, ?_⟩
  rw [hsol]
  have hint : 0 ≤ ∫ s in (0 : ℝ)..t, W s := by
    apply intervalIntegral.integral_nonneg ht.1
    intro u hu
    exact hWn u ⟨hu.1, hu.2.trans ht.2⟩
  have hexp : Real.exp (-k * ∫ s in (0 : ℝ)..t, W s) ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hk) hint)
  exact mul_le_of_le_one_right (by positivity) hexp

private lemma magnetic_flow_formula
    (P : PhysParams) {Ω : Set Vec3} {B : Vec3 → Vec3} {T : ℝ}
    {Φ : ℝ → Phase → Phase} {z₀ : Phase}
    (hT : 0 ≤ T)
    (hB : ∀ y ∈ Ω, ContDiffAt ℝ 2 B y)
    (hM : ∀ y ∈ Ω, spatialDiv B y = 0 ∧ spatialCurl B y = 0)
    (h0 : Φ 0 = id)
    (hmem : ∀ s ∈ Set.Icc 0 T, (Φ s z₀).1 ∈ Ω)
    (hΦ : ∀ s ∈ Set.Icc 0 T, ContDiffAt ℝ 2 (Function.uncurry Φ) (s, z₀))
    (hode : ∀ s ∈ Set.Icc 0 T, ∀ᶠ z in 𝓝 z₀,
      HasDerivAt (fun u => Φ u z) (magneticV P B s (Φ s z)) s)
    (t : ℝ) (ht : t ∈ Set.Icc 0 T) :
    let J6D := LinearMap.det ((fderiv ℝ (Φ t) z₀).toLinearMap)
    let γ : ℝ → ℝ := fun s => lorentzGamma P (Φ s z₀).2
    J6D = (γ t / γ 0) ^ 4 *
      Real.exp (-(2 * P.τ₀ * P.q ^ 2 / P.m ^ 2) *
        ∫ s in (0 : ℝ)..t, ‖B (Φ s z₀).1‖ ^ 2 / γ s) ∧
    J6D ≤ (γ t / γ 0) ^ 4 := by
  let z : ℝ → Phase := fun s => Φ s z₀
  let J : ℝ → ℝ := fun s => LinearMap.det (fderiv ℝ (Φ s) z₀).toLinearMap
  let g : ℝ → ℝ := fun s => lorentzGamma P (z s).2
  let W : ℝ → ℝ := fun s => ‖B (z s).1‖ ^ 2 / g s
  let r : ℝ → ℝ := fun s => -P_rad P 0 (B (z s).1) (z s).2 / (P.m * P.c ^ 2)
  let k := 2 * P.τ₀ * P.q ^ 2 / P.m ^ 2
  have hJ0 : J 0 = 1 := by
    simp [J, h0]
  have hg (s : ℝ) (_hs : s ∈ Set.Icc 0 T) : 0 < g s :=
    lorentzGamma_pos P _
  have hz (s : ℝ) (hs : s ∈ Set.Icc 0 T) :
      HasDerivAt z (magneticV P B s (z s)) s :=
    (hode s hs).self_of_nhds
  have hdg (s : ℝ) (hs : s ∈ Set.Icc 0 T) : HasDerivAt g (r s) s :=
    magnetic_gamma_deriv P B (hz s hs)
  have hW : ContinuousOn W (Set.Icc 0 T) := by
    intro s hs
    have hbs : ContinuousAt B (z s).1 := (hB _ (hmem s hs)).continuousAt
    have hbt : ContinuousAt (fun u => B (z u).1) s := by
      have hc := hbs.tendsto.comp (hz s hs).continuousAt.fst.tendsto
      exact hc
    exact ((hbt.norm.pow 2).div (hdg s hs).continuousAt
      (hg s hs).ne').continuousWithinAt
  have hWn (s : ℝ) (hs : s ∈ Set.Icc 0 T) : 0 ≤ W s :=
    div_nonneg (sq_nonneg _) (hg s hs).le
  have hk : 0 ≤ k := by
    have hτ := P.τ₀_pos
    unfold k
    positivity
  have hJ (s : ℝ) (hs : s ∈ Set.Icc 0 T) :
      HasDerivAt J ((4 * r s / g s - k * W s) * J s) s := by
    have hd := flow_det_deriv P B Φ z₀ s (hΦ s hs) (hB _ (hmem s hs))
      (hM _ (hmem s hs)) (hode s hs)
    have he : 4 * r s / g s =
        -4 * P_rad P 0 (B (z s).1) (z s).2 / (g s * P.m * P.c ^ 2) := by
      have hg' := (hg s hs).ne'
      have hm := P.hm.ne'
      have hc := P.hc.ne'
      unfold r
      field_simp
    rw [he]
    exact hd
  exact integral_factor_solution J g W r k T hT hJ0 hg hW hWn hk hJ hdg t ht

end

theorem theorem_4a_phase_space_contraction_proof
    (P : PhysParams) :
    (∀ {E B : Vec3 → ℝ → Vec3} {ρ_ext : Vec3 → ℝ → ℝ} {J_ext : Vec3 → ℝ → Vec3}
      {x p : Vec3} {t : ℝ},
      ContDiffAt ℝ 1 (fun z : Vec3 × ℝ => E z.1 z.2) (x, t) →
      ContDiffAt ℝ 1 (fun z : Vec3 × ℝ => B z.1 z.2) (x, t) →
      SatisfiesMaxwellAt P E B ρ_ext J_ext x t →
      let γ := lorentzGamma P p
      let Ev := E x t
      let Bv := B x t
      div6D (V_LL P E B) (x, p) t =
        (P.τ₀ * P.q / (P.ε₀ * P.m)) * (ρ_ext x t - inner ℝ (vVec P p) (J_ext x t) / P.c ^ 2) -
        4 * P_rad P Ev Bv p / (γ * P.m * P.c ^ 2) -
        (2 * P.τ₀ * P.q ^ 2 / (P.m ^ 2 * P.c ^ 2)) * ((P.c ^ 2 * ‖Bv‖ ^ 2 - ‖Ev‖ ^ 2) / γ) ∧
      (ρ_ext x t = 0 → J_ext x t = 0 →
        ∀ bhat : Vec3, ‖bhat‖ = 1 → (p ≠ 0 → bhat = (betaMag P p)⁻¹ • betaVec P p) →
        let E_par := inner ℝ Ev bhat
        let B_par := inner ℝ Bv bhat
        let E_perp_sq := ‖Ev - E_par • bhat‖ ^ 2
        let B_perp_sq := ‖Bv - B_par • bhat‖ ^ 2
        div6D (V_LL P E B) (x, p) t ≤
          -(2 * P.τ₀ * P.q ^ 2 / (P.m ^ 2 * P.c ^ 2 * γ)) *
            (E_par ^ 2 + P.c ^ 2 * B_par ^ 2 +
              (E_perp_sq + P.c ^ 2 * B_perp_sq) /
                (2 * γ ^ 2 - 1 + 2 * γ * Real.sqrt (γ ^ 2 - 1))) ∧
        div6D (V_LL P E B) (x, p) t ≤ 0 ∧
        ((Ev ≠ 0 ∨ Bv ≠ 0) → div6D (V_LL P E B) (x, p) t < 0)) ∧
      (0 < div6D (V_LL P E B) (x, p) t →
        0 < P.q * (ρ_ext x t - inner ℝ (vVec P p) (J_ext x t) / P.c ^ 2)) ∧
      (∀ v_s : Vec3, ‖v_s‖ ≤ P.c → J_ext x t = (ρ_ext x t) • v_s →
        P.q * ρ_ext x t < 0 →
        div6D (V_LL P E B) (x, p) t <
          -(4 * P_rad P Ev Bv p / (γ * P.m * P.c ^ 2) +
            (2 * P.τ₀ * P.q ^ 2 / (P.m ^ 2 * P.c ^ 2)) * ((P.c ^ 2 * ‖Bv‖ ^ 2 - ‖Ev‖ ^ 2) / γ)) ∧
        div6D (V_LL P E B) (x, p) t < 0)) ∧
    (∀ {Ω : Set Vec3} {B : Vec3 → Vec3} {T : ℝ} {Φ : ℝ → (Vec3 × Vec3) → (Vec3 × Vec3)}
      {z₀ : Vec3 × Vec3},
      0 ≤ T → IsOpen Ω →
      (∀ y ∈ Ω, ContDiffAt ℝ 2 B y) →
      (∀ y ∈ Ω, spatialDiv B y = 0 ∧ spatialCurl B y = 0) →
      Φ 0 = id →
      (∀ s ∈ Set.Icc 0 T, (Φ s z₀).1 ∈ Ω) →
      (∀ s ∈ Set.Icc 0 T, ContDiffAt ℝ 2 (Function.uncurry Φ) (s, z₀)) →
      (∀ s ∈ Set.Icc 0 T, ∀ᶠ (z : Vec3 × Vec3) in 𝓝 z₀,
        HasDerivAt (fun u => Φ u z) (V_LL P (fun _ _ => 0) (fun y _ => B y) (Φ s z) s) s) →
      ∀ t ∈ Set.Icc 0 T,
        let J6D := LinearMap.det ((fderiv ℝ (Φ t) z₀).toLinearMap)
        let γ : ℝ → ℝ := fun s => lorentzGamma P (Φ s z₀).2
        J6D = (γ t / γ 0) ^ 4 *
          Real.exp (-(2 * P.τ₀ * P.q ^ 2 / P.m ^ 2) *
            ∫ s in (0 : ℝ)..t, ‖B (Φ s z₀).1‖ ^ 2 / γ s) ∧
        J6D ≤ (γ t / γ 0) ^ 4) := by
  constructor
  · intro E B ρ J x p t hE hB hM
    have hid := divergence_identity P (p := p) hE hB hM
    have hd : div6D (V_LL P E B) (x, p) t =
        P.τ₀ * P.q / (P.ε₀ * P.m) *
          (ρ x t - inner ℝ (vVec P p) (J x t) / P.c ^ 2) -
        contractionCost P (E x t) (B x t) p := by
      rw [hid]
      unfold contractionCost
      ring
    have hn := contraction_nonneg P (E x t) (B x t) p
    refine ⟨hid, ?_, ?_, ?_⟩
    · intro hρ hJ n hu ha
      have hz : div6D (V_LL P E B) (x, p) t =
          -contractionCost P (E x t) (B x t) p := by
        rw [hd, hρ, hJ]
        simp
      have hl := contraction_lower P (E x t) (B x t) p n hu ha
      have hs := contraction_signs P (E x t) (B x t) p n hu ha
      refine ⟨?_, ?_, ?_⟩
      · rw [hz, neg_mul]
        exact neg_le_neg hl
      · rw [hz]
        exact neg_nonpos.mpr hs.1
      · intro hne
        rw [hz]
        exact neg_neg_of_pos (hs.2 hne)
    · intro hp
      rw [hd] at hp
      exact source_sign P (ρ x t) _ (vVec P p) (J x t) hp hn
    · intro v hv hj hq
      have hs := moving_source_neg P p v (ρ x t) hv hq
      rw [hj] at hd
      have hlt : div6D (V_LL P E B) (x, p) t <
          -contractionCost P (E x t) (B x t) p := by
        rw [hd]
        linarith only [hs]
      exact ⟨hlt, lt_of_lt_of_le hlt (neg_nonpos.mpr hn)⟩
  · intro Ω B T Φ z₀ hT _hΩ hB hM h0 hmem hΦ hode t ht
    exact magnetic_flow_formula P hT hB hM h0 hmem hΦ hode t ht

end RadiationReaction
