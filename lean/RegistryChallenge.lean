-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib

open scoped ContDiff RealInnerProductSpace
open Filter Topology

@[expose] public section

namespace RadiationReaction

/-!
# Core Definitions for 3D Relativistic Radiation Reaction Laws

This file defines the physical parameter structure, 3D Euclidean vector operations,
relativistic kinematics, electromagnetic field diagnostics, modified Bessel function $K_\nu$,
Ritus--Erber quantum synchrotron Gaunt factor $g(\chi)$, Maxwell's equations, and the three
mass-shell-consistent radiation-reaction models (Models 1--3).
-/

/-- 3D Euclidean space $\mathbb{R}^3$ equipped with the standard Euclidean inner product and norm. -/
abbrev Vec3 : Type := EuclideanSpace ℝ (Fin 3)

/-- Standard basis vector $\hat{\mathbf{x}} = (1, 0, 0)$. -/
def eX : Vec3 := WithLp.toLp 2 ![1, 0, 0]

/-- Standard basis vector $\hat{\mathbf{y}} = (0, 1, 0)$. -/
def eY : Vec3 := WithLp.toLp 2 ![0, 1, 0]

/-- Standard basis vector $\hat{\mathbf{z}} = (0, 0, 1)$. -/
def eZ : Vec3 := WithLp.toLp 2 ![0, 0, 1]

/-- Standard 3D Euclidean cross product $\mathbf{u} \times \mathbf{v}$. -/
def cross3 (u v : Vec3) : Vec3 :=
  WithLp.toLp 2 ![
    u 1 * v 2 - u 2 * v 1,
    u 2 * v 0 - u 0 * v 2,
    u 0 * v 1 - u 1 * v 0
  ]

/-- Transverse projection onto $\hat{\mathbf{z}}^\perp$. -/
def perpZ (v : Vec3) : Vec3 :=
  WithLp.toLp 2 ![v 0, v 1, 0]

/-- Standing SI physical parameters: nonzero charge $q$, positive rest mass $m$,
speed of light $c$, vacuum permittivity $\varepsilon_0$, and reduced Planck constant $\hbar$. -/
structure PhysParams where
  q : ℝ
  hq : q ≠ 0
  m : ℝ
  hm : 0 < m
  c : ℝ
  hc : 0 < c
  ε₀ : ℝ
  hε₀ : 0 < ε₀
  ℏ : ℝ
  hℏ : 0 < ℏ

namespace PhysParams

variable (P : PhysParams)

/-- Classical charge radius $r_q = q^2 / (4\pi\varepsilon_0 m c^2)$. -/
noncomputable def r_q : ℝ := P.q ^ 2 / (4 * Real.pi * P.ε₀ * P.m * P.c ^ 2)

/-- Characteristic radiation-reaction timescale $\tau_0 = 2 r_q / (3 c)$. -/
noncomputable def τ₀ : ℝ := 2 * P.r_q / (3 * P.c)

/-- Dimensionless electromagnetic coupling constant $\alpha_q = q^2 / (4\pi\varepsilon_0 \hbar c)$. -/
noncomputable def α_q : ℝ := P.q ^ 2 / (4 * Real.pi * P.ε₀ * P.ℏ * P.c)

/-- Reduced Compton wavelength $\lambda_C = \hbar / (m c)$. -/
noncomputable def lambda_C : ℝ := P.ℏ / (P.m * P.c)

/-- Schwinger critical electric field $E_S = m^2 c^3 / (|q|\hbar)$. -/
noncomputable def E_S : ℝ := P.m ^ 2 * P.c ^ 3 / (|P.q| * P.ℏ)

/-- Schwinger critical magnetic field $B_S = E_S / c$. -/
noncomputable def B_S : ℝ := P.E_S / P.c

/-- Universal species synchrotron burnoff energy $\mathcal{E}_{\mathrm{burn}} = \frac{9}{4} m c^2 / \alpha_q$. -/
noncomputable def E_burn : ℝ := (9 / 4 : ℝ) * (P.m * P.c ^ 2 / P.α_q)

/-- Charge sign $\operatorname{sgn}(q) = q / |q| \in \{-1, 1\}$. -/
noncomputable def sgn_q : ℝ := P.q / |P.q|

end PhysParams

/-! ### Relativistic Kinematics and Electromagnetic Field Diagnostics -/

/-- Dimensionless 3-momentum $\mathbf{u} = \mathbf{p} / (m c)$. -/
noncomputable def uVec (P : PhysParams) (p : Vec3) : Vec3 :=
  (1 / (P.m * P.c)) • p

/-- Lorentz factor $\gamma = \sqrt{1 + |\mathbf{u}|^2} \ge 1$. -/
noncomputable def lorentzGamma (P : PhysParams) (p : Vec3) : ℝ :=
  Real.sqrt (1 + ‖uVec P p‖ ^ 2)

/-- Coordinate 3-velocity $\mathbf{v} = \mathbf{p} / (\gamma m)$. -/
noncomputable def vVec (P : PhysParams) (p : Vec3) : Vec3 :=
  (1 / (lorentzGamma P p * P.m)) • p

/-- Dimensionless 3-velocity $\boldsymbol{\beta} = \mathbf{v} / c$. -/
noncomputable def betaVec (P : PhysParams) (p : Vec3) : Vec3 :=
  (1 / P.c) • vVec P p

/-- Dimensionless speed $\beta = |\boldsymbol{\beta}| < 1$. -/
noncomputable def betaMag (P : PhysParams) (p : Vec3) : ℝ :=
  ‖betaVec P p‖

/-- Effective Lorentz force vector per unit charge $\mathbf{F}_L = \mathbf{E} + \boldsymbol{\beta} \times (c\mathbf{B})$. -/
noncomputable def lorentzField (P : PhysParams) (E B p : Vec3) : Vec3 :=
  E + cross3 (betaVec P p) (P.c • B)

/-- Squared effective transverse field $|\mathbf{w}_{\mathrm{eff}}|^2 = |\mathbf{F}_L|^2 - (\mathbf{E}\cdot\boldsymbol{\beta})^2 \ge 0$. -/
noncomputable def wEffSq (P : PhysParams) (E B p : Vec3) : ℝ :=
  ‖lorentzField P E B p‖ ^ 2 - (inner ℝ E (betaVec P p)) ^ 2

/-- Effective transverse field magnitude $|\mathbf{w}_{\mathrm{eff}}| = \sqrt{|\mathbf{F}_L|^2 - (\mathbf{E}\cdot\boldsymbol{\beta})^2}$. -/
noncomputable def wEff (P : PhysParams) (E B p : Vec3) : ℝ :=
  Real.sqrt (wEffSq P E B p)

/-- Classical Larmor radiated power $P_{\mathrm{rad}} = \tau_0 (q^2 / m) \gamma^2 |\mathbf{w}_{\mathrm{eff}}|^2$. -/
noncomputable def P_rad (P : PhysParams) (E B p : Vec3) : ℝ :=
  P.τ₀ * (P.q ^ 2 / P.m) * (lorentzGamma P p) ^ 2 * wEffSq P E B p

/-- Lorentz-invariant quantum nonlinearity parameter $\chi = \gamma |\mathbf{w}_{\mathrm{eff}}| / E_S$. -/
noncomputable def chiParam (P : PhysParams) (E B p : Vec3) : ℝ :=
  lorentzGamma P p * wEff P E B p / P.E_S

/-- Instantaneous critical synchrotron photon energy diagnostic
$\hbar\omega_c = \frac{3}{2}\hbar (|q|/(mc)) \gamma^2 |\mathbf{w}_{\mathrm{eff}}|$. -/
noncomputable def hbarOmegaC (P : PhysParams) (E B p : Vec3) : ℝ :=
  (3 / 2 : ℝ) * P.ℏ * (|P.q| / (P.m * P.c)) * (lorentzGamma P p) ^ 2 * wEff P E B p

/-! ### Modified Bessel Function $K_\nu$ and Ritus--Erber Quantum Gaunt Factor -/

/-- Modified Bessel function of the second kind $K_\nu(x) = \int_0^\infty e^{-x\cosh t}\cosh(\nu t)\,dt$
(DLMF 10.32.9) for real order $\nu$ and $x > 0$. -/
noncomputable def besselK (ν x : ℝ) : ℝ :=
  ∫ t in Set.Ioi (0 : ℝ), Real.exp (-x * Real.cosh t) * Real.cosh (ν * t)

/-- Exact Ritus--Erber quantum synchrotron Gaunt factor $g(\chi)$ (first integral form). -/
noncomputable def gaunt (χ : ℝ) : ℝ :=
  (9 * Real.sqrt 3 / (8 * Real.pi)) *
    ∫ y in Set.Ioi (0 : ℝ),
      (2 * y ^ 2 * besselK (5 / 3) y / (2 + 3 * χ * y) ^ 2 +
        4 * y * (3 * χ * y) ^ 2 * besselK (2 / 3) y / (2 + 3 * χ * y) ^ 4)

/-- Equivalent tail-integral representation of the Ritus--Erber quantum Gaunt factor $g(\chi)$. -/
noncomputable def gauntAlt (χ : ℝ) : ℝ :=
  (9 * Real.sqrt 3 / (8 * Real.pi)) *
    ∫ y in Set.Ioi (0 : ℝ),
      y * ((∫ x in Set.Ioi y, besselK (5 / 3) x) / (1 + (3 / 2) * χ * y) ^ 3 +
        ((3 / 2) * χ * y) ^ 2 * besselK (2 / 3) y / (1 + (3 / 2) * χ * y) ^ 4)

/-- Scaled quantum Gaunt function $\psi(\chi) = \chi^{4/3} g(\chi)$. -/
noncomputable def gauntPsi (χ : ℝ) : ℝ :=
  χ ^ ((4 : ℝ) / 3) * gaunt χ

/-- Exact high-$\chi$ asymptote $c_Q = \frac{16\,\Gamma(2/3)}{27 \cdot 3^{1/3}}$. -/
noncomputable def c_Q : ℝ :=
  16 * Real.Gamma (2 / 3) / (27 * (3 : ℝ) ^ ((1 : ℝ) / 3))

/-! ### Three Mass-Shell-Consistent Radiation-Reaction Models -/

/-- Total convective derivative $\frac{d\mathbf{F}}{dt} = \partial_t \mathbf{F} + (\mathbf{v}\cdot\nabla)\mathbf{F}$
of a time-dependent 3D vector field $\mathbf{F}(\mathbf{x}, t)$. -/
noncomputable def totalDerivField (F : Vec3 → ℝ → Vec3) (x v : Vec3) (t : ℝ) : Vec3 :=
  fderiv ℝ (fun z : Vec3 × ℝ => F z.1 z.2) (x, t) (v, 1)

/-- Derivative part of the covariant Landau--Lifshitz 3-force
$\mathbf{F}_{\mathrm{LL,deriv}} = \tau_0 q \gamma (\frac{d\mathbf{E}}{dt} + \boldsymbol{\beta} \times c\frac{d\mathbf{B}}{dt})$. -/
noncomputable def F_LL_deriv (P : PhysParams) (E B : Vec3 → ℝ → Vec3) (x p : Vec3) (t : ℝ) : Vec3 :=
  (P.τ₀ * P.q * lorentzGamma P p) •
    (totalDerivField E x (vVec P p) t +
      cross3 (betaVec P p) (P.c • totalDerivField B x (vVec P p) t))

/-- Quadratic field part of the covariant Landau--Lifshitz 3-force
$\mathbf{F}_{\mathrm{LL,quad}} = \tau_0 \frac{q^2}{mc} [\mathbf{E}(\mathbf{E}\cdot\boldsymbol{\beta}) + \mathbf{F}_L \times (c\mathbf{B}) - \gamma^2 |\mathbf{w}_{\mathrm{eff}}|^2 \boldsymbol{\beta}]$. -/
noncomputable def F_LL_quad (P : PhysParams) (E B p : Vec3) : Vec3 :=
  (P.τ₀ * (P.q ^ 2 / (P.m * P.c))) •
    ((inner ℝ E (betaVec P p)) • E +
      cross3 (lorentzField P E B p) (P.c • B) -
      ((lorentzGamma P p) ^ 2 * wEffSq P E B p) • betaVec P p)

/-- Full 6D phase-space vector field $\mathbf{V}_{\mathrm{LL}}(\mathbf{x}, \mathbf{p}, t)$
of Model 2 (covariant Landau--Lifshitz equation). -/
noncomputable def V_LL (P : PhysParams) (E B : Vec3 → ℝ → Vec3) (z : Vec3 × Vec3) (t : ℝ) :
    Vec3 × Vec3 :=
  (vVec P z.2,
    P.q • lorentzField P (E z.1 t) (B z.1 t) z.2 +
      F_LL_deriv P E B z.1 z.2 t +
      F_LL_quad P (E z.1 t) (B z.1 t) z.2)

/-- Model 1 (mass-shell-consistent spatial-drag radiation reaction) solution on $[t_0, t_1]$. -/
structure IsModel1Solution (P : PhysParams) (E B : Vec3 → ℝ → Vec3) (t₀ t₁ : ℝ)
    (x p : ℝ → Vec3) : Prop where
  ht : t₀ ≤ t₁
  hx_c2 : ContDiffOn ℝ 2 x (Set.Icc t₀ t₁)
  hp_c1 : ContDiffOn ℝ 1 p (Set.Icc t₀ t₁)
  hE_cont : ContinuousOn (fun t => E (x t) t) (Set.Icc t₀ t₁)
  hB_cont : ContinuousOn (fun t => B (x t) t) (Set.Icc t₀ t₁)
  hx_deriv : ∀ t ∈ Set.Icc t₀ t₁, HasDerivWithinAt x (vVec P (p t)) (Set.Icc t₀ t₁) t
  hp_deriv : ∀ t ∈ Set.Icc t₀ t₁,
    HasDerivWithinAt p
      (P.q • (E (x t) t + cross3 (vVec P (p t)) (B (x t) t)) -
        (P_rad P (E (x t) t) (B (x t) t) (p t) / P.c ^ 2) • vVec P (p t))
      (Set.Icc t₀ t₁) t

/-- Model 2 (full covariant Landau--Lifshitz equation) solution on $[t_0, t_1]$ in an open spatial domain $\Omega$. -/
structure IsModel2Solution (P : PhysParams) (Ω : Set Vec3) (E B : Vec3 → ℝ → Vec3) (t₀ t₁ : ℝ)
    (x p : ℝ → Vec3) : Prop where
  ht : t₀ ≤ t₁
  hΩ_open : IsOpen Ω
  hx_mem : ∀ t ∈ Set.Icc t₀ t₁, x t ∈ Ω
  hE_c1 : ∀ y ∈ Ω, ∀ t ∈ Set.Icc t₀ t₁, ContDiffAt ℝ 1 (fun z : Vec3 × ℝ => E z.1 z.2) (y, t)
  hB_c1 : ∀ y ∈ Ω, ∀ t ∈ Set.Icc t₀ t₁, ContDiffAt ℝ 1 (fun z : Vec3 × ℝ => B z.1 z.2) (y, t)
  hx_deriv : ∀ t ∈ Set.Icc t₀ t₁, HasDerivWithinAt x (vVec P (p t)) (Set.Icc t₀ t₁) t
  hp_deriv : ∀ t ∈ Set.Icc t₀ t₁,
    HasDerivWithinAt p (V_LL P E B (x t, p t) t).2 (Set.Icc t₀ t₁) t

/-- Model 3 (continuous mean-power Ritus--Erber QED-Gaunt radiation reaction) solution on $[t_0, t_1]$. -/
structure IsModel3Solution (P : PhysParams) (E B : Vec3 → ℝ → Vec3) (t₀ t₁ : ℝ)
    (x p : ℝ → Vec3) : Prop where
  ht : t₀ ≤ t₁
  hx_c2 : ContDiffOn ℝ 2 x (Set.Icc t₀ t₁)
  hp_c1 : ContDiffOn ℝ 1 p (Set.Icc t₀ t₁)
  hE_cont : ContinuousOn (fun t => E (x t) t) (Set.Icc t₀ t₁)
  hB_cont : ContinuousOn (fun t => B (x t) t) (Set.Icc t₀ t₁)
  hx_deriv : ∀ t ∈ Set.Icc t₀ t₁, HasDerivWithinAt x (vVec P (p t)) (Set.Icc t₀ t₁) t
  hp_deriv : ∀ t ∈ Set.Icc t₀ t₁,
    HasDerivWithinAt p
      (P.q • (E (x t) t + cross3 (vVec P (p t)) (B (x t) t)) -
        (gaunt (chiParam P (E (x t) t) (B (x t) t) (p t)) *
          P_rad P (E (x t) t) (B (x t) t) (p t) / P.c ^ 2) • vVec P (p t))
      (Set.Icc t₀ t₁) t

/-! ### Differential Operators and Maxwell's Equations -/

/-- Spatial 3D divergence $\nabla \cdot \mathbf{F}(\mathbf{x}) = \operatorname{tr}(D\mathbf{F}(\mathbf{x}))$. -/
noncomputable def spatialDiv (F : Vec3 → Vec3) (x : Vec3) : ℝ :=
  LinearMap.trace ℝ Vec3 ((fderiv ℝ F x).toLinearMap)

/-- Spatial 3D curl $\nabla \times \mathbf{F}(\mathbf{x})$. -/
noncomputable def spatialCurl (F : Vec3 → Vec3) (x : Vec3) : Vec3 :=
  WithLp.toLp 2 ![
    fderiv ℝ F x eY 2 - fderiv ℝ F x eZ 1,
    fderiv ℝ F x eZ 0 - fderiv ℝ F x eX 2,
    fderiv ℝ F x eX 1 - fderiv ℝ F x eY 0
  ]

/-- Partial time derivative $\partial_t \mathbf{F}(\mathbf{x}, t)$. -/
noncomputable def timeDeriv (F : Vec3 → ℝ → Vec3) (x : Vec3) (t : ℝ) : Vec3 :=
  deriv (F x) t

/-- Maxwell's equations at $(\mathbf{x}, t)$ with external charge--current density $(\rho_{\mathrm{ext}}, \mathbf{J}_{\mathrm{ext}})$. -/
def SatisfiesMaxwellAt (P : PhysParams) (E B : Vec3 → ℝ → Vec3)
    (ρ_ext : Vec3 → ℝ → ℝ) (J_ext : Vec3 → ℝ → Vec3) (x : Vec3) (t : ℝ) : Prop :=
  spatialDiv (fun y => E y t) x = ρ_ext x t / P.ε₀ ∧
  spatialDiv (fun y => B y t) x = 0 ∧
  timeDeriv B x t = -spatialCurl (fun y => E y t) x ∧
  timeDeriv E x t = (P.c ^ 2) • spatialCurl (fun y => B y t) x - (1 / P.ε₀) • J_ext x t

/-- 6D phase-space divergence $\operatorname{div}_{6\mathrm{D}} \mathbf{V}(\mathbf{x}, \mathbf{p}, t) = \nabla_{\mathbf{x}}\cdot \mathbf{V}_{\mathbf{x}} + \nabla_{\mathbf{p}}\cdot \mathbf{V}_{\mathbf{p}}$. -/
noncomputable def div6D (V : (Vec3 × Vec3) → ℝ → (Vec3 × Vec3)) (z : Vec3 × Vec3) (t : ℝ) : ℝ :=
  LinearMap.trace ℝ Vec3 ((fderiv ℝ (fun x => (V (x, z.2) t).1) z.1).toLinearMap) +
  LinearMap.trace ℝ Vec3 ((fderiv ℝ (fun p => (V (z.1, p) t).2) z.2).toLinearMap)

/-! ### Scaling Functions, Inverses, and Auxiliary Theorem Quantities -/

/-- Classical Model 1 scaling bijection $\widehat{\Phi}(\gamma) = (\gamma^2 - 1)^{5/2} / \gamma = \gamma^4 \beta^5$ on $[1, \infty)$. -/
noncomputable def PhiHat (γ : ℝ) : ℝ :=
  (γ ^ 2 - 1) ^ ((5 : ℝ) / 2) / γ

/-- Full-LL Model 2 scaling bijection $\Phi(\gamma) = \gamma (\gamma^2 - 1)^{3/2} = \gamma^4 \beta^3$ on $[1, \infty)$. -/
noncomputable def Phi (γ : ℝ) : ℝ :=
  γ * (γ ^ 2 - 1) ^ ((3 : ℝ) / 2)

/-- Right-continuous generalized inverse of a monotone bijection $f : [1, \infty) \to [0, \infty)$. -/
noncomputable def invOnIci (f : ℝ → ℝ) (y : ℝ) : ℝ :=
  sInf {γ : ℝ | 1 ≤ γ ∧ y ≤ f γ}

/-- Linear potential gain $\Delta_{\mathrm{lin}} = 2 |q| E_0 R / (m c^2)$. -/
noncomputable def Delta_lin (P : PhysParams) (E₀ R : ℝ) : ℝ :=
  2 * |P.q| * E₀ * R / (P.m * P.c ^ 2)

/-- Mass- and $c$-independent curvature scale $\gamma_{\mathrm{curv}} = (3 (4\pi\varepsilon_0) E_0 R^2 / (2 |q|))^{1/4}$. -/
noncomputable def gamma_curv (P : PhysParams) (E₀ R : ℝ) : ℝ :=
  (3 * (4 * Real.pi * P.ε₀) * E₀ * R ^ 2 / (2 * |P.q|)) ^ ((1 : ℝ) / 4)

/-- Dimensionless electric-field radiation-reaction parameter $\varepsilon_E = \tau_0 |q| E_0 / (m c)$. -/
noncomputable def eps_E (P : PhysParams) (E₀ : ℝ) : ℝ :=
  P.τ₀ * |P.q| * E₀ / (P.m * P.c)

/-- Dimensionless magnetic-field radiation-reaction parameter $\varepsilon_B = \tau_0 |q| B_0 / m$. -/
noncomputable def eps_B (P : PhysParams) (B₀ : ℝ) : ℝ :=
  P.τ₀ * |P.q| * B₀ / P.m

/-- Exact length-optimization factor $f(\Lambda) = \frac{2\Lambda}{\Lambda + \sqrt{\Lambda(\Lambda - 1)}}$ for $\Lambda > 1$. -/
noncomputable def hillasFactor (Λ : ℝ) : ℝ :=
  2 * Λ / (Λ + Real.sqrt (Λ * (Λ - 1)))

/-- Generic Radiative Hillas--Curvature ceiling $\inf_{\Lambda > 1} \{\max(\gamma_0, f^{-1}(\Lambda G^4)) + D \cdot \mathrm{hillasFactor}(\Lambda)\}$. -/
noncomputable def hillasCeiling (f : ℝ → ℝ) (γ₀ G D : ℝ) : ℝ :=
  sInf ((fun Λ : ℝ => max γ₀ (invOnIci f (Λ * G ^ 4)) + D * hillasFactor Λ) '' Set.Ioi 1)

/-- Normalized classical asymptotic ceiling $U(\eta) = \inf_{\Lambda > 1} (\Lambda^{1/4} + \eta \cdot \mathrm{hillasFactor}(\Lambda))$. -/
noncomputable def hillasU (η : ℝ) : ℝ :=
  sInf ((fun Λ : ℝ => Λ ^ ((1 : ℝ) / 4) + η * hillasFactor Λ) '' Set.Ioi 1)

/-- Minimax envelope function $H(u) = \sqrt{(1 - u^2)^{-1/2} + 4 / (1 + u)^2}$ on $(0, 1)$. -/
noncomputable def minimaxH (u : ℝ) : ℝ :=
  Real.sqrt ((1 - u ^ 2) ^ (-(1 : ℝ) / 2) + 4 / (1 + u) ^ 2)

/-- Schott-renormalized energy $\tilde{\gamma} = \gamma - \tau_0 \frac{q}{mc} \mathbf{E}\cdot\mathbf{u}$. -/
noncomputable def schottGamma (P : PhysParams) (E p : Vec3) : ℝ :=
  lorentzGamma P p - P.τ₀ * (P.q / (P.m * P.c)) * inner ℝ E (uVec P p)

/-- Hyperbolic cotangent $\coth x = \cosh x / \sinh x$. -/
noncomputable def coth (x : ℝ) : ℝ :=
  Real.cosh x / Real.sinh x

/-- Inverse hyperbolic cotangent $\operatorname{arccoth} \gamma = \frac{1}{2}\ln\frac{\gamma + 1}{\gamma - 1}$ for $\gamma > 1$. -/
noncomputable def arccoth (γ : ℝ) : ℝ :=
  (1 / 2 : ℝ) * Real.log ((γ + 1) / (γ - 1))

/-- Driven supercritical dwell-length ceiling $L_{\mathrm{dwell}}$ from Theorem 3(c). -/
noncomputable def L_dwell (R d Λ : ℝ) : ℝ :=
  (d + 4 * Λ * R + Real.sqrt ((d + 4 * Λ * R) ^ 2 - 16 * Λ * (Λ - 1) * R ^ 2)) / (2 * (Λ - 1))

/-- Forward-wave transverse combination $\mathbf{A}_+ = \frac{1}{2}(\mathbf{E}_\perp - \hat{\mathbf{z}} \times c\mathbf{B}_\perp)$. -/
noncomputable def A_plus (P : PhysParams) (E B : Vec3) : Vec3 :=
  (1 / 2 : ℝ) • (perpZ E - cross3 eZ (P.c • perpZ B))

/-- Backward-wave transverse combination $\mathbf{A}_- = \frac{1}{2}(\mathbf{E}_\perp + \hat{\mathbf{z}} \times c\mathbf{B}_\perp)$. -/
noncomputable def A_minus (P : PhysParams) (E B : Vec3) : Vec3 :=
  (1 / 2 : ℝ) • (perpZ E + cross3 eZ (P.c • perpZ B))

/-- Light-cone momentum variable $p_- = \gamma - u_z > 0$. -/
noncomputable def p_minus (P : PhysParams) (p : Vec3) : ℝ :=
  lorentzGamma P p - (uVec P p) 2

/-- Exponentially rescaled light-cone variable $\tilde{p}_- = e^{\tau_0 \frac{q}{mc} E_z} p_-$. -/
noncomputable def p_minus_tilde (P : PhysParams) (E p : Vec3) : ℝ :=
  Real.exp (P.τ₀ * (P.q / (P.m * P.c)) * E 2) * p_minus P p

/-- Strong-field QED circular curvature scale $\gamma_{\mathrm{curv,QED}}^{\mathrm{circ}}$. -/
noncomputable def gamma_curv_QED_circ (P : PhysParams) (E₀ R : ℝ) : ℝ :=
  (3 * |P.q| * E₀ * P.lambda_C ^ ((1 : ℝ) / 3) * R ^ ((2 : ℝ) / 3) /
    (2 * c_Q * P.α_q * P.m * P.c ^ 2)) ^ ((3 : ℝ) / 4)

/-- Bounded-$|\mathbf{B}|$ QED scaling bijection $\widehat{\Phi}_{\mathrm{QED}}(\gamma) = \widehat{\Phi}(\gamma) g(a_B \gamma)$. -/
noncomputable def PhiHat_QED (a_B γ : ℝ) : ℝ :=
  PhiHat γ * gaunt (a_B * γ)

/-- Bounded-curvature QED scaling bijection $\widehat{\Phi}_\kappa(\gamma) = \widehat{\Phi}(\gamma) g(\lambda_C (\gamma^2 - 1) \kappa_{\max})$. -/
noncomputable def PhiHat_kappa (lambda_C κ_max γ : ℝ) : ℝ :=
  PhiHat γ * gaunt (lambda_C * (γ ^ 2 - 1) * κ_max)

/-- Bounded-$|\mathbf{B}|$ QED high-$\chi$ threshold scale $\gamma_B^* = (\gamma_{\mathrm{curv}}^4 a_B^{4/3} / c_Q)^{3/8}$. -/
noncomputable def gamma_B_star (P : PhysParams) (E₀ B₀ R : ℝ) : ℝ :=
  ((gamma_curv P E₀ R) ^ 4 * ((E₀ + P.c * B₀) / P.E_S) ^ ((4 : ℝ) / 3) / c_Q) ^ ((3 : ℝ) / 8)


/-!
# Formal Statements of All Main Results

Self-contained challenge file containing all definitions and all 20 compared theorem statements
(Lemma 4.1, Theorems 1--5, and Remark 3.1 from version 1 of the paper) with open proof bodies.
-/

/-! ## Lemma 4.1: Ball Total-Curvature Inequalities -/

/-- **Lemma 4.1 (Ball Total-Curvature Inequalities, Eqs. (4.1)--(4.2), base and shifted $L^1$/$L^2$ forms).**
For any $R > 0$, $L > 0$, and $C^2$ unit-speed curve $\mathbf{x} : [0, L] \to \overline{B_R}$
with unit tangent $\hat{\mathbf{t}}(s) = \mathbf{x}'(s)$ and curvature $\kappa(s) = \|\hat{\mathbf{t}}'(s)\|$:
(1) $\int_0^L \kappa(s)\,ds \ge (L - 2R)_+ / R$ and $\int_0^L \kappa(s)^2\,ds \ge (L - 2R)_+^2 / (L R^2)$;
(2) for any shift $\kappa_D \ge 0$ with $\eta = 1 - \kappa_D R \in (0, 1]$,
$\int_0^L (\kappa(s) - \kappa_D)_+\,ds \ge (\eta L - 2R)_+ / R$ and
$\int_0^L (\kappa(s) - \kappa_D)_+^2\,ds \ge (\eta L - 2R)_+^2 / (L R^2)$. -/
theorem lemma_4_1_ball_curvature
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
  sorry

/-! ## Theorem 1: Exact 3D Radiative Hillas--Curvature Law -/

/-- **Theorem 1 (bijection property of $\widehat{\Phi}$).**
$\widehat{\Phi}(\gamma) = (\gamma^2 - 1)^{5/2} / \gamma$ is a strictly increasing $C^2$ bijection
from $[1, \infty)$ onto $[0, \infty)$, with inverse `invOnIci PhiHat` continuous on $[0, \infty)$
and $C^2$ on $(0, \infty)$. -/
theorem theorem_1_phiHat_bijection :
    StrictMonoOn PhiHat (Set.Ici 1) ∧
    Set.BijOn PhiHat (Set.Ici 1) (Set.Ici 0) ∧
    ContDiffOn ℝ 2 PhiHat (Set.Ici 1) ∧
    ContinuousOn (invOnIci PhiHat) (Set.Ici 0) ∧
    ContDiffOn ℝ 2 (invOnIci PhiHat) (Set.Ioi 0) ∧
    (∀ y ∈ Set.Ici (0 : ℝ), PhiHat (invOnIci PhiHat y) = y ∧ 1 ≤ invOnIci PhiHat y) ∧
    (∀ γ ∈ Set.Ici (1 : ℝ), invOnIci PhiHat (PhiHat γ) = γ) := by
  sorry

/-- **Theorem 1(a) (Model 1 3D Radiative Hillas--Curvature Ceiling, independent of any bound on $\mathbf{B}$).**
Let $(\mathbf{x}, \mathbf{p})$ solve Model 1 on $[t_0, t_1]$ inside $\overline{B_R}$ ($R > 0$)
with $|\mathbf{E}(\mathbf{x}(t), t)| \le E_0$ and arbitrary unbounded $\mathbf{B}$.
(i) If $E_0 = 0$, then $\gamma(t)$ is non-increasing on $[t_0, t_1]$ and $\gamma(t) \le \gamma(t_0)$.
(ii) If $E_0 > 0$, then for every $t \in [t_0, t_1]$,
$\gamma(t) \le \inf_{\Lambda > 1}\{\max(\gamma(t_0), \widehat{\Phi}^{-1}(\Lambda\gamma_{\mathrm{curv}}^4)) + \Delta_{\mathrm{lin}} \frac{2\Lambda}{\Lambda+\sqrt{\Lambda(\Lambda-1)}}\}$. -/
theorem theorem_1a_hillas_model1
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
  sorry

/-- **Theorem 1(a) (Asymptotic sharpness at circular and straight ends, constructive $C^\infty$
off-center circle-plus-chord witness strictly inside $B_R$, and exact minimax $< 1.668$).**
Under Model 1 in $\overline{B_R}$:
(1) Boundary circular steady state: for any $E_0, R > 0$ with $\varepsilon_E < 1$, there exists a
Model 1 circular orbit on $|\mathbf{x}| = R$ with $|\mathbf{E}| = E_0$ at steady Lorentz factor
$\gamma_{\mathrm{circ}}$ solving $\widehat{\Phi}(\gamma_{\mathrm{circ}}) = (1 - \varepsilon_E \beta_{\mathrm{circ}})\gamma_{\mathrm{curv}}^4$,
and the ceiling-to-realized ratio converges to $1$ as $\varepsilon_E \to 0^+$ and $\Delta_{\mathrm{lin}}/\gamma_{\mathrm{curv}} \to 0^+$.
(2) Straight diameter from rest: for any $E_0, R > 0$ with $\varepsilon_E < 1$, there exists a
Model 1 straight-diameter trajectory in $\overline{B_R}$ with $\mathbf{B} \equiv 0$, $\gamma(t_0) = 1$,
and $|\mathbf{E}| = E_0$ attaining $\gamma_{\max} \ge 1 + (1 - \varepsilon_E)\Delta_{\mathrm{lin}}$,
and the ceiling-to-realized ratio converges to $1$ as $\Delta_{\mathrm{lin}} \to \infty$,
$\Delta_{\mathrm{lin}}/\gamma_{\mathrm{curv}} \to \infty$, and $\varepsilon_E \to 0^+$.
(3) Constructive $C^\infty$ off-center circle-plus-chord witness strictly inside $B_R$: for every
fixed $\eta > 0$ and $\varepsilon > 0$, there exists $\delta_0 > 0$ such that for all parameters with
$\Delta_{\mathrm{lin}}/\gamma_{\mathrm{curv}} = \eta$ and $\varepsilon_E < \delta_0$,
there exists a $C^\infty$ Model 1 trajectory strictly inside $B_R$ ($\|\mathbf{x}(t)\| < R$) with
$|\mathbf{E}| \le E_0$ attaining $\gamma(t_1) \ge (\sqrt{1 + \eta^2} - \varepsilon)\gamma_{\mathrm{curv}}$.
(4) Exact minimax global tightness: there exists a unique $u_* \in (0, 1)$ solving
$u_*^2 (1 + u_*)^3 = 64 (1 - u_*)^3$, attaining $\sup_{\eta > 0} U(\eta)/\sqrt{1 + \eta^2} = H(u_*)$
at some $\eta_* > 0$, with $H(u_*) \le H(2/3) < 1.668$. -/
theorem theorem_1a_sharpness_and_tightness :
    -- (1) Circular steady-state realization & asymptotic ratio -> 1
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
    -- (2) Straight diameter realization & asymptotic ratio -> 1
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
    -- (3) Constructive C^infty off-center circle-plus-chord witness strictly inside B_R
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
    -- (4) Exact minimax global tightness < 1.668
    (∃! u_star : ℝ, u_star ∈ Set.Ioo (0 : ℝ) 1 ∧
      u_star ^ 2 * (1 + u_star) ^ 3 = 64 * (1 - u_star) ^ 3 ∧
      (∀ η : ℝ, 0 < η → hillasU η / Real.sqrt (1 + η ^ 2) ≤ minimaxH u_star) ∧
      (∃ η_star : ℝ, 0 < η_star ∧
        hillasU η_star / Real.sqrt (1 + η_star ^ 2) = minimaxH u_star) ∧
      minimaxH u_star ≤ minimaxH (2 / 3) ∧
      minimaxH (2 / 3) < 1.668) := by
  sorry

/-- **Theorem 1(b) (Model 2 exact non-asymptotic full-LL ceiling in static uniform fields &
uniform relative convergence to the $\Phi$-ceiling).**
Let $(\mathbf{x}, \mathbf{p})$ solve Model 2 inside $\overline{B_R}$ ($R > 0$) in static uniform
fields $(\mathbf{E}_c, \mathbf{B}_c)$ with $\|\mathbf{E}_c\| \le E_0$, $\|\mathbf{B}_c\| \le B_0$,
and $\varepsilon_E < 1$.
(1) Schott bounds: $(1 - \varepsilon_E)\gamma \le \tilde{\gamma} \le (1 + \varepsilon_E)\gamma$.
(2) If $E_0 = 0$, then $\gamma(t) \le \gamma(t_0)$ for all $t \in [t_0, t_1]$.
(3) If $E_0 > 0$, then for every admissible threshold $\tilde{\gamma}_* > \max(\tilde{\gamma}(t_0), 1 + \varepsilon_E)$
with $\gamma_* = \tilde{\gamma}_*/(1 + \varepsilon_E) > 1$, $\eta_* = 1 - \kappa_D(\gamma_*)R > 0$,
and $\Lambda_{\mathrm{eff}}(\gamma_*) > 1$, every $t \in [t_0, t_1]$ satisfies Eq. (3.2).
(4) Explicit two-sided relative comparison (when $d = \varepsilon_B\sqrt{\varepsilon_E}/G < 1$):
letting $B_{1\mathrm{b}}$ be the infimum over admissible $\tilde{\gamma}_*$
of Eq. (3.2)'s RHS divided by $1 - \varepsilon_E$ and $B_\Phi = \mathrm{hillasCeiling}\,\Phi\,\gamma_0\,G\,\Delta_{\mathrm{lin}}$,
we have $B_\Phi \le B_{1\mathrm{b}} \le C_+ B_\Phi$ for the explicit factor
$C_+ = (1 - \varepsilon_E)^{-1}\max((1 + \varepsilon_E)K^{1/4}, D/(1 - d))$. -/
theorem theorem_1b_hillas_model2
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
    -- (1) Schott bounds
    (∀ qvec : Vec3,
      (1 - eps_E P E₀) * lorentzGamma P qvec ≤ schottGamma P E_c qvec ∧
      schottGamma P E_c qvec ≤ (1 + eps_E P E₀) * lorentzGamma P qvec) ∧
    -- (2) Zero electric field
    (E₀ = 0 → ∀ t ∈ Set.Icc t₀ t₁, lorentzGamma P (p t) ≤ lorentzGamma P (p t₀)) ∧
    -- (3) Non-asymptotic full-LL ceiling for every admissible threshold
    (0 < E₀ → ∀ gammaTilde_star : ℝ,
      max (schottGamma P E_c (p t₀)) (1 + eps_E P E₀) < gammaTilde_star →
      let γ_star := gammaTilde_star / (1 + eps_E P E₀)
      let η_star := 1 - κ_D γ_star * R
      0 < η_star → 1 < Λ_eff γ_star →
      ∀ t ∈ Set.Icc t₀ t₁,
        (1 - eps_E P E₀) * lorentzGamma P (p t) ≤ schottGamma P E_c (p t) ∧
        schottGamma P E_c (p t) ≤
          gammaTilde_star + (2 * E_eff * R / η_star) * hillasFactor (Λ_eff γ_star)) ∧
    -- (4) Two-sided uniform relative comparison of optimized ceilings (when d < 1)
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
      B_Phi ≤ B_1b ∧ B_1b ≤ C_plus * B_Phi) := by
  sorry

/-! ## Theorem 2: Exact 3D Synchrotron-Burnoff Ceiling, Full-LL Corollary, and Escape Alternatives -/

/-- **Theorem 2(1) (Exact pointwise $\gamma$-cancellation identity under Model 1, signed $q$).**
Along any Model 1 trajectory on $[t_1, t_2]$, $\gamma(t)$ has derivative $\dot{\gamma}(t)$
satisfying Eq. (3.3) identically at every $t \in [t_1, t_2]$. -/
theorem theorem_2_part1_gamma_cancellation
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
  sorry

/-- **Theorem 2(2) (Exact 3D ideal-MHD synchrotron burnoff ceilings and subluminal attainment).**
In arbitrary time-varying 3D ideal-MHD fields ($\mathbf{E}\cdot\mathbf{B} = 0$,
$\|\mathbf{E}\| \le \beta_{\mathrm{fl}} c \|\mathbf{B}\|$ with $\beta_{\mathrm{fl}} \in [0, 1)$,
$\Gamma_{\mathrm{fl}} = (1 - \beta_{\mathrm{fl}}^2)^{-1/2}$):
(a) Instantaneously whenever $\dot{\gamma}(t) \ge 0$,
$|\mathbf{w}_{\mathrm{eff}}|\beta^2\hbar\omega_c \le \mathcal{E}_{\mathrm{burn}}\Gamma_{\mathrm{fl}}\beta_{\mathrm{fl}}|\mathbf{w}_{\mathrm{eff}}|$.
(b) Over any interval $[t_1, t_2]$ with $\gamma(t_2) \ge \gamma(t_1)$,
$\int_{t_1}^{t_2} |\mathbf{w}_{\mathrm{eff}}|\beta^2\hbar\omega_c\,dt \le \mathcal{E}_{\mathrm{burn}}\Gamma_{\mathrm{fl}}\beta_{\mathrm{fl}}\int_{t_1}^{t_2} |\mathbf{w}_{\mathrm{eff}}|\,dt$.
(c) For every $\beta_{\mathrm{fl}} \in (0, 1)$ and $B > 0$, equality in (a) is attained by a subluminal
momentum state $\mathbf{p}$ ($\dot{\gamma} = 0$, $|\mathbf{w}_{\mathrm{eff}}| > 0$, $\beta > 0$) in uniform
crossed fields $\mathbf{E} = (\beta_{\mathrm{fl}} c B)\hat{\mathbf{y}}$, $\mathbf{B} = B\hat{\mathbf{z}}$
for every $\gamma$ above the explicit threshold $\gamma_{\mathrm{eq}}(B, \beta_{\mathrm{fl}}) > \Gamma_{\mathrm{fl}}$;
at $\beta_{\mathrm{fl}} = 0$, no state satisfies $\dot{\gamma} \ge 0$, $|\mathbf{w}_{\mathrm{eff}}| > 0$, and $\beta > 0$. -/
theorem theorem_2_part2_ideal_mhd
    (P : PhysParams) :
    -- (a) & (b) Instantaneous and integral ceilings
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
    -- (c) Exact subluminal attainment for β_fl ∈ (0, 1), B > 0, and endpoint β_fl = 0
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
  sorry

/-- **Theorem 2(3) (Full covariant LL $\beta$-free burnoff corollaries in ideal-MHD fields).**
Under Model 2 in ideal-MHD fields ($\mathbf{E}\cdot\mathbf{B} = 0$, $\|\mathbf{E}\| \le \beta_{\mathrm{fl}} c \|\mathbf{B}\|$,
$\beta_{\mathrm{fl}} \in [0, 1)$, $\Gamma_{\mathrm{fl}} = (1 - \beta_{\mathrm{fl}}^2)^{-1/2}$):
(a) Whenever $\frac{d\mathbf{E}}{dt} = \mathbf{0}$ along the trajectory (arbitrary $\mathbf{B}(\mathbf{x}, t)$,
no $\varepsilon_E < 1$ restriction), instantaneously ($\dot{\gamma} \ge 0$) and $|\mathbf{w}_{\mathrm{eff}}|$-weighted
($\gamma(t_2) \ge \gamma(t_1)$),
$|\mathbf{w}_{\mathrm{eff}}|\hbar\omega_c \le (\mathcal{E}_{\mathrm{burn}}\Gamma_{\mathrm{fl}}\beta_{\mathrm{fl}} + \frac{3}{2}mc^2\|\mathbf{E}\|/E_S)|\mathbf{w}_{\mathrm{eff}}|$.
(b) In static uniform ideal-MHD fields with $\|\mathbf{E}_c\| \le E_0$, $\|\mathbf{B}_c\| \le B_0$, $\varepsilon_E < 1$,
instantaneously ($\dot{\tilde{\gamma}} \ge 0$) and $|\mathbf{w}_{\mathrm{eff}}|$-weighted ($\tilde{\gamma}(t_2) \ge \tilde{\gamma}(t_1)$),
$|\mathbf{w}_{\mathrm{eff}}|\hbar\omega_c \le \mathcal{E}_{\mathrm{burn}}\Gamma_{\mathrm{fl}}\beta_{\mathrm{fl}}\frac{1+\varepsilon_B^2}{1-\varepsilon_E}|\mathbf{w}_{\mathrm{eff}}|$. -/
theorem theorem_2_part3_full_ll
    (P : PhysParams) :
    -- (3a) dE/dt = 0 along trajectory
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
    -- (3b) Static uniform ideal-MHD fields with ε_E < 1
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
  sorry

/-- **Theorem 2(4) (Non-ideal Lorentz-invariant floor and three Model 1 burnoff-escape alternatives).**
(a) For arbitrary 3D fields $(\mathbf{E}, \mathbf{B})$ with Lorentz invariants
$\mathcal{F} = c^2|\mathbf{B}|^2 - |\mathbf{E}|^2$, $\mathcal{G} = \mathbf{E}\cdot(c\mathbf{B})$,
and $E_* = \sqrt{(\sqrt{\mathcal{F}^2 + 4\mathcal{G}^2} - \mathcal{F})/2}$,
we have $|\mathbf{w}_{\mathrm{eff}}| \ge E_* / \gamma$; and under Model 1 when $E_* > 0$ and $\dot{\gamma} \ge 0$,
$\beta^2 \hbar\omega_c \le \gamma \beta (|\mathbf{E}| / E_*) \mathcal{E}_{\mathrm{burn}}$.
(b) Conversely, under Model 1, for any reference speed $\beta_0 \in [0, 1)$ ($\Gamma_0 = (1 - \beta_0^2)^{-1/2}$):
if $\beta(t)^2\hbar\omega_c(t) > \mathcal{E}_{\mathrm{burn}}\Gamma_0\beta_0$ instantaneously (with $|\mathbf{w}_{\mathrm{eff}}| > 0, \beta > 0$),
or if the $|\mathbf{w}_{\mathrm{eff}}|$-weighted mean over $[t_1, t_2]$ (with $\int_{t_1}^{t_2}|\mathbf{w}_{\mathrm{eff}}|\,dt > 0$)
exceeds $\mathcal{E}_{\mathrm{burn}}\Gamma_0\beta_0$, then at least one of the three escape alternatives holds:
(i) non-ideal or electric-dominated fields ($\mathbf{E}\cdot\mathbf{B} \neq 0$ or $|\mathbf{E}| \ge c|\mathbf{B}|$);
(ii) ideal-MHD flow with $|\mathbf{E}| > \beta_0 c |\mathbf{B}|$; or
(iii) cooling ($\dot{\gamma}(t) < 0$ instantaneously, or $\gamma(t_2) < \gamma(t_1)$ over the interval). -/
theorem theorem_2_part4_escape_alternatives
    (P : PhysParams) :
    -- (a) Lorentz-invariant floor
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
    -- (b) Three escape alternatives (instantaneous and interval)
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
  sorry

/-! ## Theorem 3: Initial-Energy-Independent Cooling Envelopes and Closed-Form Geometric Cooling -/

/-- **Theorem 3(a) (Model 2 exact full-LL pure-magnetic $\coth$ cooling envelope, uniform-field
injection monotonicity, and explicit smooth planar magnetic-barrier order-reversal counterexample).**
In any $C^1$ static 3D magnetic field $\mathbf{B}(\mathbf{x})$ with $\mathbf{E} \equiv \mathbf{0}$:
(1) $\gamma_0 = 1 \implies \gamma(t) \equiv 1$;
(2) $\gamma_0 > 1 \implies \gamma(t) > 1$ and $\gamma(t) = \coth(\operatorname{arccoth}\gamma_0 + \mathcal{I}_B(t))$
with $\gamma(t) \le \coth(\mathcal{I}_B(t)) \le 1 + \mathcal{I}_B(t)^{-1}$ whenever $\mathcal{I}_B(t) > 0$;
(3) At fixed action $I \ge 0$, $\frac{\partial}{\partial\gamma_0}\coth(\operatorname{arccoth}\gamma_0 + I) = (\gamma^2 - 1)/(\gamma_0^2 - 1) > 0$;
(4) In normalized units ($m = c = |q| = \tau_0 = 1$), there exists a smooth planar magnetic barrier
$\mathbf{B}(x, y, z) = b(x)\hat{\mathbf{z}}$ ($0 \le b \le 1/2$, $b = 0$ on $x \le 0$, $b = 1/2$ on $x \ge 0.1$)
and Model 2 trajectories launched from $(-90, 0, 0)$ along $+\hat{\mathbf{x}}$ with $\gamma_L(0) = 2 < 3 = \gamma_H(0)$
such that $\gamma_H(100) < \gamma_L(100) = 2$. -/
theorem theorem_3a_pure_magnetic_cooling :
    -- (1) & (2) Exact coth cooling and upper envelope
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
    -- (3) Uniform-field positive sensitivity to γ₀
    (∀ {γ₀ I : ℝ}, 1 < γ₀ → 0 ≤ I →
      HasDerivAt (fun g => coth (arccoth g + I))
        ((coth (arccoth γ₀ + I) ^ 2 - 1) / (γ₀ ^ 2 - 1)) γ₀ ∧
      0 < (coth (arccoth γ₀ + I) ^ 2 - 1) / (γ₀ ^ 2 - 1)) ∧
    -- (4) Smooth planar barrier order-reversal counterexample (normalized units m=c=|q|=τ₀=1)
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
        lorentzGamma P (pL 100) = 2 ∧ lorentzGamma P (pH 100) < lorentzGamma P (pL 100)) := by
  sorry

/-- **Theorem 3(b) (Model 1 exact closed-form $\mathbf{B}$-independent geometric cooling in $\overline{B_R}$).**
Under Model 1 on $[0, T]$ inside $\overline{B_R}$ ($R > 0$) with $\mathbf{E} \equiv \mathbf{0}$
and arbitrary $\mathbf{B}$:
(1) $\gamma_0 = 1 \implies \gamma \equiv 1$ and $L = \int_0^T \|\mathbf{v}(t)\|\,dt = 0$;
(2) $\gamma_0 > 1 \implies \gamma(t) > 1$ on $[0, T]$, and whenever $L > 2R$,
$\gamma(T) \le \sqrt{1 + [(\gamma_0^2 - 1)^{-3/2} + 2 r_q (L - 2R)^2 / (L R^2)]^{-2/3}} \le \sqrt{1 + (L R^2 / (2 r_q (L - 2R)^2))^{2/3}}$. -/
theorem theorem_3b_geometric_cooling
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
  sorry

/-- **Theorem 3(c) (Model 1 exact driven supercritical cooling dwell-length ceiling).**
Under Model 1 in $\overline{B_R}$ ($R > 0$) with $|\mathbf{E}| \le E_0 > 0$: if $\gamma(t_0) \ge \gamma_* > \widehat{\Phi}^{-1}(\gamma_{\mathrm{curv}}^4)$
and $\gamma(t) \ge \gamma_*$ throughout $[t_0, t_1]$, then the traversed arc length
$L = \int_{t_0}^{t_1} \|\mathbf{v}(t)\|\,dt$ obeys $L \le L_{\mathrm{dwell}}(R, d, \Lambda)$
where $\mathcal{E} = |q|E_0/(mc^2)$, $d = (\gamma(t_0) - \gamma_*)/\mathcal{E}$, and $\Lambda = \widehat{\Phi}(\gamma_*)/\gamma_{\mathrm{curv}}^4 > 1$. -/
theorem theorem_3c_driven_dwell_ceiling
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
  sorry

/-! ## Theorem 4 & Remark 3.1: 6D Full-LL Maxwell Phase-Space Contraction and 3D Light-Cone Law -/

/-- **Theorem 4(a) (Exact 6D full-LL Maxwell divergence identity, strict vacuum contraction,
exact integrated magnetic Jacobian compression, and causal source-sign criterion).**
On an open spatial domain $\Omega \subset \mathbb{R}^3$ with $(\mathbf{E}, \mathbf{B}) \in C^1$
satisfying Maxwell's equations:
(1) Exact finite-$\gamma$ 6D divergence identity Eq. (3.9).
(2) Vacuum strict contraction: when $\rho_{\mathrm{ext}} = 0$ and $\mathbf{J}_{\mathrm{ext}} = \mathbf{0}$,
$\operatorname{div}_{6\mathrm{D}}\mathbf{V}_{\mathrm{LL}}$ obeys Eq. (3.10) and is strictly $< 0$ whenever
$(\mathbf{E}, \mathbf{B}) \neq (\mathbf{0}, \mathbf{0})$ (including $|\mathbf{E}| > c|\mathbf{B}|$).
(3) Exact 6D phase-volume compression in vacuum magnetic fields ($\mathbf{E} \equiv \mathbf{0}$, $\nabla \times \mathbf{B} = \mathbf{0}$):
along a $C^2$ flow $\Phi_t$ of $\mathbf{V}_{\mathrm{LL}}$, Eq. (3.11) holds:
$J_{6\mathrm{D}}(t) = (\gamma(t)/\gamma(0))^4 \exp(-\frac{2\tau_0 q^2}{m^2}\int_0^t |\mathbf{B}(\mathbf{x}(s))|^2/\gamma(s)\,ds) \le (\gamma(t)/\gamma(0))^4$.
(4) Source-sign criterion: $\operatorname{div}_{6\mathrm{D}}\mathbf{V}_{\mathrm{LL}} > 0 \implies q(\rho_{\mathrm{ext}} - \mathbf{v}\cdot\mathbf{J}_{\mathrm{ext}}/c^2) > 0$,
and for causal single-sign sources ($\mathbf{J}_{\mathrm{ext}} = \rho_{\mathrm{ext}}\mathbf{v}_s$, $|\mathbf{v}_s| \le c$),
$q\rho_{\mathrm{ext}} < 0$ strictly reinforces contraction. -/
theorem theorem_4a_phase_space_contraction
    (P : PhysParams) :
    -- (1) Exact 6D Maxwell divergence identity + vacuum strict contraction + source-sign criterion
    (∀ {E B : Vec3 → ℝ → Vec3} {ρ_ext : Vec3 → ℝ → ℝ} {J_ext : Vec3 → ℝ → Vec3}
      {x p : Vec3} {t : ℝ},
      ContDiffAt ℝ 1 (fun z : Vec3 × ℝ => E z.1 z.2) (x, t) →
      ContDiffAt ℝ 1 (fun z : Vec3 × ℝ => B z.1 z.2) (x, t) →
      SatisfiesMaxwellAt P E B ρ_ext J_ext x t →
      let γ := lorentzGamma P p
      let Ev := E x t
      let Bv := B x t
      -- Exact identity
      div6D (V_LL P E B) (x, p) t =
        (P.τ₀ * P.q / (P.ε₀ * P.m)) * (ρ_ext x t - inner ℝ (vVec P p) (J_ext x t) / P.c ^ 2) -
        4 * P_rad P Ev Bv p / (γ * P.m * P.c ^ 2) -
        (2 * P.τ₀ * P.q ^ 2 / (P.m ^ 2 * P.c ^ 2)) * ((P.c ^ 2 * ‖Bv‖ ^ 2 - ‖Ev‖ ^ 2) / γ) ∧
      -- Vacuum strict contraction bound (holds for any unit vector bhat when p = 0, and bhat = β/β when p ≠ 0)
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
      -- Source-sign criterion
      (0 < div6D (V_LL P E B) (x, p) t →
        0 < P.q * (ρ_ext x t - inner ℝ (vVec P p) (J_ext x t) / P.c ^ 2)) ∧
      (∀ v_s : Vec3, ‖v_s‖ ≤ P.c → J_ext x t = (ρ_ext x t) • v_s →
        P.q * ρ_ext x t < 0 →
        div6D (V_LL P E B) (x, p) t <
          -(4 * P_rad P Ev Bv p / (γ * P.m * P.c ^ 2) +
            (2 * P.τ₀ * P.q ^ 2 / (P.m ^ 2 * P.c ^ 2)) * ((P.c ^ 2 * ‖Bv‖ ^ 2 - ‖Ev‖ ^ 2) / γ)) ∧
        div6D (V_LL P E B) (x, p) t < 0)) ∧
    -- (2) Exact 6D phase-volume compression in vacuum magnetic fields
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
  sorry

/-- **Theorem 4(b) (Exact full-LL 3D forward-wave along-trajectory light-cone identity).**
Along any Model 2 trajectory in a $C^1$ 3D field $(\mathbf{E}, \mathbf{B})$ with
$\mathbf{A}_\pm = \frac{1}{2}(\mathbf{E}_\perp \mp \hat{\mathbf{z}} \times c\mathbf{B}_\perp)$,
$p_- = \gamma - u_z > 0$, $\xi(t) = ct - z(t)$ ($\dot{\xi} = c p_- / \gamma > 0$):
(i) The derivative contribution to $\dot{p}_-$ cancels $\frac{d\mathbf{A}_+}{dt}$ and $\frac{dB_z}{dt}$ identically.
(ii) When $\mathbf{A}_- \equiv \mathbf{0}$ along the trajectory, $\tilde{p}_-(t) = e^{\tau_0 \frac{q}{mc} E_z} p_-(t)$
satisfies Eq. (3.12) identically ($\frac{d\tilde{p}_-}{dt} = \frac{c p_-}{\gamma}\frac{d\tilde{p}_-}{d\xi}$).
(iii) When additionally $E_z \equiv 0$ along the trajectory, Eq. (3.13) holds for all $t_0 \le t_1$,
with $1/p_-(t_1) - 1/p_-(t_0) \ge 0$. -/
theorem theorem_4b_lightcone_law
    (P : PhysParams) {Ω : Set Vec3} {E B : Vec3 → ℝ → Vec3} {t₀ t₁ : ℝ} {x p : ℝ → Vec3}
    (hsol : IsModel2Solution P Ω E B t₀ t₁ x p) :
    -- (i) Exact derivative cancellation at every t ∈ [t₀, t₁]
    (∀ t ∈ Set.Icc t₀ t₁,
      let F_d := F_LL_deriv P E B (x t) (p t) t
      let dE := totalDerivField E (x t) (vVec P (p t)) t
      let dB := totalDerivField B (x t) (vVec P (p t)) t
      let dA_minus := (1 / 2 : ℝ) • (perpZ dE + cross3 eZ (P.c • perpZ dB))
      (1 / (P.m * P.c)) * (inner ℝ (betaVec P (p t)) F_d - F_d 2) =
        P.τ₀ * (P.q / (P.m * P.c)) *
          (-(p_minus P (p t)) * dE 2 + 2 * inner ℝ (perpZ (uVec P (p t))) dA_minus)) ∧
    -- (ii) Forward-wave (A_- ≡ 0) exact along-trajectory identity for p_minus_tilde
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
    -- (iii) Forward-wave with E_z ≡ 0 exact integral law (generalizing Di Piazza 1D solution)
    ((∀ t ∈ Set.Icc t₀ t₁, A_minus P (E (x t) t) (B (x t) t) = 0 ∧ (E (x t) t) 2 = 0) →
      (1 / p_minus P (p t₁)) - (1 / p_minus P (p t₀)) =
        (2 * P.r_q / 3) * (P.q ^ 2 / (P.m ^ 2 * P.c ^ 4)) *
          ∫ t in t₀..t₁,
            ‖A_plus P (E (x t) t) (B (x t) t) +
              (P.c * (B (x t) t) 2 / p_minus P (p t)) • cross3 (perpZ (uVec P (p t))) eZ‖ ^ 2 *
            (P.c * p_minus P (p t) / lorentzGamma P (p t)) ∧
      0 ≤ (1 / p_minus P (p t₁)) - (1 / p_minus P (p t₀))) := by
  sorry

/-- **Remark 3.1 (Exact non-planar 3D holomorphic vacuum Maxwell realizations of $\mathbf{A}_- \equiv \mathbf{0}$).**
For any complex-differentiable $f : \mathbb{C} \to \mathbb{C}$ and differentiable profile $h : \mathbb{R} \to \mathbb{R}$,
defining $A_{+x} - i A_{+y} = f(x + iy)\,h(ct - z)$ with $E_z = B_z = 0$ and $\mathbf{A}_- \equiv \mathbf{0}$
yields an exact 3D vacuum Maxwell field everywhere on $\mathbb{R}^3 \times \mathbb{R}$. -/
theorem remark_3_1_holomorphic_vacuum_maxwell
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
  sorry

/-! ## Theorem 5: Strong-Field QED Gaunt Monotonicity, Curvature Scaling, Sharp-Corner Suppression, and 3D QED Ceilings -/

/-- **Theorem 5(a) (Exact analytic properties of the Ritus--Erber quantum synchrotron Gaunt factor $g(\chi)$).**
(1) The two integral representations `gaunt` and `gauntAlt` agree for all $\chi \ge 0$.
(2) $g(0) = 1$.
(3) $g$ is differentiable with $g'(\chi) < 0$ for all $\chi > 0$, and strictly decreasing on $[0, \infty)$.
(4) $\psi(\chi) = \chi^{4/3} g(\chi)$ is strictly increasing on $(0, \infty)$ with exact limit
$\lim_{\chi \to \infty} \psi(\chi) = c_Q = \frac{16\,\Gamma(2/3)}{27 \cdot 3^{1/3}}$
(and $\psi(\chi) < c_Q$ for all $\chi > 0$). -/
theorem theorem_5a_gaunt_monotonicity :
    (∀ χ : ℝ, 0 ≤ χ → gaunt χ = gauntAlt χ) ∧
    gaunt 0 = 1 ∧
    (∀ χ : ℝ, 0 < χ → DifferentiableAt ℝ gaunt χ ∧ deriv gaunt χ < 0) ∧
    StrictAntiOn gaunt (Set.Ici 0) ∧
    StrictMonoOn gauntPsi (Set.Ioi 0) ∧
    Tendsto gauntPsi atTop (𝓝 c_Q) ∧
    (∀ χ : ℝ, 0 < χ → gauntPsi χ < c_Q) := by
  sorry

/-- **Theorem 5(b)(i) (Prescribed-radius circular-orbit equilibrium uniqueness and
classical / non-relativistic / strong-field QED scaling asymptotes).**
On a circular orbit of radius $R > 0$ with tangential drive $E_0 > 0$:
(1) There exists a unique equilibrium $\gamma_{\mathrm{eq}} \in (1, \infty)$ solving
$\mathcal{R}(\gamma_{\mathrm{eq}}) = E_0 / E_S$, where
$\mathcal{R}(\gamma) = \frac{2}{3}\alpha_q \sqrt{1 - \gamma^{-2}} \chi(\gamma)^2 g(\chi(\gamma))$
and $\chi(\gamma) = \sqrt{(E_0/E_S)^2 + (\lambda_C/R)^2 (\gamma^2 - 1)^2}$.
(2) Relativistic classical regime: $\gamma_{\mathrm{eq}} / \gamma_{\mathrm{curv}} \to 1$ when
$\gamma_{\mathrm{curv}} \gg 1$ and $\max(1, \frac{2}{3}\alpha_q)(\lambda_C/R)\gamma_{\mathrm{curv}}^2 \ll 1$.
(3) Non-relativistic regime (fixed $P, R$, $E_0 \to 0^+$): $(\gamma_{\mathrm{eq}} - 1) / (\frac{1}{2}\gamma_{\mathrm{curv}}^{8/5}) \to 1$.
(4) Relativistic strong-field QED regime: $\gamma_{\mathrm{eq}} / \gamma_{\mathrm{curv,QED}}^{\mathrm{circ}} \to 1$ when
$\gamma_{\mathrm{curv,QED}}^{\mathrm{circ}} \gg 1$ and $(\lambda_C/R)(\gamma_{\mathrm{curv,QED}}^{\mathrm{circ}})^2 / \max(1, E_0/E_S) \gg 1$. -/
theorem theorem_5b_i_circular_scaling :
    let eqRate : PhysParams → ℝ → ℝ → ℝ → ℝ := fun P E₀ R γ =>
      let a := E₀ / P.E_S
      let r := P.lambda_C / R
      let χ := Real.sqrt (a ^ 2 + r ^ 2 * (γ ^ 2 - 1) ^ 2)
      (2 / 3 : ℝ) * P.α_q * Real.sqrt (1 - γ⁻¹ ^ 2) * χ ^ 2 * gaunt χ
    -- (1) Unique finite equilibrium γ_eq ∈ (1, ∞)
    (∀ (P : PhysParams) {E₀ R : ℝ}, 0 < E₀ → 0 < R →
      ∃! γ_eq : ℝ, 1 < γ_eq ∧ eqRate P E₀ R γ_eq = E₀ / P.E_S) ∧
    -- (2) Relativistic classical asymptote γ_eq / γ_curv -> 1
    (∀ ε : ℝ, 0 < ε → ∃ M δ : ℝ, 0 < M ∧ 0 < δ ∧
      ∀ (P : PhysParams) (E₀ R γ_eq : ℝ), 0 < E₀ → 0 < R → 1 < γ_eq →
        eqRate P E₀ R γ_eq = E₀ / P.E_S →
        M < gamma_curv P E₀ R →
        max 1 ((2 / 3 : ℝ) * P.α_q) * (P.lambda_C / R) * (gamma_curv P E₀ R) ^ 2 < δ →
        |γ_eq / gamma_curv P E₀ R - 1| ≤ ε) ∧
    -- (3) Non-relativistic limit E₀ -> 0^+ at fixed P, R
    (∀ (P : PhysParams) {R : ℝ}, 0 < R → ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ (E₀ γ_eq : ℝ), 0 < E₀ → E₀ < δ → 1 < γ_eq →
        eqRate P E₀ R γ_eq = E₀ / P.E_S →
        |(γ_eq - 1) / ((1 / 2 : ℝ) * (gamma_curv P E₀ R) ^ ((8 : ℝ) / 5)) - 1| ≤ ε) ∧
    -- (4) Relativistic strong-field QED asymptote γ_eq / γ_curv_QED_circ -> 1
    (∀ ε : ℝ, 0 < ε → ∃ M : ℝ, 0 < M ∧
      ∀ (P : PhysParams) (E₀ R γ_eq : ℝ), 0 < E₀ → 0 < R → 1 < γ_eq →
        eqRate P E₀ R γ_eq = E₀ / P.E_S →
        let γ_star := gamma_curv_QED_circ P E₀ R
        M < γ_star →
        M * max 1 (E₀ / P.E_S) < (P.lambda_C / R) * γ_star ^ 2 →
        |γ_eq / γ_star - 1| ≤ ε) := by
  sorry

/-- **Theorem 5(b)(ii) (Fixed-energy sharp-corner quantum suppression).**
Along any Model 3 pure-magnetic ($\mathbf{E} \equiv \mathbf{0}$) circular corner of radius $\delta > 0$,
turning angle $\theta > 0$ (traversed arc length $\theta\delta$, curvature $\kappa \equiv 1/\delta$),
entered at Lorentz factor $\Gamma = \gamma(t_0) > 1$:
$\Gamma - \gamma(t_1) \le \frac{2 c_Q}{3}\alpha_q \lambda_C^{-1/3} \theta \Gamma^{4/3} \delta^{1/3}$
(scaling as $\delta^{1/3}$). -/
theorem theorem_5b_ii_sharp_corner
    (P : PhysParams) {δ θ t₀ t₁ : ℝ} (hδ : 0 < δ) (hθ : 0 < θ)
    {B : Vec3 → ℝ → Vec3} {x p : ℝ → Vec3}
    (hsol : IsModel3Solution P (fun _ _ => 0) B t₀ t₁ x p)
    (hΓ : 1 < lorentzGamma P (p t₀))
    (harc : (∫ t in t₀..t₁, ‖vVec P (p t)‖) = θ * δ)
    (hcurv : ∀ t ∈ Set.Icc t₀ t₁, ∀ a : Vec3, 0 < ‖vVec P (p t)‖ →
      HasDerivWithinAt (fun s => ‖vVec P (p s)‖⁻¹ • vVec P (p s)) a (Set.Icc t₀ t₁) t →
      ‖a‖ / ‖vVec P (p t)‖ = 1 / δ) :
    let Γ := lorentzGamma P (p t₀)
    Γ - lorentzGamma P (p t₁) ≤
      (2 * c_Q / 3) * P.α_q * P.lambda_C ^ (-(1 : ℝ) / 3) * θ * Γ ^ ((4 : ℝ) / 3) * δ ^ ((1 : ℝ) / 3) := by
  sorry

/-- **Theorem 5(b)(iii) (Non-perturbative 3D Model 3 QED ceiling under bounded $|\mathbf{B}| \le B_0$,
high-$\chi$ threshold asymptote, and classical $\hbar \to 0^+$ reduction).**
Inside $\overline{B_R}$ ($R > 0$) with $|\mathbf{E}| \le E_0 > 0$ and $|\mathbf{B}| \le B_0$,
setting $a_B = (E_0 + c B_0)/E_S > 0$:
(1) $\widehat{\Phi}_{\mathrm{QED}}(\gamma) = \widehat{\Phi}(\gamma)g(a_B\gamma)$ is a strictly increasing
bijection $[1, \infty) \to [0, \infty)$.
(2) Every Model 3 trajectory satisfies Eq. (3.1) with $\widehat{\Phi}$ replaced by $\widehat{\Phi}_{\mathrm{QED}}$.
(3) High-$\chi$ asymptote: $\widehat{\Phi}_{\mathrm{QED}}^{-1}(\gamma_{\mathrm{curv}}^4) / \gamma_B^* \to 1$
when $\gamma_B^* \gg 1$ and $a_B \gamma_B^* \gg 1$.
(4) Classical limit $\hbar \to 0^+$: for fixed $y \ge 0$, $\mathrm{invOnIci}(\widehat{\Phi}_{\mathrm{QED}}(a_B))(y) \to \mathrm{invOnIci}\,\widehat{\Phi}\,y$ as $a_B \to 0^+$. -/
theorem theorem_5b_iii_qed_bounded_B :
    -- (1) Bijection property
    (∀ {a_B : ℝ}, 0 < a_B →
      StrictMonoOn (PhiHat_QED a_B) (Set.Ici 1) ∧
      Set.BijOn (PhiHat_QED a_B) (Set.Ici 1) (Set.Ici 0)) ∧
    -- (2) Non-perturbative 3D Model 3 ceiling
    (∀ (P : PhysParams) {R E₀ B₀ t₀ t₁ : ℝ}, 0 < R → 0 < E₀ → 0 ≤ B₀ →
      ∀ {E B : Vec3 → ℝ → Vec3} {x p : ℝ → Vec3},
      IsModel3Solution P E B t₀ t₁ x p →
      (∀ t ∈ Set.Icc t₀ t₁, ‖x t‖ ≤ R) →
      (∀ t ∈ Set.Icc t₀ t₁, ‖E (x t) t‖ ≤ E₀) →
      (∀ t ∈ Set.Icc t₀ t₁, ‖B (x t) t‖ ≤ B₀) →
      let a_B := (E₀ + P.c * B₀) / P.E_S
      ∀ t ∈ Set.Icc t₀ t₁,
        lorentzGamma P (p t) ≤
          hillasCeiling (PhiHat_QED a_B) (lorentzGamma P (p t₀)) (gamma_curv P E₀ R) (Delta_lin P E₀ R)) ∧
    -- (3) High-χ threshold asymptote
    (∀ ε : ℝ, 0 < ε → ∃ M : ℝ, 0 < M ∧
      ∀ (P : PhysParams) (E₀ B₀ R : ℝ), 0 < E₀ → 0 ≤ B₀ → 0 < R →
        let a_B := (E₀ + P.c * B₀) / P.E_S
        let γ_B := gamma_B_star P E₀ B₀ R
        M < γ_B → M < a_B * γ_B →
        |invOnIci (PhiHat_QED a_B) ((gamma_curv P E₀ R) ^ 4) / γ_B - 1| ≤ ε) ∧
    -- (4) Classical reduction a_B -> 0^+ (equivalent to ħ -> 0^+)
    (∀ y : ℝ, 0 ≤ y →
      Tendsto (fun a_B : ℝ => invOnIci (PhiHat_QED a_B) y) (𝓝[>] 0) (𝓝 (invOnIci PhiHat y))) := by
  sorry

/-- **Theorem 5(b)(iv) (Non-perturbative 3D Model 3 QED ceiling under bounded curvature
$\kappa(s) \le \kappa_{\max}$, with no a priori bound on $\mathbf{B}$).**
Inside $\overline{B_R}$ ($R > 0$) with $|\mathbf{E}| \le E_0 > 0$:
(1) For every $\lambda_C > 0$ and $\kappa_{\max} \ge 0$,
$\widehat{\Phi}_\kappa(\gamma) = \widehat{\Phi}(\gamma) g(\lambda_C (\gamma^2 - 1) \kappa_{\max})$
is a strictly increasing bijection $[1, \infty) \to [0, \infty)$, and equals $\widehat{\Phi}(\gamma)$ at $\kappa_{\max} = 0$.
(2) Every Model 3 trajectory whose transverse curvature obeys $\kappa(t) \le \kappa_{\max}$ wherever
$\beta(t) > 0$ satisfies Eq. (3.1) with $\widehat{\Phi}$ replaced by $\widehat{\Phi}_\kappa$. -/
theorem theorem_5b_iv_qed_bounded_curvature :
    -- (1) Bijection property and straight-trajectory endpoint κ_max = 0
    (∀ {lambda_C κ_max : ℝ}, 0 < lambda_C → 0 ≤ κ_max →
      StrictMonoOn (PhiHat_kappa lambda_C κ_max) (Set.Ici 1) ∧
      Set.BijOn (PhiHat_kappa lambda_C κ_max) (Set.Ici 1) (Set.Ici 0)) ∧
    (∀ (lambda_C γ : ℝ), 0 < lambda_C → 1 ≤ γ → PhiHat_kappa lambda_C 0 γ = PhiHat γ) ∧
    -- (2) Non-perturbative 3D Model 3 ceiling under bounded geometric curvature (no bound on B)
    (∀ (P : PhysParams) {R E₀ κ_max t₀ t₁ : ℝ}, 0 < R → 0 < E₀ → 0 ≤ κ_max →
      ∀ {E B : Vec3 → ℝ → Vec3} {x p : ℝ → Vec3},
      IsModel3Solution P E B t₀ t₁ x p →
      (∀ t ∈ Set.Icc t₀ t₁, ‖x t‖ ≤ R) →
      (∀ t ∈ Set.Icc t₀ t₁, ‖E (x t) t‖ ≤ E₀) →
      (∀ t ∈ Set.Icc t₀ t₁, ∀ a : Vec3, 0 < ‖vVec P (p t)‖ →
        HasDerivWithinAt (fun s => ‖vVec P (p s)‖⁻¹ • vVec P (p s)) a (Set.Icc t₀ t₁) t →
        ‖a‖ / ‖vVec P (p t)‖ ≤ κ_max) →
      ∀ t ∈ Set.Icc t₀ t₁,
        lorentzGamma P (p t) ≤
          hillasCeiling (PhiHat_kappa P.lambda_C κ_max)
            (lorentzGamma P (p t₀)) (gamma_curv P E₀ R) (Delta_lin P E₀ R)) := by
  sorry

end RadiationReaction
