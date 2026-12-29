-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib

open scoped ContDiff RealInnerProductSpace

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

end RadiationReaction
