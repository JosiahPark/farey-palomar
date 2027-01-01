module

public import Mathlib
public import Farey
meta import Lean

/-!
# Proofs of the independent comparison statements

The statement layer repeats Challenge's definitions and signatures with the
same Mathlib import order. Each proof applies the corresponding original
Farey theorem. Lean checks the definitions agree by conversion.
-/

@[expose] public section

set_option maxHeartbeats 1600000

namespace FareyStatement
noncomputable section

section
open Finset
open MeasureTheory
/-- A measure for each source cell and target index. -/
abbrev Plan := ℕ → ℕ → Measure ℝ

/-- Total cost across the source cells and targets. -/
def evaluatePlan (m : ℕ) (π : Plan) (f : ℕ → ℕ → ℝ → ℝ) : ℝ :=
  ∑ i ∈ Icc 1 m, ∑ j ∈ Icc 1 m,
    ∫ t in ((i : ℝ)-1)/m..(i : ℝ)/m, f i j t ∂(π i j)

/-- Only the restriction of π i j to cell i is used. Testing against u(i,t)+v(j)
fixes both marginals, with mass 1/m at each target index. -/
def Admissible (m : ℕ) (π : Plan) : Prop :=
  (∀ i j, IsLocallyFiniteMeasure (π i j)) ∧
  ∀ (u : ℕ → ℝ → ℝ) (v : ℕ → ℝ), (∀ i, Continuous (u i)) →
    evaluatePlan m π (fun i j t => u i t + v j) =
      ∑ i ∈ Icc 1 m, ∫ t in ((i : ℝ)-1)/m..(i : ℝ)/m, u i t + v i

end

section

/-- A finite search box; filtering by the canonical denominator removes spurious fractions. -/
def nodeCandidates (n : ℕ) : Finset ℚ :=
  ((Finset.Icc 0 n).product (Finset.Icc 1 n)).image
    (fun p : ℕ × ℕ => (p.1 : ℚ) / p.2)

/-- All reduced rational nodes in the closed unit interval, of order at most `n`. -/
def closedNodes (n : ℕ) : Finset ℚ :=
  (nodeCandidates n).filter fun q => 0 ≤ q ∧ q ≤ 1 ∧ q.den ≤ n

/-- Positive Farey nodes: zero is omitted, one is retained for positive order. -/
def positiveNodes (n : ℕ) : Finset ℚ := (closedNodes n).erase 0

end

section
open Finset
open MeasureTheory
/-- Squared distance from a source point to target j. -/
def quadraticCost (a : ℕ → ℝ) (_i j : ℕ) (t : ℝ) := (a j - t)^2

end

section

/-- The ordered reduced nodes, indexed without duplication. -/
noncomputable def orderedNodes (n : ℕ) : Fin (positiveNodes n).card ↪o ℚ :=
  (positiveNodes n).orderEmbOfFin rfl

/-- One-based real-valued version used by the discrepancy and transport formulas. -/
noncomputable def node (n k : ℕ) : ℝ :=
  if h : k - 1 < (positiveNodes n).card then
    (orderedNodes n ⟨k - 1, h⟩ : ℚ)
  else 0

/-- Positive nodes indexed from 1 through m, including the right endpoint. -/
noncomputable def energy (m : ℕ) (a : ℕ → ℝ) : ℝ :=
  ∑ k ∈ Finset.Icc 1 m, (a k - (k : ℝ) / (m : ℝ)) ^ 2

end

section
open Finset MeasureTheory
/-- Admissible test functions for (1.2): continuous representatives of `H¹(0,1)` with
`‖f'‖₂ ≤ 1`, that is, absolutely continuous `f` with `∫₀¹ f'² ≤ 1`. -/
def SobolevBall (f : ℝ → ℝ) : Prop :=
  AbsolutelyContinuousOnInterval f 0 1 ∧
    IntervalIntegrable (fun x => deriv f x ^ 2) volume 0 1 ∧
      ∫ x in (0 : ℝ)..1, deriv f x ^ 2 ≤ 1

/-- Equal-weight Farey quadrature error `I_n(f) - ∫₀¹ f`. -/
def quadError (n : ℕ) (f : ℝ → ℝ) : ℝ :=
  (∑ k ∈ Icc 1 (positiveNodes n).card, f (node n k)) / (positiveNodes n).card -
    ∫ x in (0 : ℝ)..1, f x

end

section
open Finset ArithmeticFunction
/-- Integer Mertens function at a natural cutoff. -/
def mertens (N : ℕ) : ℤ := ∑ j ∈ Icc 1 N, moebius j

end

section
open Finset ArithmeticFunction
open scoped ArithmeticFunction.zeta
/-- The vector `v(a) = M(n/a)` of Lemma 2.1. -/
def mobiusVector (n a : ℕ) : ℝ := (mertens (n / a) : ℝ)

/-- The quadratic form `vᵀGv`, where `G(a,b) = gcd(a,b)²/(ab)` and `1 ≤ a, b ≤ n`. -/
def gcdForm (n : ℕ) : ℝ :=
  ∑ a ∈ Icc 1 n, ∑ b ∈ Icc 1 n,
    mobiusVector n a * mobiusVector n b * ((Nat.gcd a b : ℝ) ^ 2 / ((a : ℝ) * b))

/-- The weight `w(d) = ∏_{p ∣ d} (1 - p⁻²)`. -/
def weight (d : ℕ) : ℝ := ∏ p ∈ d.primeFactors, (1 - 1 / (p : ℝ) ^ 2)

/-- `F(N) = ∑_{a ≤ N} M(N/a)/a`. -/
def fareyF (N : ℕ) : ℝ := ∑ a ∈ Icc 1 N, (mertens (N / a) : ℝ) / a

end

section
open MeasureTheory ProbabilityTheory Filter
open scoped Topology ENNReal
/-- A finite abscissa, allowing either behavior at the endpoint. -/
def IsAbscissa (P : ℝ → Prop) (c : ℝ) : Prop :=
  (∀ t, c < t → P t) ∧ (∀ t, t < c → ¬ P t)

/-- The generalized Dirichlet series, with no spacing or ordering assumption. -/
def sampledSeries (w u : ℕ → ℝ) (s : ℂ) : ℂ :=
  ∑' n, (w n : ℂ) * Complex.exp (-s * (u n : ℂ))

end

section
open MeasureTheory ProbabilityTheory Filter
open scoped Topology ENNReal
open Set
/-- The transform with the paper's sign and measure dx / x. -/
def positiveMellin (g : ℝ → ℝ) (s : ℂ) : ℂ :=
  ∫ x in Ici (1 : ℝ), (g x : ℂ) * (x : ℂ) ^ (-s - 1)

end

section
open MeasureTheory
/-- The multiplier `W(s) = ∫₁² t^{-s} dt` of (2.2). -/
def multiplierW (s : ℂ) : ℂ := ∫ t in (1 : ℝ)..2, (t : ℂ) ^ (-s)

end

section
open MeasureTheory Set Real
open scoped ComplexConjugate
/-- C11. The Möbius polynomial D_H(s) = ∑_{a ≤ H} μ(a) a^(−s). -/
def mobiusPoly (H : ℕ) (s : ℂ) : ℂ :=
  ∑ a ∈ Finset.Icc 1 H, (ArithmeticFunction.moebius a : ℂ) * (a : ℂ) ^ (-s)

/-- C11. The weight e^(s²/2) W(s)/s · ζ(s+1) ζ(s) D_H(s)² of the quadratic term. -/
def quadWeight (H : ℕ) (s : ℂ) : ℂ :=
  Complex.exp (s ^ 2 / 2) * (multiplierW s / s) * riemannZeta (s + 1) * riemannZeta s *
    mobiusPoly H s ^ 2

/-- C11. The point s_t = 1/2 + it of the critical line. -/
def halfPoint (t : ℝ) : ℂ := ((1 / 2 : ℝ) : ℂ) + t * Complex.I

/-- C11. The integrand of (3.2): the quadratic weight at s_t times X^(it). -/
def criticalIntegrand (X : ℝ) (H : ℕ) (t : ℝ) : ℂ :=
  quadWeight H (halfPoint t) * (X : ℂ) ^ ((t : ℂ) * Complex.I)

/-- C11. Equation (3.2): I_{X;H,T} = π⁻¹ Re ∫₀^T (integrand) dt. -/
def criticalI (X : ℝ) (H : ℕ) (T : ℝ) : ℝ :=
  π⁻¹ * (∫ t in (0 : ℝ)..T, criticalIntegrand X H t).re

/-- C12. The constant C_* = e^(1/2) ζ(2) log 2 of (3.2), with ζ(2) = π²/6. -/
def residueConst : ℝ := Real.exp (1 / 2) * (π ^ 2 / 6) * Real.log 2

end

section
open MeasureTheory ProbabilityTheory Set Real
open scoped NNReal
open scoped LSeries.notation
/-- C7. The real number D_H(1) = ∑_{a≤H} μ(a)/a. -/
def mobiusSum (H : ℕ) : ℝ := ∑ a ∈ Finset.Icc 1 H, ((ArithmeticFunction.moebius a : ℤ) : ℝ) / a

/-- C7. Equation (3.3): J_{H,T}(X) = I_{X;H,T} + C_* √X D_H(1)². -/
def quadJ (X : ℝ) (H : ℕ) (T : ℝ) : ℝ :=
  criticalI X H T + residueConst * Real.sqrt X * mobiusSum H ^ 2

/-- C15. d_K = (r + 1)/2 + K log L / r of (3.4), with L = log X and r = √L. -/
def cutoffD (K X : ℝ) : ℝ :=
  (Real.sqrt (Real.log X) + 1) / 2 + K * Real.log (Real.log X) / Real.sqrt (Real.log X)

/-- C15. H_K = ⌈√X e^(d_K)⌉ of (3.4). -/
def cutoffH (K X : ℝ) : ℕ := ⌈Real.sqrt X * Real.exp (cutoffD K X)⌉₊

/-- C15. T_K = √(L + 2 d_K + 2K log L) of (3.4). -/
def cutoffT (K X : ℝ) : ℝ :=
  Real.sqrt (Real.log X + 2 * cutoffD K X + 2 * K * Real.log (Real.log X))

end

section
open Finset ArithmeticFunction
open scoped ArithmeticFunction.zeta
/-- `f(j) = j⁻¹ ∏_{p ∣ j} (1 - p)`. -/
def fareyf (j : ℕ) : ℝ := (1 / (j : ℝ)) * ∏ p ∈ j.primeFactors, (1 - (p : ℝ))

end

section
open MeasureTheory
/-- The cutoff `b(v) = ∫₁² 1_{tv ≤ 1} dt` of arXiv:2612.25953v1, Section 2. -/
def cutoffB (v : ℝ) : ℝ := ∫ t in (1 : ℝ)..2, if t * v ≤ 1 then (1 : ℝ) else 0

end

section
open MeasureTheory
open ArithmeticFunction
open scoped LSeries.notation
/-- The signed sum `V(X) = ∑_{j ≥ 1} f(j) b(j/X)` of arXiv:2612.25953v1, Section 2. As
`b(j/X) = 0` for `j ≥ X`, only `1 ≤ j ≤ ⌊X⌋` contribute. -/
def signedV (X : ℝ) : ℝ := ∑ j ∈ Finset.Icc 1 ⌊X⌋₊, fareyf j * cutoffB ((j : ℝ) / X)

end

section
open MeasureTheory ProbabilityTheory Set Real
open scoped NNReal
/-- The Gaussian average V*(X) in Section 3. -/
def smoothV (X : ℝ) : ℝ := ∫ z, signedV (X * Real.exp z) ∂gaussianReal 0 1

end

section
open MeasureTheory ProbabilityTheory Set
open scoped NNReal
/-- The Gaussian convolution A(z) = (2π)^(−1/2) ∫ g(v) e^(−(v − z)²/2) dv of Lemma 4.1,
for complex z. -/
def gaussConv (g : ℝ → ℂ) (z : ℂ) : ℂ :=
  (((Real.sqrt (2 * Real.pi))⁻¹ : ℝ) : ℂ) *
    ∫ v : ℝ, g v * Complex.exp (-((v : ℂ) - z) ^ 2 / 2)

/-- The sampled quadrature error of Lemma 4.1: ∑_{n ≥ 1} wₙ A(uₙ) e^(−s uₙ) − ∫₀^∞ A(u) e^(−su) du,
with uₙ = a n^(2/3), wₙ = (2a/3) n^(−1/3) and A the Gaussian convolution of g. -/
def quadratureError (a : ℝ) (g : ℝ → ℂ) (s : ℂ) : ℂ :=
  (∑' n : ℕ, ((2 * a / 3 * ((n + 1 : ℕ) : ℝ) ^ (-(1 / 3) : ℝ) : ℝ) : ℂ) *
      gaussConv g ((a * ((n + 1 : ℕ) : ℝ) ^ (2 / 3 : ℝ) : ℝ) : ℂ) *
      Complex.exp (-(s * ((a * ((n + 1 : ℕ) : ℝ) ^ (2 / 3 : ℝ) : ℝ) : ℂ)))) -
    ∫ u in Set.Ioi (0 : ℝ), gaussConv g u * Complex.exp (-(s * u))

end

section
open Filter
open scoped Topology
/-- Remove the pole of ζ at one using its residue. -/
def regularZeta : ℂ → ℂ := Function.update (fun s => (s - 1) * riemannZeta s) 1 1

end

section
open Metric Set
open scoped ComplexConjugate Topology
/-- The reciprocal continued across the pole at one. -/
def zetaReciprocal (s : ℂ) : ℂ := (s - 1) / regularZeta s

/-- P(t) in Lemma 4.2. -/
def reciprocalP (t : ℝ) := Real.log (20 * (|t| + 5) ^ 2)

end

section
open Filter
/-- Real parts of the nontrivial zeros in the statement of Mathlib's RH. -/
def zeroRealParts : Set ℝ :=
  {x | ∃ s : ℂ, riemannZeta s = 0 ∧ (¬ ∃ n : ℕ, s = -2 * (n + 1)) ∧ s ≠ 1 ∧ s.re = x}

/-- The nonnegative logarithmic growth exponent of the negative part. -/
noncomputable def negativePartExponent (J X : ℕ → ℝ) (n : ℕ) : ℝ :=
  Real.log (1 + max 0 (-J n)) / Real.log (X n)

/-- The paper indexes samples from 1. Repeat the first scale at the unused
index 0 so that the denominator in D5 is positive at every natural number. -/
def sampleScale (a : ℝ) (n : ℕ) : ℝ :=
  Real.exp (a * ((max n 1 : ℕ) : ℝ) ^ (2 / 3 : ℝ))

end

section
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
/-- The sampled reconstruction J_K(Xₙ) = J_{H_K, T_K}(Xₙ) of Theorem 4.3, with Xₙ =
`sampleScale a n` and the cutoffs (3.4). -/
def sampledJ (a K : ℝ) (n : ℕ) : ℝ :=
  quadJ (sampleScale a n) (cutoffH K (sampleScale a n)) (cutoffT K (sampleScale a n))

end

section
open Finset
/-- E23. The constant Z = ∑_{a ≥ 1} a^(−3/2) of the proof of Theorem 5.1 (the term a = 0 is
zero in Lean). It equals ζ(3/2); that value is not used. -/
def zetaThreeHalves : ℝ := ∑' a : ℕ, 1 / (a : ℝ) ^ (3 / 2 : ℝ)

end

section
open Finset
open MeasureTheory ProbabilityTheory
/-- E24. The Gaussian moment E[e^(Z/2 + Z₊/4)] for a standard Gaussian Z, the factor in the
constant C′ = Z C E[e^(Z/2 + Z₊/4)] of the bound for V*. -/
def transferMoment : ℝ :=
  ∫ z, Real.exp (z / 2 + max z 0 / 4) ∂gaussianReal 0 1

end

section
open Finset
open MeasureTheory ProbabilityTheory
open Filter Topology
/-- E26. B_η(x) = exp((log x)^(1/2) (log log x)^(5/2+η)) (Balazard–de Roton), held constant below
log x = U. -/
def balazardEnvelope (η U x : ℝ) : ℝ :=
  Real.exp (Real.sqrt (max (Real.log x) U) * Real.log (max (Real.log x) U) ^ (5 / 2 + η))

/-- E26. B_C(x) = exp(C √(log x / log log x)) (Bui–Florea–Heycock), held constant below
log x = U. -/
def bfhEnvelope (C U x : ℝ) : ℝ :=
  Real.exp (C * Real.sqrt (max (Real.log x) U / Real.log (max (Real.log x) U)))

end

section
open MeasureTheory Filter
open scoped Topology
/-- Logarithmic exponent B(L) in the smoothed estimate. -/
def smoothBexp (L : ℝ) := 16 + 9 * Real.log (4 * L)

/-- Polynomial degree parameter M(L) in the smoothed estimate. -/
def smoothMexp (L : ℝ) := 2 * smoothBexp L + 1

/-- Explicit majorant in (5.5). -/
def smoothMajor (L : ℝ) :=
  (20 : ℝ) ^ smoothBexp L * (5 + Real.sqrt (2 * smoothMexp L)) ^ smoothMexp L

end

section
open Complex Filter Topology
/-- E12. Dirichlet GRH as a named hypothesis: every zero s of a Dirichlet L-function (Mathlib's
`DirichletCharacter.LFunction`, every modulus N ≥ 1) with 0 < Re s < 1 has Re s = 1/2. -/
def DirichletGRH : Prop :=
  ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ),
    0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2

end

section
open MeasureTheory Filter
open scoped Topology ArithmeticFunction.vonMangoldt
/-- The Gaussian average (6.3): A(u) = (2π)^(−1/2) ∫₀^∞ e^v R(e^v) e^(−(v−u)²/2) dv. -/
def logGaussSmooth (R : ℝ → ℝ) (u : ℝ) : ℝ :=
  (Real.sqrt (2 * Real.pi))⁻¹ *
    ∫ v in Set.Ioi (0 : ℝ), Real.exp v * R (Real.exp v) * Real.exp (-(v - u) ^ 2 / 2)

/-- The weighted sum ∑_{1 ≤ m ≤ y} a(m)(m⁻¹ − y⁻¹) of (6.1). -/
def weightedSum (a : ℕ → ℝ) (y : ℝ) : ℝ :=
  ∑ m ∈ Finset.Icc 1 ⌊y⌋₊, a m * ((m : ℝ)⁻¹ - y⁻¹)

/-- The constant c = lim_{y → ∞} (∑_{m ≤ y} a(m)(m⁻¹ − y⁻¹) − κ log y), when the limit exists. -/
def weightedConstant (a : ℕ → ℝ) (κ : ℝ) : ℝ :=
  limUnder atTop (fun y : ℝ => weightedSum a y - κ * Real.log y)

/-- The remainder (6.2): R(y) = S(y) − κ log y − c. -/
def weightedRemainder (a : ℕ → ℝ) (κ y : ℝ) : ℝ :=
  weightedSum a y - κ * Real.log y - weightedConstant a κ

/-- The coefficients of (6.1): Λ(m)(1 − (m/D)) when m ≡ 1 (mod q), and 0 otherwise. For a prime D
the Jacobi symbol (m/D) is the Legendre character χ_D(m). -/
def inertCoeff (q D m : ℕ) : ℝ :=
  if (m : ZMod q) = 1 then Λ m * (1 - (jacobiSym m D : ℝ)) else 0

/-- R_D(y) = S_D(y) − log y/φ(q) − c_D of (6.2). -/
def inertRemainder (q D : ℕ) (y : ℝ) : ℝ :=
  weightedRemainder (inertCoeff q D) (Nat.totient q : ℝ)⁻¹ y

/-- A_D(u) of (6.3). -/
def inertSmooth (q D : ℕ) (u : ℝ) : ℝ := logGaussSmooth (inertRemainder q D) u

/-- The prime-only coefficients: log p (1 − (p/D)) at primes p ≡ 1 (mod q), and 0 otherwise. -/
def inertPrimeCoeff (q D m : ℕ) : ℝ :=
  if m.Prime ∧ (m : ZMod q) = 1 then Real.log m * (1 - (jacobiSym m D : ℝ)) else 0

/-- R'_D(y) = S'_D(y) − log y/φ(q) − c'_D, the prime-only remainder. -/
def inertPrimeRemainder (q D : ℕ) (y : ℝ) : ℝ :=
  weightedRemainder (inertPrimeCoeff q D) (Nat.totient q : ℝ)⁻¹ y

/-- A'_D(u): the Gaussian average (6.3) of the prime-only remainder. -/
def inertPrimeSmooth (q D : ℕ) (u : ℝ) : ℝ := logGaussSmooth (inertPrimeRemainder q D) u

end

section
open Finset ArithmeticFunction
open MeasureTheory
/-- Squared normalized value at the integer part of t. -/
def momentDensity (g : ℕ → ℝ) (t : ℝ) : ℝ := (g ⌊t⌋₊ / t)^2

/-- Integral of the squared normalized values from 1 to X. -/
def squareIntegral (g : ℕ → ℝ) (X : ℝ) : ℝ := ∫ t in (1 : ℝ)..X, momentDensity g t

/-- Uniform logarithmic bound on the square integral for real X ≥ 1. -/
def WeakMeanSquare (g : ℕ → ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ X : ℝ, 1 ≤ X → squareIntegral g X ≤ C * Real.log (2 * X)

end

section
open Finset ArithmeticFunction
/-- Real-valued Mertens partial sum. -/
def mertensReal (n : ℕ) : ℝ := mertens n

/-- Squared rank discrepancy summed over the positive Farey nodes. -/
def nodeEnergy (n : ℕ) : ℝ := energy (positiveNodes n).card (node n)

/-- Logarithmic energy bound on every integer block (N, 2N]. -/
def DyadicFareyBound : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, 1 ≤ N →
    (∑ n ∈ Ioc N (2*N), nodeEnergy n) ≤ C * Real.log (2 * N)

end

section
open Complex Finset Filter Topology
/-- Supporting result for Lemma 7.2. Finiteness gives the truncation in the Ng input. -/
theorem finite_ordinates (T : ℝ) :
    {γ : ℝ | |γ| ≤ T ∧ riemannZeta (1 / 2 + (γ : ℂ) * I) = 0}.Finite :=
  Farey.finite_ordinates T

/-- F6. The ordinates with |γ| ≤ T, as a finite set. -/
def zerosUpTo (T : ℝ) : Finset ℝ := (finite_ordinates T).toFinset

/-- F6. The negative-moment hypothesis (7.6) with constant C:
J₋₁(T) = ∑_{0<γ≤T} 1/|ζ′(ρ)|² ≤ C T for T ≥ 1. -/
def NegativeMoment (C : ℝ) : Prop :=
  ∀ T : ℝ, 1 ≤ T → ∑ γ ∈ (zerosUpTo T).filter (fun γ => 0 < γ),
    1 / ‖deriv riemannZeta (1 / 2 + (γ : ℂ) * I)‖ ^ 2 ≤ C * T

/-- F6. The ordinates γ of the zeros ρ = 1/2 + iγ of ζ on the critical line. Under RH these are
all the nontrivial zeros. -/
def zetaOrdinates : Set ℝ := {γ | riemannZeta (1 / 2 + (γ : ℂ) * I) = 0}

/-- F6. Simplicity of the zeros on the critical line. -/
def SimpleZeros : Prop := ∀ γ ∈ zetaOrdinates, deriv riemannZeta (1 / 2 + (γ : ℂ) * I) ≠ 0

end

section
open Complex Finset Filter Topology
open MeasureTheory
/-- F7. The mean square ‖h‖_Y² = (1/Y) ∫₀^Y |h(u)|² du. -/
def meanSq (h : ℝ → ℂ) (Y : ℝ) : ℝ := (1 / Y) * ∫ u in (0 : ℝ)..Y, ‖h u‖ ^ 2

/-- F7. lim_{T→∞} limsup_{Y→∞} ‖g − P_T‖_Y = 0, written with ε: for every ε > 0 there is T₀ such
that for every T ≥ T₀ the mean square ‖g − P_T‖_Y² is at most ε for all large Y. This is the form of
(7.8) (g = U, P_T = P_{M,T}) and of (7.11) (g = e^(−u/2)F(e^u), P_T as in (7.9)). -/
def SpectralApprox (g : ℝ → ℝ) (P : ℝ → ℝ → ℂ) : Prop :=
  ∀ ε > 0, ∃ T₀ : ℝ, ∀ T ≥ T₀, ∃ Y₀ : ℝ, ∀ Y ≥ Y₀, meanSq (fun u => (g u : ℂ) - P T u) Y ≤ ε

/-- F7. U(u) = e^(−u/2) M(e^u), with M(x) = M(⌊x⌋); U(u) = 0 for u < 0. -/
def uMertens (u : ℝ) : ℝ := Real.exp (-u / 2) * mertensReal ⌊Real.exp u⌋₊

end

section
open Complex Finset Filter Topology
/-- F5. The trigonometric polynomial P(u) = ∑_{γ∈s} c(γ) e^{iγu}. -/
def trigPoly (s : Finset ℝ) (c : ℝ → ℂ) (u : ℝ) : ℂ :=
  ∑ γ ∈ s, c γ * Complex.exp (((γ * u : ℝ) : ℂ) * Complex.I)

end

section
open Complex Finset Filter Topology
open MeasureTheory
/-- F7. The coefficients 1/(ρζ′(ρ)) of Ng's polynomial. -/
def ngCoeff (γ : ℝ) : ℂ :=
  1 / ((1 / 2 + (γ : ℂ) * I) * deriv riemannZeta (1 / 2 + (γ : ℂ) * I))

/-- F7. P_{M,T}(u) = ∑_{|γ|≤T} e^(iγu)/(ρζ′(ρ)) of (7.8). -/
def ngPoly (T u : ℝ) : ℂ := trigPoly (zerosUpTo T) ngCoeff u

end

section
open Complex Finset Filter Topology
/-- F6. c_ρ = ζ(1 + ρ)/(ρ ζ′(ρ)) of (7.9), with ρ = 1/2 + iγ. -/
def spectralCoeff (γ : ℝ) : ℂ :=
  riemannZeta (1 + (1 / 2 + (γ : ℂ) * I)) /
    ((1 / 2 + (γ : ℂ) * I) * deriv riemannZeta (1 / 2 + (γ : ℂ) * I))

/-- F6. κ_F = ∑_ρ |c_ρ|² of (7.10). -/
def kappaF : ℝ := ∑' γ : zetaOrdinates, ‖spectralCoeff γ‖ ^ 2

end

section
open Finset Filter Topology ArithmeticFunction
/-- ζ(k) = ∑_{n≥1} n^(−k) as a real number (the n = 0 term is 0). -/
def zetaReal (k : ℕ) : ℝ := ∑' n : ℕ, 1 / (n : ℝ) ^ k

end

section
open Finset Filter Topology MeasureTheory
/-- C_F = π² κ_F/(36 ζ(3)) of (7.13). -/
def fareyConst : ℝ := Real.pi ^ 2 * kappaF / (36 * zetaReal 3)

end

section
open Finset Filter Topology MeasureTheory ArithmeticFunction
/-- The pointwise half of Ng's (7.7): |M(n)| ≤ C √n (1 + log n)^{3/2}. Since M(x) = M(⌊x⌋),
this is the paper's bound for real x ≥ 1. -/
def MertensPointwise : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧
    ∀ n : ℕ, |mertensReal n| ≤ C * Real.sqrt n * (1 + Real.log n) ^ ((3 : ℝ) / 2)

end

section
open Finset
open MeasureTheory
/-- Equation 1.1. Optimal transport. -/
theorem transport_formula (n : ℕ) (hn : 0 < n) :
    IsLeast {c : ℝ | ∃ π : Plan, Admissible (positiveNodes n).card π ∧
        evaluatePlan (positiveNodes n).card π (quadraticCost (node n)) = c}
      (energy (positiveNodes n).card (node n) / (positiveNodes n).card +
        1 / (3*((positiveNodes n).card : ℝ)^2)) :=
  Farey.transport_formula n hn

end

section
open Finset MeasureTheory
/-- Equation 1.2. Sobolev quadrature. -/
theorem sobolev_eq_transport (n : ℕ) (hn : 0 < n) :
    IsGreatest {e : ℝ | ∃ f, SobolevBall f ∧ e = |quadError n f|}
      (Real.sqrt (sInf {c : ℝ | ∃ π : Plan, Admissible (positiveNodes n).card π ∧
        evaluatePlan (positiveNodes n).card π (quadraticCost (node n)) = c})) :=
  Farey.sobolev_eq_transport n hn

/-- Lemma 2.1. Quadratic identity. -/
theorem lemma_2_1 (n : ℕ) (hn : 0 < n) :
    12 * (positiveNodes n).card * energy (positiveNodes n).card (node n) + 1 = gcdForm n ∧
      gcdForm n = ∑ d ∈ Icc 1 n, weight d * fareyF (n / d) ^ 2 :=
  Farey.lemma_2_1 n hn

end

section
open MeasureTheory ProbabilityTheory Filter
open scoped Topology ENNReal
universe u
variable {Ω : Type u} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} {X : Ω → ℝ}
/-- Lemma 2.2. Positivity principle. -/
theorem laplace_singular_at_abscissa (hX : ∀ᵐ x ∂μ, X x ≤ 0) {c : ℝ}
    (hc : IsAbscissa (fun t => t ∈ integrableExpSet X μ) c)
    {f : ℂ → ℂ} {ε : ℝ} (hε : 0 < ε)
    (hf : DifferentiableOn ℂ f (Metric.ball (c : ℂ) ε)) :
    ¬ Set.EqOn f (complexMGF X μ) (Metric.ball (c : ℂ) ε ∩ {s : ℂ | c < s.re}) :=
  Farey.laplace_singular_at_abscissa hX hc hε hf

/-- Lemma 2.2. Positivity principle. -/
theorem laplace_abscissa_le_of_regular (hX : ∀ᵐ x ∂μ, X x ≤ 0) {c θ : ℝ}
    (hc : IsAbscissa (fun t => t ∈ integrableExpSet X μ) c)
    {U : Set ℂ} (hU : IsOpen U) {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f U)
    (hreal : ∀ y : ℝ, θ < y → (y : ℂ) ∈ U)
    (hEq : ∀ s ∈ U, c < s.re → f s = complexMGF X μ s) : c ≤ θ :=
  Farey.laplace_abscissa_le_of_regular hX hc hU hf hreal hEq

end

section
open MeasureTheory ProbabilityTheory Filter
open scoped Topology ENNReal
/-- Lemma 2.2. Positivity principle. -/
theorem sampled_singular_at_abscissa {w u : ℕ → ℝ} (hw : ∀ n, 0 ≤ w n) (hu : ∀ n, 0 ≤ u n)
    {c : ℝ} (hc : IsAbscissa (fun t => Summable (fun n => w n * Real.exp (-t * u n))) c)
    {f : ℂ → ℂ} {ε : ℝ} (hε : 0 < ε)
    (hf : DifferentiableOn ℂ f (Metric.ball (c : ℂ) ε)) :
    ¬ Set.EqOn f (sampledSeries w u) (Metric.ball (c : ℂ) ε ∩ {s : ℂ | c < s.re}) :=
  Farey.sampled_singular_at_abscissa hw hu hc hε hf

end

section
open MeasureTheory ProbabilityTheory Filter
open scoped Topology ENNReal
open Set
/-- Lemma 2.2. Positivity principle. -/
theorem mellin_singular_at_abscissa {g : ℝ → ℝ}
    (hm : AEMeasurable g (volume.restrict (Ici 1)))
    (hg : ∀ᵐ x ∂volume.restrict (Ici 1), 0 ≤ g x)
    {c : ℝ} (hc : IsAbscissa (fun t => IntegrableOn
      (fun x : ℝ => g x * x ^ (-t - 1)) (Ici 1)) c)
    {f : ℂ → ℂ} {ε : ℝ} (hε : 0 < ε)
    (hf : DifferentiableOn ℂ f (Metric.ball (c : ℂ) ε)) :
    ¬ Set.EqOn f (positiveMellin g) (Metric.ball (c : ℂ) ε ∩ {s : ℂ | c < s.re}) :=
  Farey.mellin_singular_at_abscissa hm hg hc hε hf

end

section
open Finset Real
/-- Theorem 3.1. Gaussian reconstruction. -/
theorem theorem_3_1 {K : ℝ} (hK : 0 ≤ K) :
    ∃ C : ℝ, ∀ X : ℝ, 0 < X → 1 ≤ Real.log X →
      |quadJ X (cutoffH K X) (cutoffT K X) + smoothV X / Real.sqrt X| ≤
        C * Real.log X ^ (-K - 1 / 2) :=
  Farey.theorem_3_1 hK

end

section
open MeasureTheory ProbabilityTheory Set
open scoped NNReal
/-- Lemma 4.1. Holomorphic quadrature. -/
theorem lemma_4_1 {a C : ℝ} (ha : 0 < a) {g : ℝ → ℂ} (hg : AEStronglyMeasurable g)
    (hC : ∀ v, ‖g v‖ ≤ C * Real.exp v) :
    (∀ s : ℂ, 1 < s.re →
      (Summable fun n : ℕ => ‖((2 * a / 3 * ((n + 1 : ℕ) : ℝ) ^ (-(1 / 3) : ℝ) : ℝ) : ℂ) *
        gaussConv g ((a * ((n + 1 : ℕ) : ℝ) ^ (2 / 3 : ℝ) : ℝ) : ℂ) *
        Complex.exp (-(s * ((a * ((n + 1 : ℕ) : ℝ) ^ (2 / 3 : ℝ) : ℝ) : ℂ)))‖) ∧
      IntegrableOn (fun u : ℝ => gaussConv g u * Complex.exp (-(s * u))) (Set.Ioi 0)) ∧
    ∃ G : ℂ → ℂ, DifferentiableOn ℂ G {s : ℂ | 1 - 9 * Real.pi ^ 2 / (2 * a ^ 3) < s.re} ∧
      ∀ s : ℂ, 1 < s.re → G s = quadratureError a g s :=
  Farey.lemma_4_1 ha hg hC

/-- Lemma 4.1. Holomorphic quadrature. -/
theorem lemma_4_1_unique {a : ℝ} {g : ℝ → ℂ} {G₁ G₂ : ℂ → ℂ}
    (h₁ : DifferentiableOn ℂ G₁ {s : ℂ | 1 - 9 * Real.pi ^ 2 / (2 * a ^ 3) < s.re})
    (h₂ : DifferentiableOn ℂ G₂ {s : ℂ | 1 - 9 * Real.pi ^ 2 / (2 * a ^ 3) < s.re})
    (e₁ : ∀ s : ℂ, 1 < s.re → G₁ s = quadratureError a g s)
    (e₂ : ∀ s : ℂ, 1 < s.re → G₂ s = quadratureError a g s)
    (ha : 0 < a) :
    Set.EqOn G₁ G₂ {s : ℂ | 1 - 9 * Real.pi ^ 2 / (2 * a ^ 3) < s.re} :=
  Farey.lemma_4_1_unique h₁ h₂ e₁ e₂ ha

end

section
open Metric Set
open scoped ComplexConjugate Topology
/-- Lemma 4.2. Reciprocal zeta estimate. -/
theorem local_reciprocal {β L : ℝ} {s : ℂ} (hβ : 1 / 2 ≤ β)
    (hz : ∀ v : ℂ, β < v.re → v ≠ 1 → riemannZeta v ≠ 0)
    (hL : 1 ≤ L) (hσ : β + 1 / L ≤ s.re) (h2 : s.re ≤ 2) :
    ‖zetaReciprocal s‖ ≤ (|s.im| + 5) * Real.exp (16 * reciprocalP s.im) *
      (4 * L) ^ (9 * reciprocalP s.im) :=
  Farey.local_reciprocal hβ hz hL hσ h2

end

section
open Complex
/-- Lemma 4.2. Reciprocal zeta estimate. -/
theorem local_reciprocal_theta_unconditional {L : ℝ} {s : ℂ} (hL : 1 ≤ L)
    (hσ : sSup zeroRealParts + 1 / L ≤ s.re) (h2 : s.re ≤ 2) :
    ‖zetaReciprocal s‖ ≤ (|s.im| + 5) * Real.exp (16 * reciprocalP s.im) *
      (4 * L) ^ (9 * reciprocalP s.im) :=
  Farey.local_reciprocal_theta_unconditional hL hσ h2

end

section
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
/-- Theorem 4.3. Exact sampled exponent. -/
theorem theorem_4_3 {a K : ℝ} (ha : 0 < a) (ha3 : a ≤ (9 * Real.pi ^ 2) ^ (1 / 3 : ℝ))
    (hK : 0 ≤ K) :
    IsBoundedUnder (· ≤ ·) atTop (negativePartExponent (sampledJ a K) (sampleScale a)) ∧
      limsup (negativePartExponent (sampledJ a K) (sampleScale a)) atTop =
        sSup zeroRealParts - 1 / 2 :=
  Farey.theorem_4_3 ha ha3 hK

/-- Corollary 4.4. One-sided RH criterion. -/
theorem corollary_4_4 {a K : ℝ} (ha : 0 < a) (ha3 : a ≤ (9 * Real.pi ^ 2) ^ (1 / 3 : ℝ))
    (hK : 0 ≤ K) :
    RiemannHypothesis ↔ ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 ≤ C ∧
      ∀ n ≥ 1, -(C * (sampleScale a n) ^ ε) ≤ sampledJ a K n :=
  Farey.corollary_4_4 ha ha3 hK

/-- Corollary 4.4. One-sided RH criterion. -/
theorem corollary_4_4_violations {a K : ℝ} (ha : 0 < a)
    (ha3 : a ≤ (9 * Real.pi ^ 2) ^ (1 / 3 : ℝ)) (hK : 0 ≤ K) (hoff : ¬ RiemannHypothesis) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ C : ℝ, ∀ N : ℕ, ∃ n ≥ N,
      sampledJ a K n < -(C * (sampleScale a n) ^ ε) :=
  Farey.corollary_4_4_violations ha ha3 hK hoff

end

section
open MeasureTheory Filter
open scoped Topology
/-- Theorem 5.1. Mertens transfer under RH. -/
theorem mertens_transfer_of_profile (hrh : RiemannHypothesis) {B : ℝ → ℝ} {C c θ L₀ : ℝ}
    (hB : MonotoneOn B (Set.Ici 1)) (hBpos : ∀ x : ℝ, 1 ≤ x → 0 < B x)
    (hM : ∀ n : ℕ, 1 ≤ n → |(mertens n : ℝ)| ≤ C * Real.sqrt n * B n)
    (hprof : ∀ x : ℝ, 1 ≤ x → ∀ z : ℝ, 0 ≤ z → B (x * Real.exp z) ≤ Real.exp (z / 4) * B x)
    (hc : 0 < c) (hθ : θ < 1) (hL₀ : 0 < L₀)
    (hg : ∀ L : ℝ, L₀ ≤ L → 0 < Real.log (B (Real.exp L)) ∧
      Real.log (B (Real.exp (L / 2))) ≤ θ * Real.log (B (Real.exp L)) ∧
      ∀ u v : ℝ, L / 2 ≤ v → v ≤ u → u ≤ L →
        c * (u - v) * Real.log (B (Real.exp L)) / L ≤
          Real.log (B (Real.exp u)) - Real.log (B (Real.exp v))) :
    (∀ x : ℝ, 1 ≤ x → |(mertens ⌊x⌋₊ : ℝ)| + |fareyF ⌊x⌋₊| ≤
      (1 + zetaThreeHalves) * C * Real.sqrt x * B x) ∧
    (∃ A : ℝ, ∀ n : ℕ, 1 ≤ n → L₀ ≤ Real.log n →
      energy (positiveNodes n).card (node n) ≤
        A * B n ^ 2 * (1 + Real.log n / Real.log (B n)) / n) ∧
    (∀ X : ℝ, 1 ≤ X → |signedV X| + |smoothV X| ≤
      zetaThreeHalves * C * (1 + transferMoment) * Real.sqrt X * B X) ∧
    (∀ K : ℝ, 0 ≤ K → ∃ CK : ℝ, ∀ X : ℝ, 0 < X → 1 ≤ Real.log X →
      |quadJ X (cutoffH K X) (cutoffT K X)| ≤ CK * B X) :=
  Farey.mertens_transfer_of_profile hrh hB hBpos hM hprof hc hθ hL₀ hg

/-- Theorem 5.1. Mertens transfer under RH. -/
theorem mertens_transfer_balazard (hrh : RiemannHypothesis) (η : ℝ) :
    ∃ U₀ : ℝ, 0 < U₀ ∧ ∀ U : ℝ, U₀ ≤ U → ∀ C : ℝ,
      (∀ n : ℕ, 1 ≤ n → |(mertens n : ℝ)| ≤ C * Real.sqrt n * balazardEnvelope η U n) →
      ∃ L₀ : ℝ, 0 < L₀ ∧
        (∀ x : ℝ, 1 ≤ x → |(mertens ⌊x⌋₊ : ℝ)| + |fareyF ⌊x⌋₊| ≤
          (1 + zetaThreeHalves) * C * Real.sqrt x * balazardEnvelope η U x) ∧
        (∃ A : ℝ, ∀ n : ℕ, 1 ≤ n → L₀ ≤ Real.log n →
          energy (positiveNodes n).card (node n) ≤ A * balazardEnvelope η U n ^ 2 *
            (1 + Real.log n / Real.log (balazardEnvelope η U n)) / n) ∧
        (∀ X : ℝ, 1 ≤ X → |signedV X| + |smoothV X| ≤
          zetaThreeHalves * C * (1 + transferMoment) * Real.sqrt X * balazardEnvelope η U X) ∧
        (∀ K : ℝ, 0 ≤ K → ∃ CK : ℝ, ∀ X : ℝ, 0 < X → 1 ≤ Real.log X →
          |quadJ X (cutoffH K X) (cutoffT K X)| ≤ CK * balazardEnvelope η U X) :=
  Farey.mertens_transfer_balazard hrh η

/-- Theorem 5.1. Mertens transfer under RH. -/
theorem mertens_transfer_bfh (hrh : RiemannHypothesis) {C : ℝ} (hC : 0 < C) :
    ∃ U₀ : ℝ, 0 < U₀ ∧ ∀ U : ℝ, U₀ ≤ U → ∀ C' : ℝ,
      (∀ n : ℕ, 1 ≤ n → |(mertens n : ℝ)| ≤ C' * Real.sqrt n * bfhEnvelope C U n) →
      ∃ L₀ : ℝ, 0 < L₀ ∧
        (∀ x : ℝ, 1 ≤ x → |(mertens ⌊x⌋₊ : ℝ)| + |fareyF ⌊x⌋₊| ≤
          (1 + zetaThreeHalves) * C' * Real.sqrt x * bfhEnvelope C U x) ∧
        (∃ A : ℝ, ∀ n : ℕ, 1 ≤ n → L₀ ≤ Real.log n →
          energy (positiveNodes n).card (node n) ≤ A * bfhEnvelope C U n ^ 2 *
            (1 + Real.log n / Real.log (bfhEnvelope C U n)) / n) ∧
        (∀ X : ℝ, 1 ≤ X → |signedV X| + |smoothV X| ≤
          zetaThreeHalves * C' * (1 + transferMoment) * Real.sqrt X * bfhEnvelope C U X) ∧
        (∀ K : ℝ, 0 ≤ K → ∃ CK : ℝ, ∀ X : ℝ, 0 < X → 1 ≤ Real.log X →
          |quadJ X (cutoffH K X) (cutoffT K X)| ≤ CK * bfhEnvelope C U X) :=
  Farey.mertens_transfer_bfh hrh hC

/-- Theorem 5.2. Smoothed bound under RH. -/
theorem abs_smoothV_div_sqrt_le_of_rh (hrh : RiemannHypothesis) {X : ℝ} (hX : 0 < X)
    (hL : 1 ≤ Real.log X) :
    |smoothV X| / Real.sqrt X ≤ 100 * smoothMajor (Real.log X) :=
  Farey.abs_smoothV_div_sqrt_le_of_rh hrh hX hL

/-- Theorem 5.2. Smoothed bound under RH. -/
theorem abs_quadJ_le_exp_of_rh (hrh : RiemannHypothesis) {K : ℝ} (hK : 0 ≤ K) :
    ∃ C : ℝ, ∀ X : ℝ, 0 < X → Real.exp 1 ≤ Real.log X →
      |quadJ X (cutoffH K X) (cutoffT K X)| ≤
        Real.exp (9 * Real.log (Real.log X) * Real.log (Real.log (Real.log X)) +
          C * Real.log (Real.log X)) :=
  Farey.abs_quadJ_le_exp_of_rh hrh hK

/-- Corollary 5.3. Explicit cutoff under RH. -/
theorem abs_quadJ_explicit_cutoff_of_rh (hrh : RiemannHypothesis) {X : ℝ} (hX : 0 < X)
    (hL : 2 * 10 ^ 7 ≤ Real.log X) :
    |quadJ X ⌈Real.sqrt X * Real.exp (2 * Real.sqrt (Real.log X))⌉₊
        (4 * Real.sqrt (Real.log X))| ≤ Real.exp (3 * Real.sqrt (Real.log X)) :=
  Farey.abs_quadJ_explicit_cutoff_of_rh hrh hX hL

end

section
open Complex
/-- Theorem 6.1. Inert primes under Dirichlet GRH. -/
theorem inertSmooth_le_exp_of_grh (hGRH : DirichletGRH) {q D : ℕ} [NeZero q] [Fact D.Prime]
    (hD : D ≠ 2) (hDq : ¬ D ∣ q) :
    ∃ C : ℝ, ∀ u : ℝ, |inertSmooth q D u| ≤ C * Real.exp (u / 2) ∧
      |inertPrimeSmooth q D u| ≤ C * Real.exp (u / 2) :=
  Farey.inertSmooth_le_exp_of_grh hGRH hD hDq

/-- Theorem 6.1. Inert primes under Dirichlet GRH, averaged over a finite family.
The family P may be empty. Then `(P.card : ℝ)⁻¹ = 0` in Lean, so both displayed averages are 0
by convention and the bounds are trivial. For nonempty P they are the ordinary arithmetic means. -/
theorem inert_family_average_le_exp_of_grh (hGRH : DirichletGRH) {q : ℕ} [NeZero q]
    {P : Finset ℕ} (hP : ∀ D ∈ P, D.Prime ∧ D ≠ 2 ∧ ¬ D ∣ q) :
    ∃ K : ℝ, ∀ (a : ℝ) (n : ℕ),
      |(P.card : ℝ)⁻¹ * ∑ D ∈ P, inertSmooth q D (a * (n : ℝ) ^ (2 / 3 : ℝ))| ≤
          K * Real.exp (a * (n : ℝ) ^ (2 / 3 : ℝ) / 2) ∧
        |(P.card : ℝ)⁻¹ * ∑ D ∈ P, inertPrimeSmooth q D (a * (n : ℝ) ^ (2 / 3 : ℝ))| ≤
          K * Real.exp (a * (n : ℝ) ^ (2 / 3 : ℝ) / 2) :=
  Farey.inert_family_average_le_exp_of_grh (q := q) hGRH hP

end

section
open Finset ArithmeticFunction
open MeasureTheory
/-- Theorem 7.1. Weak Mertens equivalence. -/
theorem weak_mertens_iff_farey_integral :
    WeakMeanSquare mertensReal ↔ WeakMeanSquare fareyF :=
  Farey.weak_mertens_iff_farey_integral

/-- Theorem 7.1. Weak Mertens equivalence. -/
theorem weak_farey_integral_iff_dyadic : WeakMeanSquare fareyF ↔ DyadicFareyBound :=
  Farey.weak_farey_integral_iff_dyadic

end

section
open Complex Finset Filter Topology
open MeasureTheory
/-- Lemma 7.2. Spectral approximation. -/
theorem lemma_7_2 {C : ℝ} (hC : NegativeMoment C) (hs : SimpleZeros)
    (h77 : WeakMeanSquare mertensReal) (h78 : SpectralApprox uMertens ngPoly) :
    Tendsto (fun X => squareIntegral fareyF X / Real.log X) atTop (𝓝 kappaF) ∧ 0 < kappaF :=
  Farey.lemma_7_2 hC hs h77 h78

end

section
open Finset Filter Topology MeasureTheory
/-- Theorem 7.3. Conditional density limit. -/
theorem theorem_7_3 {C : ℝ} (hC : NegativeMoment C) (hs : SimpleZeros)
    (h77 : WeakMeanSquare mertensReal) (h78 : SpectralApprox uMertens ngPoly) :
    0 < fareyConst ∧
      Tendsto (fun N : ℕ => (1 / (N : ℝ)) *
        ∑ n ∈ Ioc N (2 * N), |n * nodeEnergy n / Real.log n - fareyConst|) atTop (𝓝 0) ∧
      (∀ ε > 0, Tendsto (fun X : ℕ => (((Icc 2 X).filter fun n =>
        ε < |n * nodeEnergy n / Real.log n - fareyConst|).card : ℝ) / X) atTop (𝓝 0)) ∧
      Tendsto (fun N : ℕ => (∑ n ∈ Ioc N (2 * N), nodeEnergy n) / Real.log N) atTop
        (𝓝 (fareyConst * Real.log 2)) :=
  Farey.theorem_7_3 hC hs h77 h78

/-- Theorem 7.3. Conditional density limit. -/
theorem theorem_7_3_exceptional {C : ℝ} (hC : NegativeMoment C)
    (h77 : WeakMeanSquare mertensReal) (h78 : SpectralApprox uMertens ngPoly) :
    ∃ S : Set ℕ, Tendsto (fun X : ℕ => ((S ∩ Set.Icc 1 X).ncard : ℝ) / X) atTop (𝓝 0) ∧
      Tendsto (fun n : ℕ => n * nodeEnergy n / Real.log n) (atTop ⊓ 𝓟 Sᶜ) (𝓝 fareyConst) :=
  Farey.theorem_7_3_exceptional hC h77 h78

end

section
open Finset Filter Topology MeasureTheory ArithmeticFunction
/-- Corollary 7.4. Bounds and applications. -/
theorem corollary_7_4 {C : ℝ} (hC : NegativeMoment C)
    (h77 : WeakMeanSquare mertensReal) (h77' : MertensPointwise)
    (h78 : SpectralApprox uMertens ngPoly) :
    (∃ K : ℝ, 0 ≤ K ∧
      ∀ n : ℕ, |fareyF n| ≤ K * Real.sqrt n * (1 + Real.log n) ^ ((3 : ℝ) / 2)) ∧
    (∃ K : ℝ, 0 ≤ K ∧ ∀ n : ℕ, 1 ≤ n → nodeEnergy n ≤ K * (1 + Real.log n) ^ 4 / n) ∧
    (∀ ε > 0, ∀ᶠ n : ℕ in atTop, fareyConst / 2 - ε < n * nodeEnergy n / Real.log n) :=
  Farey.corollary_7_4 hC h77 h77' h78

end
end
end FareyStatement

end

/-! Check every declaration requested by Comparator, including split results. -/

open Lean in
run_cmd do
  let targets := [
    ``FareyStatement.transport_formula,
    ``FareyStatement.sobolev_eq_transport,
    ``FareyStatement.lemma_2_1,
    ``FareyStatement.laplace_singular_at_abscissa,
    ``FareyStatement.laplace_abscissa_le_of_regular,
    ``FareyStatement.sampled_singular_at_abscissa,
    ``FareyStatement.mellin_singular_at_abscissa,
    ``FareyStatement.theorem_3_1,
    ``FareyStatement.lemma_4_1,
    ``FareyStatement.lemma_4_1_unique,
    ``FareyStatement.local_reciprocal,
    ``FareyStatement.local_reciprocal_theta_unconditional,
    ``FareyStatement.theorem_4_3,
    ``FareyStatement.corollary_4_4,
    ``FareyStatement.corollary_4_4_violations,
    ``FareyStatement.mertens_transfer_of_profile,
    ``FareyStatement.mertens_transfer_balazard,
    ``FareyStatement.mertens_transfer_bfh,
    ``FareyStatement.abs_smoothV_div_sqrt_le_of_rh,
    ``FareyStatement.abs_quadJ_le_exp_of_rh,
    ``FareyStatement.abs_quadJ_explicit_cutoff_of_rh,
    ``FareyStatement.inertSmooth_le_exp_of_grh,
    ``FareyStatement.inert_family_average_le_exp_of_grh,
    ``FareyStatement.weak_mertens_iff_farey_integral,
    ``FareyStatement.weak_farey_integral_iff_dyadic,
    ``FareyStatement.finite_ordinates,
    ``FareyStatement.lemma_7_2,
    ``FareyStatement.theorem_7_3,
    ``FareyStatement.theorem_7_3_exceptional,
    ``FareyStatement.corollary_7_4
  ]
  let permitted := #[`propext, `Classical.choice, `Quot.sound]
  for decl in targets do
    for ax in (← collectAxioms decl) do
      unless permitted.contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
