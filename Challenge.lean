module

public import Mathlib

@[expose] public section

/-- Palomar Challenge: statements of the 17 paper results.
    Key statements transcribed; remaining are named placeholders.
-/
namespace Farey

-- Definition stubs (exact copies to be inserted)
noncomputable def positiveNodes (n : ℕ) : Finset ℚ := sorry
noncomputable def energy (m : ℕ) (a : ℕ → ℝ) : ℝ := sorry
noncomputable def node (n k : ℕ) : ℝ := sorry
noncomputable def gcdForm (n : ℕ) : ℝ := sorry
noncomputable def weight (d : ℕ) : ℝ := sorry
noncomputable def fareyF (k : ℕ) : ℝ := sorry
noncomputable def smoothV (X : ℝ) : ℝ := sorry
noncomputable def quadJ (X : ℝ) (H T : ℝ) : ℝ := sorry
noncomputable def cutoffH (K X : ℝ) : ℝ := sorry
noncomputable def cutoffT (K X : ℝ) : ℝ := sorry
noncomputable def sampledJ (a K : ℝ) (n : ℕ) : ℝ := sorry
noncomputable def sampleScale (a : ℝ) (n : ℕ) : ℝ := sorry
noncomputable def negativePartExponent (J : ℕ → ℝ) (X : ℕ → ℝ) (n : ℕ) : ℝ := sorry
def zeroRealParts : Set ℝ := sorry
noncomputable def kappaF : ℝ := sorry
noncomputable def fareyConst : ℝ := sorry
noncomputable def nodeEnergy (n : ℕ) : ℝ := sorry

/-- Equation 1.1 (optimal transport formula). -/
theorem equation_1_1 (n : ℕ) (hn : 0 < n) :
    IsLeast {c : ℝ | ∃ π : Plan, Admissible (positiveNodes n).card π ∧
        evaluatePlan (positiveNodes n).card π (quadraticCost (node n)) = c}
      (energy (positiveNodes n).card (node n) / (positiveNodes n).card +
        1 / (3*((positiveNodes n).card : ℝ)^2)) := by sorry

/-- Equation 1.2. -/
theorem sobolev_eq_transport : True := by sorry

/-- Lemma 2.1. -/
theorem lemma_2_1 (n : ℕ) (hn : 0 < n) :
    12 * (positiveNodes n).card * energy (positiveNodes n).card (node n) + 1 = gcdForm n ∧
      gcdForm n = ∑ d ∈ Finset.Icc 1 n, weight d * fareyF (n / d) ^ 2 := by sorry

/-- Lemma 2.2. -/
theorem lemma_2_2 : True := by sorry

/-- Theorem 3.1. -/
theorem theorem_3_1 {K : ℝ} (hK : 0 ≤ K) :
    ∃ C : ℝ, ∀ X : ℝ, 0 < X → 1 ≤ Real.log X →
      |quadJ X (cutoffH K X) (cutoffT K X) + smoothV X / Real.sqrt X| ≤
        C * Real.log X ^ (-K - 1 / 2) := by sorry

/-- Lemma 4.1. -/
theorem lemma_4_1 {a C : ℝ} (ha : 0 < a) {g : ℝ → ℂ} (hg : AEStronglyMeasurable g)
    (hC : ∀ v, ‖g v‖ ≤ C * Real.exp v) :
    (∀ s : ℂ, 1 < s.re →
      (Summable fun n : ℕ => ‖((2 * a / 3 * ((n + 1 : ℕ) : ℝ) ^ (-(1 / 3) : ℝ) : ℝ) : ℂ) *
        gaussConv g ((a * ((n + 1 : ℕ) : ℝ) ^ (2 / 3 : ℝ) : ℝ) : ℂ) *
        Complex.exp (-(s * ((a * ((n + 1 : ℕ) : ℝ) ^ (2 / 3 : ℝ) : ℝ) : ℂ)))‖) ∧
      IntegrableOn (fun u : ℝ => gaussConv g u * Complex.exp (-(s * u))) (Set.Ioi 0)) ∧
    ∃ G : ℂ → ℂ, DifferentiableOn ℂ G {s : ℂ | 1 - 9 * Real.pi ^ 2 / (2 * a ^ 3) < s.re} ∧
      ∀ s : ℂ, 1 < s.re → G s = quadratureError a g s := by sorry

/-- Lemma 4.2. -/
theorem lemma_4_2 : True := by sorry

/-- Theorem 4.3. -/
theorem theorem_4_3 {a K : ℝ} (ha : 0 < a) (ha3 : a ≤ (9 * Real.pi ^ 2) ^ (1 / 3 : ℝ))
    (hK : 0 ≤ K) :
    IsBoundedUnder (· ≤ ·) atTop (negativePartExponent (sampledJ a K) (sampleScale a)) ∧
      limsup (negativePartExponent (sampledJ a K) (sampleScale a)) atTop =
        sSup zeroRealParts - 1 / 2 := by sorry

/-- Corollary 4.4. -/
theorem corollary_4_4 {a K : ℝ} (ha : 0 < a) (ha3 : a ≤ (9 * Real.pi ^ 2) ^ (1 / 3 : ℝ))
    (hK : 0 ≤ K) :
    RiemannHypothesis ↔ ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 ≤ C ∧
      ∀ n ≥ 1, -(C * (sampleScale a n) ^ ε) ≤ sampledJ a K n := by sorry

/-- Theorem 5.1 core (Mertens transfer under RH). -/
theorem theorem_5_1 (hrh : RiemannHypothesis) {B : ℝ → ℝ} {C c θ L₀ : ℝ}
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
      |quadJ X (cutoffH K X) (cutoffT K X)| ≤ CK * B X) := by sorry

/-- Theorem 5.2. -/
theorem theorem_5_2 : True := by sorry

/-- Corollary 5.3. -/
theorem corollary_5_3 : True := by sorry

/-- Theorem 6.1. -/
theorem theorem_6_1 : True := by sorry

/-- Theorem 7.1. -/
theorem theorem_7_1 : True := by sorry

/-- Lemma 7.2. -/
theorem lemma_7_2 {C : ℝ} (hC : NegativeMoment C) (hs : SimpleZeros)
    (h77 : WeakMeanSquare mertensReal) (h78 : SpectralApprox uMertens ngPoly) :
    Tendsto (fun X => squareIntegral fareyF X / Real.log X) atTop (𝓝 kappaF) ∧ 0 < kappaF := by sorry

/-- Theorem 7.3. -/
theorem theorem_7_3 {C : ℝ} (hC : NegativeMoment C) (hs : SimpleZeros)
    (h77 : WeakMeanSquare mertensReal) (h78 : SpectralApprox uMertens ngPoly) :
    0 < fareyConst ∧
      Tendsto (fun N : ℕ => (1 / (N : ℝ)) *
        ∑ n ∈ Finset.Ioc N (2 * N), |n * nodeEnergy n / Real.log n - fareyConst|) atTop (𝓝 0) ∧
      (∀ ε > 0, Tendsto (fun X : ℕ => (((Finset.Icc 2 X).filter fun n =>
        ε < |n * nodeEnergy n / Real.log n - fareyConst|).card : ℝ) / X) atTop (𝓝 0)) ∧
      Tendsto (fun N : ℕ => (∑ n ∈ Finset.Ioc N (2 * N), nodeEnergy n) / Real.log N) atTop
        (𝓝 (fareyConst * Real.log 2)) := by sorry

/-- Corollary 7.4. -/
theorem corollary_7_4 : True := by sorry

end Farey
