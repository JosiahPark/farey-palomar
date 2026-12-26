import Farey.Discrepancy
import Mathlib.Data.Rat.Lemmas
import Mathlib.Data.Finset.Sort
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

namespace Farey

/-- A finite search box; filtering by the canonical denominator removes spurious fractions. -/
def nodeCandidates (n : ℕ) : Finset ℚ :=
  ((Finset.Icc 0 n).product (Finset.Icc 1 n)).image
    (fun p : ℕ × ℕ => (p.1 : ℚ) / p.2)

/-- All reduced rational nodes in the closed unit interval, of order at most `n`. -/
def closedNodes (n : ℕ) : Finset ℚ :=
  (nodeCandidates n).filter fun q => 0 ≤ q ∧ q ≤ 1 ∧ q.den ≤ n

theorem mem_closedNodes (n : ℕ) (q : ℚ) :
    q ∈ closedNodes n ↔ 0 ≤ q ∧ q ≤ 1 ∧ q.den ≤ n := by
  constructor
  · exact fun h => (Finset.mem_filter.mp h).2
  · rintro ⟨h0, h1, hd⟩
    refine Finset.mem_filter.mpr ⟨?_, h0, h1, hd⟩
    have hnum : 0 ≤ q.num := Rat.num_nonneg.mpr h0
    have hbound : q.num ≤ (q.den : ℤ) := by
      have h := (div_le_one (show (0 : ℚ) < q.den by exact_mod_cast q.den_pos)).mp
        (show (q.num : ℚ) / q.den ≤ 1 by simpa only [Rat.num_div_den] using h1)
      exact_mod_cast h
    apply Finset.mem_image.mpr
    refine ⟨(q.num.toNat, q.den), Finset.mem_product.mpr ⟨?_, ?_⟩, ?_⟩
    · simp only [Finset.mem_Icc, Nat.zero_le, true_and]
      have : q.num.toNat ≤ q.den := by omega
      exact this.trans hd
    · exact Finset.mem_Icc.mpr ⟨q.den_pos, hd⟩
    · change (q.num.toNat : ℚ) / q.den = q
      have he : (q.num.toNat : ℚ) = (q.num : ℚ) := by
        exact_mod_cast Int.toNat_of_nonneg hnum
      rw [he, Rat.num_div_den]

/-- Positive Farey nodes: zero is omitted, one is retained for positive order. -/
def positiveNodes (n : ℕ) : Finset ℚ := (closedNodes n).erase 0

theorem mem_positiveNodes (n : ℕ) (q : ℚ) :
    q ∈ positiveNodes n ↔ 0 < q ∧ q ≤ 1 ∧ q.den ≤ n := by
  simp only [positiveNodes, Finset.mem_erase, mem_closedNodes]
  constructor
  · rintro ⟨hne, h0, h1, hd⟩
    exact ⟨lt_of_le_of_ne h0 (Ne.symm hne), h1, hd⟩
  · rintro ⟨h0, h1, hd⟩
    exact ⟨ne_of_gt h0, h0.le, h1, hd⟩

theorem closedNodes_reflection (n : ℕ) (q : ℚ) :
    1 - q ∈ closedNodes n ↔ q ∈ closedNodes n := by
  simp only [mem_closedNodes, Rat.ofNat_sub_den]
  constructor <;> rintro ⟨h0, h1, hd⟩ <;> exact ⟨by linarith, by linarith, hd⟩

end Farey
