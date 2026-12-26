import Farey.Nodes
import Mathlib

namespace Farey
open Finset
noncomputable section

def cellCost (m k : ℕ) (x : ℝ) : ℝ :=
  ∫ t in ((k : ℝ)-1)/m..(k : ℝ)/m, (x-t)^2

theorem integrate_cell (m k : ℕ) (hm : 1 ≤ m) (x : ℝ) :
    cellCost m k x = (x - (k : ℝ)/m)^2 / m +
      (x - (k : ℝ)/m) / (m : ℝ)^2 + 1 / (3*(m : ℝ)^3) := by
  have hd : ∀ t : ℝ, HasDerivAt (fun u : ℝ => -(x-u)^3/3) ((x-t)^2) t := by
    intro t
    convert ((((hasDerivAt_id' t).const_sub x).pow 3).neg.div_const 3) using 1 <;> ring
  unfold cellCost
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
    (by exact (by fun_prop : Continuous (fun t : ℝ => (x-t)^2)).intervalIntegrable _ _)]
  have h : (m : ℝ) ≠ 0 := by positivity
  convert cell_error x (k : ℝ) (m : ℝ) h using 1 <;> ring

-- Note: full file is 175 lines; this is the start. Complete port continues in subsequent steps.

end Farey
