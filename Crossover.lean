import Mathlib.Data.Nat.Log
import Mathlib.Tactic.NormNum

/-!
Arithmetic verification for the two-partition depth schedule.
This file compares layer budgets. It does not construct an expander or
derive the action and cost of a physical gate list.
-/
namespace TwoPartitions
def tree (d : ℕ) := 2 * Nat.clog 2 d - 1
def budget (h c : ℕ) := 4 * h + 2 * (2 * h - 1) + 2 * c

theorem crossover (h c d : ℕ) (hh : 1 ≤ h) :
    budget h c < tree d ↔ 2 ^ (4*h - 1 + c) < d := by
  rw [← not_le, ← not_le (a := d), Nat.le_pow_iff_clog_le (by decide : 1 < 2)]
  unfold budget tree
  omega

theorem layer_formula (h c : ℕ) (hh : 1 ≤ h) :
    budget h c = 8*h - 2 + 2*c := by
  unfold budget
  omega

theorem quarter (d : ℕ) :
    budget 9 4 = 78 ∧ (budget 9 4 < tree d ↔ 549755813889 ≤ d) := by
  refine ⟨by decide, ?_⟩
  rw [crossover 9 4 d (by decide)]
  norm_num
  omega

theorem quarterLarger (d : ℕ) :
    budget 9 5 = 80 ∧ (budget 9 5 < tree d ↔ 1099511627777 ≤ d) := by
  refine ⟨by decide, ?_⟩
  rw [crossover 9 5 d (by decide)]
  norm_num
  omega

theorem tenth (d : ℕ) :
    budget 12 5 = 104 ∧ (budget 12 5 < tree d ↔ 4503599627370497 ≤ d) ∧
    budget 12 6 = 106 ∧ (budget 12 6 < tree d ↔ 9007199254740993 ≤ d) := by
  rw [crossover 12 5 d (by decide), crossover 12 6 d (by decide)]
  unfold budget
  norm_num
  omega

theorem hundredth (d : ℕ) :
    budget 19 9 = 168 ∧ (budget 19 9 < tree d ↔ 19342813113834066795298817 ≤ d) := by
  refine ⟨by decide, ?_⟩
  rw [crossover 19 9 d (by decide)]
  norm_num
  omega

theorem oldCap (d : ℕ) :
    3803 < tree d ↔ 2 ^ 1902 < d := by
  rw [← not_le, ← not_le (a := d), Nat.le_pow_iff_clog_le (by decide : 1 < 2)]
  unfold tree
  omega

#print axioms crossover
#print axioms quarter
#print axioms quarterLarger
#print axioms tenth
#print axioms hundredth
#print axioms oldCap
end TwoPartitions
