import Walks.ParamEntropy
/-! An explicit rate from the physical operator-norm covering inequality.
Take any integer k ≥ 2/c for error at most n^(-c). Then
S₂ ≤ n² ≤ (1/ε)^k. -/
noncomputable section
namespace Walks.Param
open Walks.Composition Walks.Cone Walks.Packing Walks.Filter Walks.Compile

/-- Eliminate the logarithmic loss when the dimension is bounded by an
inverse polynomial of the tolerance. The constant is independent of S,X. -/
theorem entropy_rate {S X ε : ℝ} (k : ℕ) (hX : 0 ≤ X) (hS : 0 ≤ S)
    (he : 0 < ε) (he' : ε ≤ 1/4) (scale : S ≤ (1/ε)^k)
    (net : S * Real.log (1/(3*ε)) ≤ 34*X*Real.log (1+4*X/ε)) :
    S ≤ 170*((k:ℝ)+3)*X := by
  by_cases h : S ≤ X
  · have g : 1 ≤ 170*((k:ℝ)+3) := by linarith [Nat.cast_nonneg (α:=ℝ) k]
    exact h.trans (le_mul_of_one_le_left hX g)
  let t := 1/ε
  let u := 1/(3*ε)
  have ht : 4 ≤ t := (le_div_iff₀ he).mpr (by linarith)
  have hu : 4/3 ≤ u := (le_div_iff₀ (by positivity : 0 < 3*ε)).mpr (by linarith)
  have ht0 : 0 < t := by linarith
  have hu0 : 1 < u := by linarith
  have tu : t = 3*u := by unfold t u; field_simp <;> ring
  have pe : 3 ≤ u^4 := by
    have q := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 4/3) hu 4
    norm_num at q
    linarith
  have small : t ≤ u^5 := by
    rw [tu,show (5:ℕ) = 4+1 by rfl, pow_succ]
    exact mul_le_mul_of_nonneg_right pe (by linarith)
  have xl : X ≤ t^k := (le_of_not_ge h).trans scale
  have tk : 1 ≤ t^k := one_le_pow₀ (by linarith only [ht])
  have aux : 1 + 4*X/ε ≤ t^(k+3) := by
    have tp : 1 ≤ t^k*t := one_le_mul_of_one_le_of_one_le tk (by linarith)
    have pt : 5 ≤ t^2 := by nlinarith only [ht]
    calc
      _ = 1+4*X*t := by unfold t; ring
      _ ≤ 5*(t^k*t) := by linarith only [tp,mul_le_mul_of_nonneg_right xl ht0.le]
      _ ≤ t^2*(t^k*t) := mul_le_mul_of_nonneg_right pt (by linarith)
      _ = t^(k+3) := by rw [pow_add]; ring
  have lu := Real.log_le_log ht0 small
  rw [Real.log_pow] at lu
  have lb := Real.log_le_log (by positivity : 0 < 1+4*X/ε) aux
  rw [Real.log_pow] at lb
  push_cast at lb lu
  have bound := lb.trans (mul_le_mul_of_nonneg_left lu (by positivity))
  apply le_of_mul_le_mul_right _ (Real.log_pos hu0)
  exact net.trans ((mul_le_mul_of_nonneg_left bound (by positivity : 0 ≤ 34*X)).trans
    (le_of_eq (by ring)))

/-- Physical circuit lower bound. Only the graph data and the stated
inverse-polynomial accuracy constraint appear, with no net hypothesis. -/
theorem physical_inverse_rate {W V : Type} [Fintype W] [DecidableEq W] [Nonempty W]
    [Fintype V] {deg : V → ℕ} {ε : ℝ} {D : ℕ}
    (a : Arc deg ↪ W) (p : Equiv.Perm (Arc deg)) (k : ℕ)
    (he : 0 < ε) (he' : ε ≤ 1/4) (scale : (↑(∑ v, (deg v)^2) : ℝ) ≤ (1/ε)^k)
    (all : ∀ C : Coins deg, ∃ ls : List (Round W), ls.length ≤ D ∧
      ‖defect (arcsOn a) (run ls) (step (shift p) C)‖ ≤ ε) :
    (↑(∑ v, (deg v)^2) : ℝ) ≤ 170*((k:ℝ)+3)*(Fintype.card W*D:ℕ) :=
  entropy_rate k (by positivity) (by positivity) he he' scale
    (approximate_dimension a p he he' all)
end Walks.Param
end
#print axioms Walks.Param.physical_inverse_rate
