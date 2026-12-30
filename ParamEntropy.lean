import Walks.ParamBall
import Walks.ParamNet
import Walks.ParamCost

/-! Approximate parameter count for all local coins on a fixed graph.
The gate and packing estimates are in operator norm on the actual spaces. -/
noncomputable section
namespace Walks.Param
open Walks.Composition Walks.Cone Walks.Packing Walks.Filter Walks.Compile
  Module Finset
variable {W V : Type} [Fintype W] [DecidableEq W] [Nonempty W] [Fintype V]
  {deg : V → ℕ} {ε : ℝ} {D : ℕ}

theorem approximate_dimension (a : Arc deg ↪ W) (p : Equiv.Perm (Arc deg))
    (he : 0 < ε) (he' : ε ≤ 1/4)
    (all : ∀ C : Coins deg, ∃ ls : List (Round W), ls.length ≤ D ∧
      ‖defect (arcsOn a) (run ls) (step (shift p) C)‖ ≤ ε) :
    (↑(∑ v, (deg v)^2) : ℝ) * Real.log (1/(3*ε)) ≤
      34 * (Fintype.card W*D:ℕ) * Real.log (1 + 4*(Fintype.card W*D:ℕ)/ε) := by
  let N := Fintype.card W * D
  let r : ℝ := ε / (2 * max 1 (N:ℝ))
  have hr : 0 < r := by unfold r; positivity
  obtain ⟨s,c,cov⟩ := circuit_net W D hr
  apply log_cost (Fintype.card W) D _ he he' (r:=r) rfl
  refine le_trans (coin_entropy a p s he he' ?_) c
  intro C
  obtain ⟨ls,hl,ha⟩ := all C
  obtain ⟨U,hu,h⟩ := cov ls hl
  refine ⟨U,hu,(amplify_error ha h).trans ?_⟩
  have hn : (N:ℝ) * r ≤ ε/2 := by
    calc
      _ ≤ max 1 (N:ℝ) * r := mul_le_mul_of_nonneg_right (le_max_right _ _) hr.le
      _ = ε/2 := by
        have hpos : 0 < max 1 (N:ℝ) := by positivity
        unfold r
        field_simp
        ring
  change ε + (N:ℝ)*r ≤ _
  linarith

end Walks.Param
