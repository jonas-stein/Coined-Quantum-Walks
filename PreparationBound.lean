import Preparation

/-! Numerical specialization to the fidelity threshold in the paper. -/
noncomputable section
namespace Bridge
open Walks.Cone Finset

theorem numerical_gap {τ B F : ℝ} (hf : 9/10 ≤ F)
    (gap : ∀ ξ : ℝ, 0 < ξ → Real.exp (-1) + ξ ≤ F →
      (Real.sqrt (Real.exp (-1) + ξ) - Real.sqrt (Real.exp (-1))) ^ 3 / 400 ≤ τ * B^4) :
    1/50000 ≤ τ * B^4 := by
  have he : Real.exp (-1) ≤ 1/2 := by
    rw [Real.exp_neg, ← one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith [Real.add_one_le_exp 1])
  have hg := gap (9/10-Real.exp (-1)) (by linarith) (by linarith)
  rw [add_sub_cancel] at hg
  have hi : 94/100 ≤ Real.sqrt (9/10) := by
    have := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 9/10)
    nlinarith [Real.sqrt_nonneg (9/10)]
  have lo : Real.sqrt (Real.exp (-1)) ≤ 71/100 := by
    have := Real.sq_sqrt (Real.exp_pos (-1)).le
    nlinarith
  have h := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 23/100)
    (by linarith : 23/100 ≤ Real.sqrt (9/10) - Real.sqrt (Real.exp (-1))) 3
  linarith

theorem preparation_bound {W I : Type} [Fintype W] [DecidableEq W] [Fintype I] [DecidableEq I]
    (ls : List (Round W)) (a : I ↪ W) (η : Q W) (s : I → ℂ)
    (he : dataVac a η) (hn : ‖η‖ = 1) (hs : ∑ i, ‖s i‖ ^ 2 = 1)
    {τ : ℝ} (ht : 0 < τ) (hm : ∀ i, ‖s i‖^2 ≤ τ)
    (hf : 9/10 ≤ overlap ls a η s) :
    1/50000 ≤ τ * (4^ls.length:ℝ)^4 :=
  numerical_gap hf fun _ hξ h => preparation_gap ls a η s he hn hs ht hm hξ h
end Bridge
end
#print axioms Bridge.preparation_bound
