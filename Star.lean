import Walks.StarSavings
import WalkReview.ShiftSupport

/-! A strict separation from every exact repeated implementation, already at T = 2. -/
noncomputable section
namespace Walks.Compile
open Walks.Cone Walks.Composition Walks.Packing Walks.Filter Walks.Resources Walks.Grover
variable {d : ℕ}

theorem sharp_star (k : ℕ) (hk : 3 ≤ k) (hd : d = 2^k) (hp : 0 < d) :
    let U := step (shift (starFlip d)) (starCoin (flat d) (flat_unit hp))
    (∃ ls : List (Round (Arc (starDeg d))), ls.length ≤ 2*k-1 ∧
      (∀ r ∈ ls, r.gates.Pairwise (fun i j => Disjoint i.sites j.sites)) ∧
      ∀ x, run ls (arcCode (starDeg d) x) = arcCode (starDeg d)
        (steps (fun _ => U) 2 x)) ∧
    (∀ (W : Type) [Fintype W] [DecidableEq W] (a : Arc (starDeg d) ↪ W)
      (ls : List (Round W)), ‖defect (arcsOn a) (run ls) U‖ ≤ 0 → k+1 ≤ ls.length) := by
  refine ⟨(strict_star_savings k hk hd hp).1, ?_⟩
  intro W _ _ a ls herr
  have hdg : ∀ v, 0 < starDeg d v := by
    rintro (_|i)
    · exact hp
    · exact Nat.one_pos
  let s := fun v => flat (starDeg d v)
  have hu : ∀ v, 0 < starDeg d v → ‖s v‖ = 1 := fun v h => flat_unit h
  have coins : (fun v => reflectionOrEmpty (s v) (hu v)) =
      starCoin (flat d) (flat_unit hp) := by
    funext v
    rw [reflectionOrEmpty, dif_pos (hdg v)]
    cases v with
    | none => rfl
    | some i => exact Grover.singleton _ _
  rw [← coins] at herr
  have hcard : (axisSupport (s none)).card = d := by
    have nonzero : ∀ i : Fin d, flat d i ≠ 0 := by
      intro i
      rw [flat,complexify_apply,Lower.uniform]
      exact Complex.ofReal_ne_zero.mpr (ne_of_gt (by positivity))
    change (axisSupport (flat d)).card = d
    simp [axisSupport, nonzero]
  have lo : 2^3 ≤ (2:ℕ)^k := Nat.pow_le_pow_right (by decide) hk
  have hc : Fintype.card (Arc (starDeg d)) = 2*d := by
    simp [Arc,Fintype.card_sigma,Fintype.sum_option,starDeg,two_mul]
  have h := shifted_support_lower s hu herr none (by omega)
    (by change d+2 ≤ _; omega) (by intro i; simp [starFlip,starReverse])
  rw [hcard] at h
  by_contra! hlt
  have : 2^ls.length ≤ (2:ℕ)^k := Nat.pow_le_pow_right (by decide) (by omega)
  omega

end Walks.Compile
end
#print axioms Walks.Compile.sharp_star
