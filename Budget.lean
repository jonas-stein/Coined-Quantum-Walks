import WalkExtra.BudgetUpper
import Walks.ParamWorst
import Walks.TimedComplete

/-! Exact intermediate-workspace law for programmable walks.

The upper bound is uniform over all capped instances. A lower witness
is either the positive weighted tree of the transfer theorem, in its
oriented tree coordinates, or a programmed simple graph in port
coordinates. These alternatives permit the two lower bounds to come
from different graph families. A nonempty embedding is required in
each branch. All bounds below concern physical gate lists. -/
noncomputable section
namespace Walks.Budgets

open Walks.Composition Walks.Cone Walks.Compile Walks.Filter

def Lower (M Δ T : ℕ) (W : Type) [Fintype W] [DecidableEq W] : Prop :=
  (∃ (k h : ℕ) (d : Radial.Data h),
    1 ≤ k ∧ 1 ≤ h ∧ h ≤ T ∧ 2^k + 1 ≤ Δ ∧
    Fintype.card (TreeTransfer.Arc (2^k) h) ≤ 2 * M ∧
    Nonempty (TreeTransfer.Arc (2^k) h ↪ W) ∧
    ∀ (a : TreeTransfer.Arc (2^k) h ↪ W) (ls : List (Round W)),
      ‖defect (modeCode a) (run ls) ((d.walk (2^k)) ^ T)‖ ≤ 0 →
      scaled M Δ T (Fintype.card W) ≤ 1152 * (Fintype.card W * ls.length)) ∨
  (∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (deg : V → ℕ)
      (p : Equiv.Perm (Arc deg)) (F : ℕ → Coins deg),
    Param.Simple p ∧ (∀ v, deg v ≤ Δ) ∧ (∑ v, deg v) ≤ 2 * M ∧ Nonempty (Arc deg ↪ W) ∧
    ∀ (a : Arc deg ↪ W) (ls : List (Round W)),
      ‖defect (arcsOn a) (run ls) (steps (fun t => step (shift p) (F t)) T)‖ ≤ 0 →
      scaled M Δ T (Fintype.card W) ≤ 1152 * (Fintype.card W * ls.length))

/-- The lower bound actually holds at every horizon, including the open range. -/
theorem lower {M Δ T : ℕ} (W : Type) [Fintype W] [DecidableEq W]
    (hm : 8 ≤ M) (hd : 3 ≤ Δ) (hu : Δ ≤ M) (ht : 1 ≤ T)
    (hw : 2 * M ≤ Fintype.card W) : Lower M Δ T W := by
  haveI : Nonempty W := Fintype.card_pos_iff.mp (by omega)
  rcases le_total (M * min (T * Δ) M)
      (Fintype.card W * min (T * Nat.log 2 Δ) (Nat.log 2 M)) with e|e
  · obtain ⟨k,h,d,hk,hh,hT,hΔ,hN,_,hard⟩ :=
      Radial.finite_budget_physical M Δ T hm hd hu ht
    left
    refine ⟨k,h,d,hk,hh,hT,hΔ,hN,Function.Embedding.nonempty_of_card_le (hN.trans hw),?_⟩
    intro a ls exactness
    have low := Nat.mul_le_mul_left (Fintype.card W)
      (hard W a ls 0 (by norm_num) exactness)
    rw [mul_left_comm (Fintype.card W) 8] at low
    unfold scaled
    omega
  · obtain ⟨V,fv,dv,deg,p,m,F,simple,cap,edges,hm',_,_,_,hard⟩ :=
      Param.programmable_worst (by omega : 2 ≤ Δ) hu T
    have nf : (∑ v, deg v) ≤ 2 * M := edges.trans_le (Nat.mul_le_mul_left _ hm')
    have hn : Fintype.card (Arc deg) ≤ Fintype.card W := by
      simpa only [Arc, Fintype.card_sigma, Fintype.card_fin] using nf.trans hw
    right
    refine ⟨V,fv,dv,deg,p,F,simple,cap,nf,Function.Embedding.nonempty_of_card_le hn,?_⟩
    intro a ls exactness
    have low := hard W a ls exactness
    rw [mul_assoc] at low
    unfold scaled
    omega

/-- The exact worst-case depth times W lies between scaled / 1152
and L * scaled for a universal constant L when Δ^T ≤ M or M ≤ TΔ.
No local synthesis assumption is needed. -/
theorem intermediate :
    ∃ L : ℕ, ∀ {M Δ T : ℕ} (W : Type) [Fintype W] [DecidableEq W],
      8 ≤ M → 3 ≤ Δ → Δ ≤ M → 1 ≤ T → 2 * M ≤ Fintype.card W →
      outer M Δ T → Upper M Δ T W L ∧ Lower M Δ T W := by
  obtain ⟨L,compile⟩ := upper
  refine ⟨L, ?_⟩
  intro M Δ T W fw dw hm hd hu ht hw horizon
  exact ⟨compile W hm hd hu ht hw horizon, lower W hm hd hu ht hw⟩

#print axioms intermediate
end Walks.Budgets
end
