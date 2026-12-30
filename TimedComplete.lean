import Walks.TimedChoice
import Walks.RadialFinal

/-! Complete lower bound under a fixed edge budget, arbitrary positive
horizon and degree cap. No assumption of exact transfer or of a family of
previously constructed circuits is made here. -/
noncomputable section
namespace Walks.Radial
open Walks.TreeTransfer Walks.Cone Walks.Compile
open Walks.Composition (defect)

/-- One family for each horizon, with positive undirected edge weights. -/
theorem finite_budget (M Δ T : ℕ) (hm : 8 ≤ M) (hd : 3 ≤ Δ) (hu : Δ ≤ M) (ht : 1 ≤ T) :
    ∃ k h, ∃ d : Data h, Hard M Δ T k h d := by
  by_cases he : T = 1
  · subst T
    obtain ⟨k,hk⟩ := single_capped M Δ hd hu
    exact ⟨k,1,singleData,hk⟩
  obtain ⟨k,h,hk,hh,even,le,deg,edges,depth⟩ := Timed.choose_tree M Δ T hm hd hu (by omega)
  obtain ⟨d,hc⟩ := late_layers k h T even le
  have hb : 2 ≤ 2^k := by
    simpa using Nat.pow_le_pow_right (by decide : 0 < 2) hk
  exact ⟨k,h,d,hk,by omega,le,deg,Timed.capped_arcs M (2^k) h hb edges,depth,hc⟩

/-- The selected witness, graph data, weights, and explicit circuit
inequality appear together here. -/
theorem finite_budget_physical (M Δ T : ℕ) (hm : 8 ≤ M) (hd : 3 ≤ Δ)
    (hu : Δ ≤ M) (ht : 1 ≤ T) :
    ∃ k h : ℕ, ∃ d : Data h,
      1 ≤ k ∧ 1 ≤ h ∧ h ≤ T ∧ 2^k+1 ≤ Δ ∧ Fintype.card (Arc (2^k) h) ≤ 2*M ∧
      (∀ j < h, let u := d.edge_weight (2^k) j
                let v := d.edge_weight (2^k) (j+1)
                0 < u ∧ 0 < v ∧ u / (u + (2^k:ℕ) * v) = d.q (j+1) ∧
                  v / (u + (2^k:ℕ) * v) = d.p (j+1) / (2^k:ℕ)) ∧
      ∀ (W : Type) [Fintype W] [DecidableEq W] (a : Arc (2^k) h ↪ W)
        (ls : List (Round W)) (ε : ℝ), ε ≤ 1/4 →
        ‖defect (modeCode a) (run ls) ((d.walk (2^k)) ^ T)‖ ≤ ε →
        min (T*Nat.log 2 Δ) (Nat.log 2 M) ≤ 8*ls.length := by
  obtain ⟨k,h,d,hard⟩ := finite_budget M Δ T hm hd hu ht
  have lower := explicit_lower hard
  obtain ⟨hk,hh,le,deg,arc,_,_⟩ := hard
  exact ⟨k,h,d,hk,hh,le,deg,arc,d.incident_weights (by positivity),lower⟩


/-- The ceiling form compares directly to a tree compiler using ceiling heights. -/
theorem finite_budget_ceiling (M Δ T : ℕ) (hm : 8 ≤ M) (hd : 3 ≤ Δ)
    (hu : Δ ≤ M) (ht : 1 ≤ T) :
    ∃ k h : ℕ, ∃ d : Data h,
      1 ≤ k ∧ 1 ≤ h ∧ h ≤ T ∧ 2^k+1 ≤ Δ ∧ Fintype.card (Arc (2^k) h) ≤ 2*M ∧
      ∀ (W : Type) [Fintype W] [DecidableEq W] (a : Arc (2^k) h ↪ W)
        (ls : List (Round W)) (ε : ℝ), ε ≤ 1/4 →
        ‖defect (modeCode a) (run ls) ((d.walk (2^k)) ^ T)‖ ≤ ε →
        min (T*Nat.clog 2 Δ) (Nat.clog 2 M) ≤ 16*ls.length := by
  obtain ⟨k,h,d,hk,hh,le,deg,arc,_,lower⟩ := finite_budget_physical M Δ T hm hd hu ht
  have cmp (n : ℕ) (hn : 2 ≤ n) : Nat.clog 2 n ≤ 2 * Nat.log 2 n := by
    have bd : Nat.clog 2 n ≤ Nat.log 2 n + 1 :=
      (Nat.le_pow_iff_clog_le (by decide : 1 < 2)).mp (Nat.lt_pow_succ_log_self (by decide) n).le
    have pos := Nat.log_pos (by decide : 1 < 2) hn
    omega
  refine ⟨k,h,d,hk,hh,le,deg,arc,?_⟩
  intro W _ _ a ls ε he herr
  have bd := lower W a ls ε he herr
  have lo := Nat.mul_le_mul_left T (cmp Δ (by omega))
  rw [← mul_assoc,mul_comm T 2,mul_assoc] at lo
  have hi := cmp M (by omega)
  omega

end Walks.Radial
