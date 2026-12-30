import Walks.ParamFamilies
import Walks.ParamBudget
import Walks.AllWalks

/-!
The worst-case law for exact time-dependent walks. The explicit witness
is a simple bipartite graph. Its two-step default routing is chosen so
that the selected pairs cannot repeat in the counting window.
-/
noncomputable section
namespace Walks.Param
open Walks.Composition Walks.Cone Walks.Packing Walks.Filter Walks.Compile
variable {M Δ n d T : ℕ}

theorem hard_family (n d T : ℕ) [NeZero n] :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (deg : V → ℕ)
      (p : Equiv.Perm (Arc deg)),
      (∀ v, deg v ≤ d*2) ∧ (∑ v, deg v) = 2*(n*(d*2)) ∧ Simple p ∧
      HardWalk p T (days n T*n*d^2) := by
  by_cases h : d*2 ≤ n
  · obtain ⟨hs,hw⟩ := circulant_hard h T
    refine ⟨Fin n ⊕ Fin n,inferInstance,inferInstance,bipDeg n d (d*2) (Fin n),
      flip (circulant n d),?_,?_,hs,hw⟩
    · rintro (v|v) <;> exact le_rfl
    simp [Fintype.sum_sum_type,bipDeg]
    <;> ring
  obtain ⟨hs,hw⟩ := complete_hard (n:=n) (d:=d) T
  refine ⟨Fin n ⊕ Fin (d*2),inferInstance,inferInstance,bipDeg n d n (Fin (d*2)),
    flip (complete n d),?_,?_,hs,hw⟩
  · rintro (v|v)
    · exact le_rfl
    exact (Nat.lt_of_not_ge h).le
  simp [Fintype.sum_sum_type,bipDeg]
  <;> ring

/-- Uniform upper bound on the same budget as the lower witness. -/
theorem programmable_upper {V : Type} [Fintype V] [DecidableEq V] {deg : V → ℕ}
    {m : ℕ} (hm : ∀ v, deg v ≤ Δ) (hΔ : 0 < Δ)
    (edges : ∑ v, deg v = 2*m) (cap : m ≤ M) (hM : 0 < M)
    (p : Equiv.Perm (Arc deg)) (hp : Function.Involutive p) (C : ℕ → Coins deg) (T : ℕ) :
    ∃ ls : List (Round (Arc deg)), ls.length ≤ 4 * min (T*Δ) M ∧
      (∀ r ∈ ls, r.gates.Pairwise (fun i j => Disjoint i.sites j.sites)) ∧
      ∀ x, run ls (arcCode deg x) = arcCode deg
        (steps (fun t => step (shift p) (C t)) T x) := by
  obtain ⟨ls,h,d,c⟩ := arbitrary_walk_physical T hm hΔ edges (fun _ => p) (fun _ _ => hp) C
  refine ⟨ls,?_,d,c⟩
  have he : T*(2*Δ) = 2*(T*Δ) := by ring
  omega

/-- A single graph and coin sequence for which every exact implementation
on the arc register costs at least min(TΔ,M)/384. Extra wires trade off
against depth as M min(TΔ,M) ≤ 576 W D. -/
theorem programmable_worst (lo : 2 ≤ Δ) (hi : Δ ≤ M) (T : ℕ) :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (deg : V → ℕ)
      (p : Equiv.Perm (Arc deg)) (m : ℕ) (C : ℕ → Coins deg),
      Simple p ∧ (∀ v, deg v ≤ Δ) ∧ (∑ v, deg v) = 2*m ∧ m ≤ M ∧ M ≤ 3*m ∧
      (∃ ls : List (Round (Arc deg)), ls.length ≤ 4 * min (T*Δ) M ∧
        (∀ r ∈ ls, r.gates.Pairwise (fun i j => Disjoint i.sites j.sites)) ∧
        ∀ x, run ls (arcCode deg x) = arcCode deg
          (steps (fun t => step (shift p) (C t)) T x)) ∧
      (∀ ls : List (Round (Arc deg)),
        ‖defect (arcCode deg) (run ls) (steps (fun t => step (shift p) (C t)) T)‖ ≤ 0 →
        min (T*Δ) M ≤ 384*ls.length) ∧
      (∀ (W : Type) [Fintype W] [DecidableEq W] [Nonempty W]
        (a : Arc deg ↪ W) (ls : List (Round W)),
        ‖defect (arcsOn a) (run ls) (steps (fun t => step (shift p) (C t)) T)‖ ≤ 0 →
        M*min (T*Δ) M ≤ 576*Fintype.card W*ls.length) := by
  obtain ⟨hn,hd,hΔ,hm,hb,hmin⟩ := split_budget (T:=T) lo hi
  let n := M/Δ
  let d := Δ/2
  haveI : NeZero n := ⟨hn.ne'⟩
  obtain ⟨V,fv,dv,deg,p,hg,edges,hs,C,hC⟩ := hard_family n d T
  have bound (v : V) := (hg v).trans hΔ
  have card : Fintype.card (Arc deg) = 2*(n*(d*2)) := by
    simpa only [Arc,Fintype.card_sigma,Fintype.card_fin] using edges
  haveI : Nonempty (Arc deg) := Fintype.card_pos_iff.mp (by
    rw [card]; unfold n d; positivity)
  have size : M ≤ 3*(n*(d*2)) := by
    exact hb.trans (le_of_eq (by unfold n d; ring))
  refine ⟨V,fv,dv,deg,p,n*(d*2),C,hs,bound,edges,hm,size,
    programmable_upper bound (by omega) edges hm (by omega) p hs.inv C T,?_,?_⟩
  · intro ls h
    have low := hC _ (Function.Embedding.refl _) ls (by rw [arcsOn_refl]; exact h)
    rw [card] at low
    exact clean_budget hn hd hmin low
  intro W _ _ _ a ls h
  exact width_budget hb hmin (hC W a ls h)

end Walks.Param
