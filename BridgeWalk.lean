import Walks.BridgePartition
import Walks.PackGapTrade
/-! Reduction from single-matrix compilation to an entire walk under any
fixed workspace budget. Trade is a visible hypothesis throughout this file. -/
noncomputable section
namespace Walks.Bridge
open Walks.Cone Walks.Compile Walks.Compile.Layers Walks.Packing Walks.Composition Walks.Filter Finset
open Walks.Correction Walks.PackGap
variable {W : Type} [Fintype W] [DecidableEq W] {V : Type} [Fintype V] [DecidableEq V]
  {deg : V → ℕ} {d Δ D B n K R C : ℕ}

def factor (C K : ℕ) := (64*(2*K+2)+1) + 16*(2*K+2+1)*(258*C+4+14) + 2

def physical (a : Arc deg ↪ W) (U : UnitaryOp (Space deg)) (D : ℕ) : Prop :=
  ∃ qs : List (Round W), Good univ qs ∧ qs.length ≤ D ∧
    ∀ x, run qs (arcsOn a x) = arcsOn a (U x)

omit [DecidableEq V] in
theorem physical.mono {a : Arc deg ↪ W} {U : UnitaryOp (Space deg)}
    (h : physical a U D) (e : D ≤ B) : physical a U B := by
  obtain ⟨qs,g,l,t⟩ := h
  exact ⟨qs,g,l.trans e,t⟩

theorem cost_bound (C K : ℕ) (h : 0 < R) :
    (64*(2*K+2)*R+1) + (16*(2*K+2+1))*((258*C+4)*R+14) + 2 ≤ factor C K * R := by
  have a : (258*C+4)*R+14 ≤ (258*C+4+14)*R := by rw [add_mul _ 14];omega
  calc
    _ ≤ (64*(2*K+2)*R + R) + 16*(2*K+2+1)*((258*C+4+14)*R) + 2*R :=
      Nat.add_le_add (Nat.add_le_add (by omega) (Nat.mul_le_mul_left _ a)) (by omega)
    _ = _ := by unfold factor;ring

/-- Exact step with a prescribed embedding, arbitrary clean-workspace
budget, arbitrary shift, arbitrary coins, and isolated vertices permitted. -/
theorem trade_step [Nonempty W] (ht : Trade C K) (a : Arc deg ↪ W)
    (cap : ∀ v, deg v ≤ Δ) (p : Equiv.Perm (Arc deg)) (F : Coins deg) :
    physical a (step (shift p) F)
      (factor C K * rate Δ (∑v, deg v ^ 2) (Fintype.card W)) := by
  let R := rate Δ (∑v, deg v ^ 2) (Fintype.card W)
  have hr : 0 < R := rate_pos ..
  have h (v : V) (hd : 0 < deg v) :
      Local (deg v) ((258*C+4)*R) (demand (2*K+2) R (deg v)) :=
    trade_idle ht hd (rate_cap (cap v))
  exact physical.mono (partitioned_step a p F (by omega : 0 < 2*K+2) hr
    (covered _ _ Fintype.card_pos) h) (cost_bound C K hr)

omit [DecidableEq V] in
theorem many (a : Arc deg ↪ W) (U : ℕ → UnitaryOp (Space deg))
    (h : ∀ t, physical a (U t) D) (T : ℕ) :
    physical a (Filter.steps U T) (T*D) := by
  induction T with
  | zero => exact ⟨[],by simp [Good],Nat.zero_le _,fun _ => rfl⟩
  | succ T ih =>
    obtain ⟨ls,hl,ld,lx⟩ := ih
    obtain ⟨rs,hr,rd,rx⟩ := h T
    refine ⟨ls ++ rs,(append_good hl hr).mono (subset_univ _),
      by rw [List.length_append,Nat.succ_mul];omega,?_⟩
    intro x
    rw [append_run,lx,rx]
    rfl
end Walks.Bridge

/-! Local and global compilation on exactly the same physical register.
The compiler may choose either schedule without changing the embedding.
The sole synthesis hypothesis is PackGap.Trade. -/
noncomputable section
namespace Walks.Bridge
open Walks.Cone Walks.Compile Walks.Compile.Layers Walks.Packing Walks.Composition Walks.Filter Finset
open Walks.Correction Walks.PackGap
variable {W : Type} [Fintype W] [DecidableEq W] [Nonempty W]
  {V : Type} [Fintype V] [DecidableEq V]
  {deg : V → ℕ} {d Δ D B n K R C : ℕ}

theorem trade_single (ht : Trade C K) (a : Fin d ↪ W) (U : UnitaryOp (Ports d)) :
    ∃ qs : List (Round W), Good univ qs ∧
      qs.length ≤ factor C K * rate d (d ^ 2) (Fintype.card W) ∧
      ∀x, run qs (modeCode a x) = modeCode a (U x) := by
  let k := fun _ : Unit => d
  let b : Arc k ↪ W := ⟨fun i => a i.2, by
    rintro ⟨⟨⟩,i⟩ ⟨⟨⟩,j⟩ e
    have q : i = j := a.injective e
    subst j
    rfl⟩
  let F : Coins k := fun _ => U
  have act (x : Space k) : arcsOn b x = modeCode a (x ()) := by
    change (∑i,amplitude x i • ket (b i)) = _
    rw [Fintype.sum_sigma,Fintype.sum_unique]
    rfl
  obtain ⟨qs,g,h,e⟩ := trade_step ht b (Δ:=d) (fun _ => le_rfl) (Equiv.refl _) F
  refine ⟨qs,g,by simpa [k] using h,?_⟩
  intro x
  let y : Space k := (WithLp.equiv 2 _).symm (fun _ : Unit => x)
  specialize e y
  rw [act,act] at e
  exact e

theorem trade_global (ht : Trade C K) (a : Arc deg ↪ W) (arcs : ∑v, deg v = d)
    (U : UnitaryOp (Space deg)) :
    physical a U (factor C K * rate d (d ^ 2) (Fintype.card W)) := by
  let e : Fin d ≃ Arc deg := (Fintype.equivFinOfCardEq
    (show Fintype.card (Arc deg) = d by simp [Arc,Fintype.card_sigma,arcs])).symm
  let J := reindex e
  let b := e.toEmbedding.trans a
  obtain ⟨qs,g,h,t⟩ := trade_single ht b (J.symm.trans (U.trans J))
  have eq (x : Space deg) : arcsOn a x = modeCode b (J x) := by
    change (∑ i, amplitude x i • ket (a i)) = _
    rw [modeCode_apply,← e.sum_comp (fun i => amplitude x i • ket (a i))]
    rfl
  refine ⟨qs,g,h,?_⟩
  intro x
  rw [eq,eq,t,LinearIsometryEquiv.trans_apply,J.symm_apply_apply]
  rfl

theorem trade_walk (ht : Trade C K) (a : Arc deg ↪ W) (arcs : ∑v, deg v = d)
    (cap : ∀ v, deg v ≤ Δ) (T : ℕ) (p : ℕ → Equiv.Perm (Arc deg)) (F : ℕ → Coins deg) :
    ∃ qs : List (Round W), Good univ qs ∧
      qs.length ≤ factor C K * min (T * rate Δ (∑v, deg v ^ 2) (Fintype.card W))
        (rate d (d ^ 2) (Fintype.card W)) ∧
      ∀x, run qs (arcsOn a x) =
        arcsOn a (Filter.steps (fun t => step (shift (p t)) (F t)) T x) := by
  let U := fun t => step (shift (p t)) (F t)
  by_cases cost : rate d (d ^ 2) (Fintype.card W) ≤ T * rate Δ (∑v, deg v ^ 2) (Fintype.card W)
  · rw [min_eq_right cost]
    exact trade_global ht a arcs (Filter.steps U T)
  rw [min_eq_left (le_of_not_ge cost),mul_left_comm (factor C K) T]
  exact many a U (fun t => trade_step ht a cap (p t) (F t)) T
end Walks.Bridge
