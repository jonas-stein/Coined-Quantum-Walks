import Walks.GraphResult

/-! Exact integer workspace threshold for the rate proxy, a sufficient budget for
every coin, and a necessary budget for one common hard family. -/
noncomputable section
namespace Walks.Review
open Walks.Cone Walks.Compile Walks.Compile.Layers Walks.Composition Walks.PackGap
open Walks.Bridge Walks.Growth Walks.EntryField Finset
variable {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
  {deg : V → ℕ} {a : Arc deg ↪ W} {p : Equiv.Perm (Arc deg)}
  {C : Coins deg} {ls : List (Round W)}

def threshold (Δ S : ℕ) := S / (size Δ + 1) + 1

theorem rate_iff (Δ S w : ℕ) (hw : 0 < w) :
    rate Δ S w ≤ 2*size Δ ↔ threshold Δ S ≤ w := by
  have E : rate Δ S w ≤ 2*size Δ ↔ S/w < size Δ+1 := by unfold rate; omega
  rw [E, Nat.div_lt_iff_lt_mul hw]
  unfold threshold
  change _ ↔ S/(size Δ+1) < w
  rw [Nat.div_lt_iff_lt_mul (Nat.succ_pos _),mul_comm w]

theorem ancilla_iff (Δ S M A : ℕ) (hm : 0 < M) :
    rate Δ S (M+A) ≤ 2*size Δ ↔ threshold Δ S - M ≤ A := by
  rw [rate_iff _ _ _ (by omega)]
  omega

theorem sufficient :
    ∃ L : ℕ, ∀ {V : Type} [Fintype V] [DecidableEq V] (deg : V → ℕ)
      {W : Type} [Fintype W] [DecidableEq W] [Nonempty W] (a : Arc deg ↪ W)
      (p : Equiv.Perm (Arc deg)) (F : Coins deg),
      threshold (univ.sup deg) (∑ v, deg v ^ 2) ≤ Fintype.card W →
      physical a (step (shift p) F) (L * size (univ.sup deg)) := by
  obtain ⟨L,hL⟩ := Unrestricted.upper
  refine ⟨L*2,?_⟩
  intro V _ _ deg W _ _ _ a p F h
  apply (hL deg a p F).mono
  rw [mul_assoc]
  exact Nat.mul_le_mul_left _ ((rate_iff _ _ _ Fintype.card_pos).mpr h)

theorem necessary (deg : V → ℕ) (u : V) (hu : 0 < deg u) :
    ∃ F : Coins deg, ∀ (W : Type) [Fintype W] [DecidableEq W] (a : Arc deg ↪ W)
      (p : Equiv.Perm (Arc deg)) (ls : List (Round W)) (c : ℕ),
      ‖defect (arcsOn a) (run ls) (step (shift p) F)‖ ≤ 0 →
      ls.length ≤ c * size (univ.sup deg) →
      (∑ v, deg v ^ 2) ≤ 8*Fintype.card W*(c * size (univ.sup deg)) := by
  obtain ⟨F,_,hF⟩ := simultaneous_lower deg u hu
  exact ⟨F,fun W _ _ a p ls c he hd =>
    (hF W a ls p he).1.trans (Nat.mul_le_mul_left _ hd)⟩

/-- Any specified family meeting the field-generator criterion also attains
the worst-case order. The criterion is not ordinary matrix rank. -/
theorem specified (u : V) (hu : 0 < deg u) (h : FullRank C)
    (he : ‖defect (arcsOn a) (run ls) (step (shift p) C)‖ ≤ 0) :
    rate (univ.sup deg) (∑v, (deg v)^2) (Fintype.card W) ≤ 11*ls.length := by
  haveI : Nonempty W := ⟨a ⟨u,⟨0,hu⟩⟩⟩
  obtain ⟨s,c,mem⟩ := coin_bound he
  have r := (h s mem).trans c
  have g := rank_cone h he
  have hpos : 0 < ∑v, (deg v)^2 :=
    (pow_pos hu 2).trans_le (single_le_sum (f:=fun i => (deg i)^2) (fun _ _ => Nat.zero_le _) (mem_univ u))
  exact scalar_lower (Finset.sup_le fun v _ => (g v).1) r hpos

end Walks.Review
end
