import Walks.MultiEnd
import Walks.NarrowRate

/-! Composition with the earlier exact correction, packing and lower bounds. -/
noncomputable section
namespace Walks.Unrestricted
open Walks.Cone Walks.Compile Walks.Composition Walks.PackGap Walks.Bridge Finset

theorem approximation : ∃ K, Narrow.Approx K := PhaseSignal.unrestricted

theorem trade : ∃ C K, Trade C K := by
  obtain ⟨K,h⟩ := approximation
  exact ⟨_,_,Narrow.to_trade h⟩

theorem upper :
    ∃ L : ℕ, ∀ {V : Type} [Fintype V] [DecidableEq V] (deg : V → ℕ)
      {W : Type} [Fintype W] [DecidableEq W] [Nonempty W] (a : Arc deg ↪ W)
      (p : Equiv.Perm (Arc deg)) (F : Coins deg),
      physical a (step (shift p) F)
        (L * rate (univ.sup deg) (∑ v, deg v ^ 2) (Fintype.card W)) := by
  obtain ⟨C,K,h⟩ := trade
  refine ⟨factor C K,?_⟩
  intro V _ _ deg W _ _ _ a p F
  exact trade_step h a (fun v => Finset.le_sup (f:=deg) (mem_univ v)) p F

theorem matched :
    ∃ L : ℕ, ∀ {V : Type} [Fintype V] [DecidableEq V] (deg : V → ℕ) (u : V), 0 < deg u →
      ∃ C : Coins deg, ∀ (W : Type) [Fintype W] [DecidableEq W] (a : Arc deg ↪ W)
        (p : Equiv.Perm (Arc deg)),
      let R := rate (univ.sup deg) (∑ v, deg v ^ 2) (Fintype.card W)
      (∀ ls : List (Round W),
        ‖defect (arcsOn a) (run ls) (step (shift p) C)‖ ≤ 0 → R ≤ 11 * ls.length) ∧
        ∀ F : Coins deg, physical a (step (shift p) F) (L * R) := by
  obtain ⟨L,hL⟩ := upper
  refine ⟨L,?_⟩
  intro V _ _ deg u hu
  obtain ⟨C,_,lo⟩ := simultaneous_lower deg u hu
  refine ⟨C,?_⟩
  intro W _ _ a p
  haveI : Nonempty W := ⟨a ⟨u,⟨0,hu⟩⟩⟩
  exact ⟨fun ls he => (lo W a ls p he).2.2, hL deg a p⟩

end Walks.Unrestricted
end
