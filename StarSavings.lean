import Walks.Horizon
import Walks.Tight

/-! A strict separation from every exact repeated implementation, already at T = 2. -/
noncomputable section
namespace Walks.Compile
open Walks.Cone Walks.Composition Walks.Packing Walks.Filter Walks.Resources Walks.Grover
variable {d : ℕ}

def starSide (d : ℕ) : Bool → Fin d ↪ Arc (starDeg d)
  | false => ⟨fun i => ⟨none,i⟩, by intro i j h; simpa using h⟩
  | true => ⟨fun i => ⟨some i,(0 : Fin 1)⟩, by
      intro i j h
      exact Option.some.inj (congrArg Sigma.fst h)⟩

theorem two_star_physical (s : Ports d) (hs : ‖s‖ = 1) (hd : 0 < d) :
    ∃ ls : List (Round (Arc (starDeg d))), ls.length ≤ 2 * height d - 1 ∧
      (∀ r ∈ ls, r.gates.Pairwise (fun i j => Disjoint i.sites j.sites)) ∧
      ∀ x, run ls (arcCode (starDeg d) x) = arcCode (starDeg d)
        (steps (fun _ => step (shift (starFlip d)) (starCoin s hs)) 2 x) := by
  let B := fun i => Finset.univ.image (starSide d i)
  let U := steps (fun _ => step (shift (starFlip d)) (starCoin s hs)) 2
  have dis : (↑(Finset.univ : Finset Bool) : Set Bool).PairwiseDisjoint B := by
    intro i _ j _ ij
    apply Finset.disjoint_left.mpr
    intro l hl hk
    obtain ⟨u,_,rfl⟩ := Finset.mem_image.mp hl
    obtain ⟨v,_,eq⟩ := Finset.mem_image.mp hk
    have q := congrArg Sigma.fst eq
    cases i <;> cases j <;> simp [starSide] at q ij
  have all (a : Arc (starDeg d)) : a ∈ Finset.univ.biUnion B := by
    rcases a with ⟨_|i,j⟩
    · exact Finset.mem_biUnion.mpr ⟨false,Finset.mem_univ _,Finset.mem_image.mpr
        ⟨j,Finset.mem_univ _,rfl⟩⟩
    · have h : j = (0 : Fin 1) := @Subsingleton.elim (Fin 1) _ j 0
      rw [h]
      exact Finset.mem_biUnion.mpr ⟨true,Finset.mem_univ _,Finset.mem_image.mpr
        ⟨i,Finset.mem_univ _,rfl⟩⟩
  have p := family Finset.univ B (2 * height d - 1) (fun _ => (2*d-3)+(d-2))
    (arcAct U) dis (by
      intro i _
      refine ⟨_,(exact_local_compile s hs hd).rename (starSide d i),?_⟩
      intro x j hj
      obtain ⟨v,_,rfl⟩ := Finset.mem_image.mp hj
      rw [Walks.Compile.extend_on]
      cases i <;> rfl) (by intro x i h; exact (h (all i)).elim)
  obtain ⟨ls,hl,_,hdis,_,ha⟩ := p.onArcs
  exact ⟨ls,hl,hdis,ha⟩

theorem strict_star_savings (k : ℕ) (hk : 3 ≤ k) (hd : d = 2^k) (hp : 0 < d) :
    let U := step (shift (starFlip d)) (starCoin (flat d) (flat_unit hp))
    (∃ ls : List (Round (Arc (starDeg d))), ls.length ≤ 2*k-1 ∧
      (∀ r ∈ ls, r.gates.Pairwise (fun i j => Disjoint i.sites j.sites)) ∧
      ∀ x, run ls (arcCode (starDeg d) x) = arcCode (starDeg d)
        (steps (fun _ => U) 2 x)) ∧
    (∀ (W : Type) [Fintype W] [DecidableEq W] (a : Arc (starDeg d) ↪ W)
      (ls : List (Round W)), ‖defect (arcsOn a) (run ls) U‖ ≤ 0 → k ≤ ls.length) := by
  constructor
  · have e := Axis.height_clog (show 0 < (d:ℝ) by positivity)
    rw [Nat.ceil_natCast] at e
    have ce : Nat.clog 2 d = k := by rw [hd,Nat.clog_pow _ _ (by decide)]
    have h := two_star_physical (flat d) (flat_unit hp) hp
    rw [← e,ce] at h
    exact h
  · intro W _ _ a ls herr
    have hdg : ∀ v, 0 < starDeg d v := by
      rintro (_|i)
      · exact hp
      · exact Nat.one_pos
    have coins : (fun v => Path.reflection (flat (starDeg d v)) (flat_unit (hdg v))) =
        starCoin (flat d) (flat_unit hp) := by
      funext v
      cases v with
      | none => rfl
      | some i => exact Grover.singleton _ _
    rw [← coins] at herr
    have h : d ≤ 2^ls.length + 2 := exact_graph_lower hdg herr none
    by_contra! hlt
    have le : 2^ls.length ≤ (2:ℕ)^(k-1) := Nat.pow_le_pow_right (by decide) (by omega)
    have root : 2^2 ≤ (2:ℕ)^(k-1) := Nat.pow_le_pow_right (by decide) (by omega)
    have q : d = 2^(k-1)*2 := by rw [hd,← pow_succ,Nat.sub_add_cancel (by omega)]
    omega
end Walks.Compile
