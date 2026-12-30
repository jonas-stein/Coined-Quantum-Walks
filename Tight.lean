import Walks.EndToEnd
import Walks.PhysicalGraphLower

/-! The constructed and competing circuits share the same target and
the same physical norm. Only competitors can have extra clean wires. -/
noncomputable section
namespace Walks.Compile
open Walks.Cone Walks.Composition Walks.Packing Walks.Filter Walks.Resources Walks.Grover
variable {V : Type} [Fintype V] [DecidableEq V] {deg : V → ℕ} {M Δ : ℕ} {ε κ : ℝ}

theorem tight_physical (hd : ∀ v, 0 < deg v) (hm : ∀ v, deg v ≤ Δ)
    (edges : ∑ v, deg v = 2*M) (p : Equiv.Perm (Arc deg)) (hp : Function.Involutive p)
    (loopless : ∀ i, (p i).1 ≠ i.1) (he : 0 < ε) (hs : ε ≤ 1/4) (hk : 1 ≤ κ) :
    ∃ s : ∀ v, Ports (deg v), ∃ hu : ∀ v, ‖s v‖ = 1,
      (∀ v i, (deg v:ℝ) * ‖s v i‖^2 ≤ κ) ∧
      (κ = 1 → s = fun v => flat (deg v)) ∧
      ∃ ls : List (Round (Arc deg)),
        (∀ r ∈ ls, r.gates.Pairwise (fun i j => Disjoint i.sites j.sites)) ∧
        ls.length ≤ cap κ ε + 1 ∧
        ls.length ≤ 2840 + 564 * height (min (Δ:ℝ) (κ/ε^2)) ∧
        gateCount ls ≤ 49*M ∧
        ‖defect (arcsOn (Function.Embedding.refl _)) (run ls)
          (step (shift p) (fun v => Path.reflection (s v) (hu v)))‖ ≤ ε ∧
        ∀ (W : Type) [Fintype W] [DecidableEq W] (cs : List (Round W)) (a : Arc deg ↪ W),
          ‖defect (arcsOn a) (run cs) (step (shift p)
            (fun v => Path.reflection (s v) (hu v)))‖ ≤ ε →
          (∀ v, min (deg v:ℝ) (κ/ε^2) / 20 ≤ (2:ℝ)^cs.length ∧
            height (min (deg v:ℝ) (κ/ε^2)) ≤ cs.length + 5) ∧
          M ≤ gateCount cs ∧ (0 < M → 1 ≤ cs.length) ∧
          ls.length ≤ 2840 + 564 * (cs.length + 5) ∧ gateCount ls ≤ 49*gateCount cs := by
  obtain ⟨s,hu,hc,uf,lower⟩ := graph_weighted_lower hd hk he hs
  obtain ⟨ls,ld,lc,ll,_,gc,dis,_,_,_,err⟩ := walk_physical hd hm edges p hp he hs hk s hu hc
  refine ⟨s,hu,hc,uf,ls,dis,lc,ll,gc,by rw [arcsOn_refl]; exact err,?_⟩
  intro W _ _ cs a acc
  obtain ⟨low,comp⟩ := lower W cs a p acc
  obtain ⟨sz,pos⟩ := defect_step_size acc edges loopless (by linarith)
  exact ⟨low,sz,pos,ld.trans comp,gc.trans (Nat.mul_le_mul_left _ sz)⟩

theorem exact_graph_lower (hd : ∀ v, 0 < deg v)
    {W : Type} [Fintype W] [DecidableEq W] {ls : List (Round W)}
    {a : Arc deg ↪ W} {p : Equiv.Perm (Arc deg)}
    (herr : ‖defect (arcsOn a) (run ls) (step (shift p)
      (fun v => Path.reflection (flat (deg v)) (flat_unit (hd v))))‖ ≤ 0) :
    ∀ v, deg v ≤ 2^ls.length + 2 := by
  intro v
  by_cases hv : 2 ≤ deg v
  · have u : Lower.UnitVec (Lower.uniform (deg v)) := by
      have hp : (0:ℝ) < deg v := by exact_mod_cast hd v
      simp only [Lower.UnitVec,Lower.uniform,Real.sq_sqrt (by positivity : 0 ≤ 1/(deg v:ℝ)),
        Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
      field_simp
    exact sharp_exact_depth hv (defect_row_accurate herr v _ u rfl)
  · exact (lt_of_not_ge hv).le.trans (Nat.le_add_left _ _)

end Walks.Compile
