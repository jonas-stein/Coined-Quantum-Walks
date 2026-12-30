import Walks.CompileCoin
import Walks.PhysicalRow
import Walks.PhysicalGraph
import Walks.TreeCompileCounts

/-! No spectral, circuit-existence or unitary-synthesis premise is needed here.
The operator error is taken into the full Boolean-register output space. -/
noncomputable section
namespace Walks.Compile
open Walks.Cone Walks.Composition Walks.Packing Walks.Filter Walks.Resources Walks.Grover
variable {d : ℕ} {ε κ : ℝ}

/-- The list itself has the claimed depth and size. It also preserves the
one-particle subspace exactly on every input, regardless of the tolerance. -/
theorem weighted_physical (hd : 0 < d) (he : 0 < ε) (hs : ε ≤ 1/4) (hk : 1 ≤ κ)
    (s : Ports d) (hu : ‖s‖ = 1) (bound : ∀ i, (d:ℝ)*‖s i‖^2 ≤ κ) :
    ∃ ls : List (Round (Fin d)), ls.length ≤ coinLayers d κ ε ∧
      gateCount ls ≤ coinSize d κ ε ∧ ls.length ≤ cap κ ε ∧
      ls.length ≤ 2839 + 564 * height (min (d:ℝ) (κ/ε^2)) ∧ gateCount ls ≤ 24*d ∧
      (∀ r ∈ ls, r.gates.Pairwise (fun i j => Disjoint i.sites j.sites)) ∧
      (∀ r ∈ ls, ∀ b ∈ r.gates, b.u vac = vac) ∧ run ls vac = vac ∧
      (∃ U : UnitaryOp (Ports d), ∀ x, run ls (code (Fin d) x) = code (Fin d) (U x)) ∧
      ‖defect (code (Fin d)) (run ls) (Path.reflection s hu)‖ ≤ ε := by
  obtain ⟨U,c,e⟩ := row hd he hs hk s hu bound
  obtain ⟨ls,ld,lg,dis,each,hv,act,err⟩ := physical_row_error c e
  exact ⟨ls,ld,lg,ld.trans (depth_budget hd hk),ld.trans (logarithmic_budget hd hk he hs),
    lg.trans (linear_budget _ hk ε),dis,each,hv,⟨U,act⟩,err⟩

/-- A fixed accuracy chooses ONE cap before seeing the number of ports.
The accurate predicate is precisely the one used for the competing circuits. -/
theorem uniform_physical (he : 0 < ε) (hs : ε ≤ 1/4) :
    ∃ C : ℕ, C = cap 1 ε ∧ ∀ d : ℕ, ∀ hd : 0 < d,
      ∃ ls : List (Round (Fin d)), ls.length ≤ C ∧ ls.length ≤ coinLayers d 1 ε ∧
        gateCount ls ≤ coinSize d 1 ε ∧ gateCount ls ≤ 24*d ∧
        (∀ r ∈ ls, r.gates.Pairwise (fun i j => Disjoint i.sites j.sites)) ∧
        (∀ r ∈ ls, ∀ b ∈ r.gates, b.u vac = vac) ∧ run ls vac = vac ∧
        ‖defect (code (Fin d)) (run ls) (Path.reflection (flat d) (flat_unit hd))‖ ≤ ε ∧
        Accurate ls (Function.Embedding.refl _) (Function.Embedding.refl _) (Lower.uniform d) ε ∧
        (2 ≤ d → ∀ (W : Type) [Fintype W] [DecidableEq W] (cs : List (Round W))
            (a b : Fin d ↪ W), Accurate cs a b (Lower.uniform d) ε →
            ls.length ≤ 2839 + 564 * (cs.length + 5)) := by
  refine ⟨cap 1 ε,rfl,?_⟩
  intro d hd
  obtain ⟨ls,ld,lg,dc,_,gc,dis,each,hv,_,err⟩ :=
    weighted_physical hd he hs le_rfl _ (flat_unit hd) (flat_cap hd)
  refine ⟨ls,dc,ld,lg,gc,dis,each,hv,err,defect_flat_accurate hd err,?_⟩
  intro hd' W _ _ cs a b acc
  exact ld.trans (Main.uniform_comparison hd' he hs acc)

variable {V : Type} [Fintype V] [DecidableEq V] {deg : V → ℕ} {M Δ : ℕ}

/-- A single list of physical qubit layers for all rows, including the shift.
No ancillary wire occurs in its type. -/
theorem walk_physical (hd : ∀ v, 0 < deg v) (hm : ∀ v, deg v ≤ Δ)
    (edges : ∑ v, deg v = 2*M) (p : Equiv.Perm (Arc deg)) (hp : Function.Involutive p)
    (he : 0 < ε) (hs : ε ≤ 1/4) (hk : 1 ≤ κ)
    (s : ∀ v, Ports (deg v)) (hu : ∀ v, ‖s v‖ = 1)
    (bound : ∀ v i, (deg v:ℝ)*‖s v i‖^2 ≤ κ) :
    ∃ ls : List (Round (Arc deg)),
      ls.length ≤ (Finset.univ.sup fun v => coinLayers (deg v) κ ε) + 1 ∧
      ls.length ≤ cap κ ε + 1 ∧
      ls.length ≤ 2840 + 564 * height (min (Δ:ℝ) (κ/ε^2)) ∧
      gateCount ls ≤ (∑ v, coinSize (deg v) κ ε) + M ∧ gateCount ls ≤ 49*M ∧
      (∀ r ∈ ls, r.gates.Pairwise (fun i j => Disjoint i.sites j.sites)) ∧
      (∀ r ∈ ls, ∀ b ∈ r.gates, b.u vac = vac) ∧ run ls vac = vac ∧
      (∃ U : Coins deg, ∀ x, run ls (arcCode deg x) = arcCode deg (step (shift p) U x)) ∧
      ‖defect (arcCode deg) (run ls)
        (step (shift p) (fun v => Path.reflection (s v) (hu v)))‖ ≤ ε := by
  choose U cost err using fun v => row (hd v) he hs hk (s v) (hu v) (bound v)
  let D := fun v => coinLayers (deg v) κ ε
  let g := fun v => coinSize (deg v) κ ε
  let W : Coins deg := fun v => Path.reflection (s v) (hu v)
  obtain ⟨ls,ld,lg,dis,each,hv,act⟩ := (step_compile U D g cost p hp edges).onArcs_each
  have capd : Finset.univ.sup D ≤ cap κ ε :=
    Finset.sup_le fun v _ => depth_budget (hd v) hk
  exact ⟨ls,ld,ld.trans (Nat.add_le_add_right capd 1),ld.trans (step_depth deg Δ hd hm hk he hs),
    lg,lg.trans (step_size deg M edges hk ε),dis,each,hv,⟨U,act⟩,
    (physical_step_bound _ _ _ U W act he.le).mpr err⟩

end Walks.Compile
