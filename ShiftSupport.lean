import WalkReview.ReflectionSupport

/-! Light cones include the output label. A shift to another vertex consumes
one place in that cone in addition to the nonzero inputs of the row. -/
noncomputable section
namespace Walks.Compile
open Walks.Cone Walks.Composition Walks.Filter Walks.Packing Walks.EntryField Finset
open scoped InnerProductSpace ComplexConjugate BigOperators
variable {W : Type} [Fintype W] [DecidableEq W]

/-- Keeping the output wires in the support of the backward observable. -/
theorem cone_with_wire (ls : List (Round W)) (S : Finset W) {A : Op W} (ha : Local S A) :
    ∃ T : Finset W, S ⊆ T ∧ T.card ≤ S.card * 2^ls.length ∧ Local T (back (run ls) A) := by
  induction ls with
  | nil =>
    have e : back (run ([] : List (Round W))) A = A := by
      apply LinearMap.ext
      intro
      rfl
    exact ⟨S,Subset.rfl,by simp,e.symm ▸ ha⟩
  | cons l ls ih =>
    obtain ⟨T,sub,ht,h⟩ := ih
    refine ⟨enlarge l T,sub.trans subset_union_left,?_,?_⟩
    · simp only [List.length_cons, pow_succ,← mul_assoc]
      exact (double_card l T).trans (Nat.mul_le_mul_right _ ht)
    · have e : back (run (l::ls)) A = back (runG l.gates) (back (run ls) A) := by
        apply LinearMap.ext
        intro
        rfl
      rw [e]
      exact runG_support l T l.gates (fun _ x => x) (h.mono subset_union_left)

variable {I : Type} [Fintype I] [DecidableEq I]
  {a : I ↪ W} {ls : List (Round W)} {U : UnitaryOp (EuclideanSpace ℂ I)} {ε : ℝ}
theorem row_missed_mass_with_wire (herr : ‖defect (modeCode a) (run ls) U‖ ≤ ε) (j : I) :
    ∃ F : Finset I, j ∈ F ∧ F.card ≤ 2^ls.length ∧ (2 ≤ Fᶜ.card →
      ∑ i ∈ Fᶜ, ‖(U.symm (EuclideanSpace.single j 1)) i‖^2 ≤ 4*ε^2) := by
  let S : Finset W := {a j}
  obtain ⟨T,sub,ht,ha⟩ := cone_with_wire ls S (event_local S)
  let F := univ.filter (fun i => a i ∈ T)
  refine ⟨F,mem_filter.mpr ⟨mem_univ _,sub (mem_singleton_self _)⟩,?_,?_⟩
  · have c : F.card ≤ T.card :=
      card_le_card_of_injOn a (fun i hi => (mem_filter.mp hi).2) a.injective.injOn
    exact c.trans (by simpa [S] using ht)
  intro hF
  let z := U.symm (EuclideanSpace.single j 1)
  let r := ‖evt S (run ls vac)‖
  have k (x : EuclideanSpace ℂ I) (hx : ∀ i ∈ F, x i = 0) :
      |‖x‖ * r - ‖⟪z,x⟫_ℂ‖| ≤ ε * ‖x‖ := by
    have hx' (i : I) (hi : a i ∈ T) := hx i (mem_filter.mpr ⟨mem_univ _,hi⟩)
    have h := (encoded_bound ((norm_nonneg _).trans herr)).mp herr x
    have hh := (abs_norm_sub_norm_le (evt S (run ls (modeCode a x)))
      (evt S (modeCode a (U x)))).trans (by
        rw [← map_sub]; exact (mask_contract _ _).trans h : _ ≤ ε * ‖x‖)
    rw [mode_event_outside ha a x hx',mode_single_event,mode_ideal_row] at hh
    exact hh
  obtain ⟨w,hw,hwF,hwz⟩ := outside_kernel z F hF
  have hr : r ≤ ε := by
    have e := (abs_le.mp (k w hwF)).2
    rw [hwz,norm_zero,sub_zero,mul_comm] at e
    exact (mul_le_mul_right hw).mp e
  have claim (x : EuclideanSpace ℂ I) (hx : ∀ i ∈ F, x i = 0) :
      ‖⟪z,x⟫_ℂ‖ ≤ (2*ε)*‖x‖ := by
    nlinarith [(abs_le.mp (k x hx)).1,mul_le_mul_of_nonneg_left hr (norm_nonneg x)]
  refine (missed_energy z F (2*ε) claim).trans ?_
  ring_nf
  exact le_rfl

variable {V : Type} [Fintype V] [DecidableEq V] {deg : V → ℕ}
theorem arc_final_lower_with_wire {a : Arc deg ↪ W} {ls : List (Round W)}
    {B : UnitaryOp (Space deg)} (herr : ‖defect (arcsOn a) (run ls) B‖ ≤ ε) (j : Arc deg) :
    ∃ F : Finset (Arc deg), j ∈ F ∧ F.card ≤ 2^ls.length ∧ (2 ≤ Fᶜ.card →
      ∑ i ∈ Fᶜ, ‖((finalMatrix B).symm (EuclideanSpace.single j 1)) i‖^2 ≤ 4*ε^2) := by
  have he := (norm_nonneg _).trans herr
  have h : ‖defect (modeCode a) (run ls) (finalMatrix B)‖ ≤ ε := by
    apply (encoded_bound he).mpr
    intro x
    have hh := (encoded_bound he).mp herr ((flattenArcs deg).symm x)
    rw [LinearIsometryEquiv.norm_map] at hh
    exact hh
  exact row_missed_mass_with_wire h j

theorem exists_nonhalf_support {d : ℕ} (s : Ports d) (hu : 0 < d → ‖s‖ = 1)
    (hr : 3 ≤ (axisSupport s).card) :
    ∃ j ∈ axisSupport s, 2 * ‖s j‖^2 ≠ (1:ℝ) := by
  let S := axisSupport s
  change 3 ≤ S.card at hr
  have cap : S.card ≤ d := by simpa using card_le_univ S
  have hs : ‖s‖ = 1 := hu (by omega)
  by_contra! h
  have total : ∑ j ∈ S, ‖s j‖^2 = 1 := by
    rw [sum_subset (subset_univ S) (f := fun j => ‖s j‖^2) (by
      intro i _ hi
      have empty : s i = 0 := by simpa [S,axisSupport] using hi
      simp [empty])]
    rw [← PiLp.norm_sq_eq_of_L2,hs,one_pow]
  have sum : (S.card:ℝ) = 2 := by
    calc
      (S.card:ℝ) = ∑ _j ∈ S, (1:ℝ) := by simp
      _ = ∑ j ∈ S, 2 * ‖s j‖^2 := sum_congr rfl fun j hj => (h j hj).symm
      _ = 2 := by rw [← Finset.mul_sum,total,mul_one]
  have cc : S.card = 2 := by exact_mod_cast sum
  omega

theorem reflection_full_row (s : ∀ v, Ports (deg v)) (hu : ∀ v, 0 < deg v → ‖s v‖ = 1)
    (p : Equiv.Perm (Arc deg)) (v : V) (j i : Fin (deg v))
    (hne : 2 * ‖s v j‖^2 ≠ (1:ℝ)) (hi : s v i ≠ 0) (hj : s v j ≠ 0) :
    (finalMatrix (step (shift p) (fun u => reflectionOrEmpty (s u) (hu u)))).symm
      (EuclideanSpace.single (p ⟨v,j⟩) 1) ⟨v,i⟩ ≠ 0 := by
  let C : Coins deg := fun u => reflectionOrEmpty (s u) (hu u)
  let U := finalMatrix (step (shift p) C)
  let x := EuclideanSpace.single (⟨v,i⟩ : Arc deg) (1:ℂ)
  let y := EuclideanSpace.single (p ⟨v,j⟩) (1:ℂ)
  have he : U x (p ⟨v,j⟩) = C v (EuclideanSpace.single i 1) j := by
    change amplitude (step (shift p) C ((flattenArcs deg).symm x)) (p ⟨v,j⟩) = _
    rw [show (flattenArcs deg).symm x = _ from PackGap.basis_row deg v i,
      step,LinearIsometryEquiv.trans_apply,oneRow_rows]
    change amplitude (oneRow v (C v (EuclideanSpace.single i 1))) (p.symm (p ⟨v,j⟩)) = _
    rw [Equiv.symm_apply_apply]
    simp [amplitude,oneRow]
  intro hz
  change U.symm y ⟨v,i⟩ = 0 at hz
  have adj := U.inner_map_map (U.symm y) x
  rw [U.apply_symm_apply] at adj
  change ⟪EuclideanSpace.single (p ⟨v,j⟩) (1:ℂ), U x⟫_ℂ =
    ⟪U.symm y, EuclideanSpace.single (⟨v,i⟩ : Arc deg) (1:ℂ)⟫_ℂ at adj
  rw [EuclideanSpace.inner_single_left,EuclideanSpace.inner_single_right] at adj
  have nz : C v (EuclideanSpace.single i 1) j ≠ 0 := by
    have pos := Nat.zero_lt_of_lt i.isLt
    by_cases ne : i = j
    · subst i
      simp only [C,reflectionOrEmpty,dif_pos pos,Path.reflection_apply,EuclideanSpace.inner_single_right,
        map_one,one_mul,mul_one,PiLp.sub_apply,PiLp.smul_apply,smul_eq_mul,EuclideanSpace.single_apply,
        if_pos rfl,Complex.conj_mul']
      intro zero
      apply hne
      simp only [ite_true] at zero
      exact_mod_cast sub_eq_zero.mp zero
    · simp [C,reflectionOrEmpty,pos,Path.reflection_apply,EuclideanSpace.inner_single_right,
        EuclideanSpace.single_apply,Ne.symm ne,ne,hj,hi]
  apply nz
  rw [← he]
  simpa only [map_one,one_mul,hz,map_zero,zero_mul,mul_one] using adj


/-- The shift sends the selected row to a different block. In a simple
undirected graph with reversal, n ≥ 2d_v, so the size condition follows
whenever the support has at least three entries. -/
theorem shifted_support_lower {a : Arc deg ↪ W} {ls : List (Round W)}
    {p : Equiv.Perm (Arc deg)}
    (s : ∀ v, Ports (deg v)) (hu : ∀ v, 0 < deg v → ‖s v‖ = 1)
    (herr : ‖defect (arcsOn a) (run ls) (step (shift p)
      (fun v => reflectionOrEmpty (s v) (hu v)))‖ ≤ 0) (v : V)
    (hr : 3 ≤ (axisSupport (s v)).card)
    (hm : deg v + 2 ≤ Fintype.card (Arc deg))
    (hs : ∀ i : Fin (deg v), (p ⟨v,i⟩).1 ≠ v) :
    (axisSupport (s v)).card + 1 ≤ 2^ls.length := by
  let S := axisSupport (s v)
  change S.card + 1 ≤ _
  obtain ⟨j,hj,hne⟩ := exists_nonhalf_support (s v) (hu v) hr
  let B := step (shift p) (fun u => reflectionOrEmpty (s u) (hu u))
  let z := (finalMatrix B).symm (EuclideanSpace.single (p ⟨v,j⟩) 1)
  obtain ⟨F,mem,small,miss⟩ := arc_final_lower_with_wire herr (p ⟨v,j⟩)
  by_cases two : 2 ≤ Fᶜ.card
  · have sub : ∀ i ∈ S, sourceEmbed deg v i ∈ F.erase (p ⟨v,j⟩) := by
      intro i hi
      apply mem_erase.mpr
      refine ⟨fun h => hs j (congrArg (fun x : Arc deg => x.1) h.symm),?_⟩
      by_contra hn
      have nz : z (sourceEmbed deg v i) ≠ 0 :=
        reflection_full_row s hu p v j i hne (mem_filter.mp hi).2 (mem_filter.mp hj).2
      have hp := pow_pos (norm_pos_iff.mpr nz) 2
      have le := single_le_sum (f:=fun k => ‖z k‖^2) (fun _ _ => sq_nonneg _)
        (Finset.mem_compl.mpr hn)
      exact (not_lt_of_ge (le.trans (show ∑ k ∈ Fᶜ, ‖z k‖^2 ≤ 0 by
        simpa only [zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero] using miss two))) hp
    have c := card_le_card_of_injOn (sourceEmbed deg v) sub (sourceEmbed deg v).injective.injOn
    rw [card_erase_of_mem mem] at c
    have : 0 < F.card := Finset.card_pos.mpr ⟨_,mem⟩
    omega
  · rw [card_compl] at two
    have size : S.card ≤ deg v := by simpa using card_le_univ S
    omega
end Walks.Compile
end
#print axioms Walks.Compile.shifted_support_lower
