import WalkReview.ReflectionSupport

/-! Exact support-sensitive synthesis with no auxiliary wires. -/
noncomputable section
namespace Walks.Compile
open Walks.Cone Walks.Composition Walks.Filter Walks.Packing Walks.Resources Walks.Exact Finset
open scoped InnerProductSpace ComplexConjugate
variable {d : ℕ}

theorem axis_act_eq (s : Ports d) (hu : ‖s‖=1) :
    Axis.act (Path.reflection s hu) = Exact.reflect s := by
  symm
  funext x i
  let y := (EuclideanSpace.equiv (Fin d) ℂ).symm x
  change 2*s i*dot s y - y i = (Path.reflection s hu y) i
  rw [Path.reflection_apply,Axis.dot_inner]
  change 2*s i*_ - y i = 2 * (⟪s,y⟫_ℂ * s i) - y i
  ring

def axisLayers (s : Ports d) : ℕ := max (2 * height (axisSupport s).card - 1) 1

theorem support_local (s : Ports d) (hu : 0 < d → ‖s‖=1) :
    ∃ G, Realize univ (axisLayers s) G (Axis.act (reflectionOrEmpty s hu)) := by
  by_cases hd : 0 < d
  case neg =>
    rw [reflectionOrEmpty,dif_neg hd]
    exact ⟨0, Realize.nil.weaken (empty_subset _) (Nat.zero_le _) le_rfl⟩
  let S := axisSupport s
  have hn := hu hd
  have hz (i : Fin d) (hi : i ∉ S) : s i = 0 := by
    by_contra h
    exact hi (mem_filter.mpr ⟨mem_univ _,h⟩)
  have non : 0 < S.card := by
    by_contra! h
    have H : s = 0 := by
      apply PiLp.ext
      intro i
      exact hz i (by simp [card_eq_zero.mp (Nat.eq_zero_of_le_zero h)])
    rw [H,norm_zero] at hn
    exact zero_ne_one hn
  let u : Fin S.card ≃ ↥S := (Fintype.equivFinOfCardEq (by simp : Fintype.card ↥S = S.card)).symm
  let e : Fin S.card ↪ Fin d := ⟨fun i => (u i).val,
    fun _ _ h => u.injective (Subtype.ext h)⟩
  have he (i) : e i ∈ S := (u i).property
  have onto (j) (hj : j ∈ S) : ∃ i, e i = j := by
    obtain ⟨i,hi⟩ := u.surjective ⟨j,hj⟩
    exact ⟨i,congrArg Subtype.val hi⟩
  have im : univ.image e = S := by
    ext j
    constructor
    · intro hj; obtain ⟨i,_,rfl⟩ := mem_image.mp hj; exact he i
    intro hj
    obtain ⟨i,hi⟩ := onto j hj
    exact mem_image.mpr ⟨i,mem_univ _,hi⟩
  let t : Ports S.card := (EuclideanSpace.equiv _ ℂ).symm fun i => s (e i)
  have dots (x : Vec (Fin d)) : dot t (x ∘ e) = dot s x := by
    unfold dot
    rw [← sum_subset (subset_univ S) (f:=fun i => conj (s i) * x i)
      (by intro i _ hi; simp [hz i hi])]
    conv_rhs => rw [← im,sum_image e.injective.injOn]
    rfl
  have ht : ‖t‖=1 := by
    have H : dot t t = dot s s := dots s
    rw [Axis.dot_inner,Axis.dot_inner,inner_self_eq_norm_sq_to_K,
      inner_self_eq_norm_sq_to_K,hn] at H
    have R : ‖t‖^2 = (1:ℝ)^2 := by exact_mod_cast H
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp R
  have tplan := (exact_local_compile t ht non).rename e
  rw [im,axis_act_eq] at tplan
  have plan := tplan.par (phases Sᶜ (-1) (by simp)) disjoint_compl_right
  have eq : (fun (x : Vec (Fin d)) i => if i ∈ Sᶜ then -1*x i else x i) ∘
      Compile.extend e (Exact.reflect t) = Exact.reflect s := by
    funext x j
    by_cases hj : j ∈ S
    · obtain ⟨i,rfl⟩ := onto j hj
      rw [Function.comp_apply,if_neg (by simpa using hj : e i ∉ Sᶜ),Compile.extend_on]
      unfold Exact.reflect
      rw [dots]
      rfl
    have h : j ∉ Set.range e := by rintro ⟨i,rfl⟩;exact hj (he i)
    simp [hj,Compile.extend_off e _ _ h,Exact.reflect,hz j hj]
  rw [eq] at plan
  rw [reflectionOrEmpty,dif_pos hd,axis_act_eq]
  exact ⟨_,plan.weaken (subset_univ _) le_rfl le_rfl⟩

variable {V : Type} [Fintype V] [DecidableEq V] {deg : V → ℕ}
theorem specified_support_upper (s : ∀ v, Ports (deg v)) (hu : ∀ v, 0 < deg v → ‖s v‖ = 1)
    (p : Equiv.Perm (Arc deg)) :
    ∃ ls : List (Round (Arc deg)), ls.length ≤ (univ.sup fun v => axisLayers (s v)) + 2 ∧
      (∀ r ∈ ls, r.gates.Pairwise (fun i j => Disjoint i.sites j.sites)) ∧
      ∀ x, run ls (arcCode deg x) = arcCode deg 
        (step (shift p) (fun v => reflectionOrEmpty (s v) (hu v)) x) := by
  choose G loc using (fun v => support_local (s v) (hu v))
  obtain ⟨ls,h,_,q,_,a⟩ := permutation_step_physical
    (fun v => reflectionOrEmpty (s v) (hu v)) (fun v => axisLayers (s v)) G loc p
  exact ⟨ls,h,q,a⟩

/-- For an involution, disjoint SWAPs suffice even if some arcs are fixed. -/
theorem specified_support_involution (s : ∀ v, Ports (deg v)) (hu : ∀ v, 0 < deg v → ‖s v‖ = 1)
    (p : Equiv.Perm (Arc deg)) (hp : Function.Involutive p) :
    ∃ ls : List (Round (Arc deg)), ls.length ≤ (univ.sup fun v => axisLayers (s v)) + 1 ∧
      (∀ r ∈ ls, r.gates.Pairwise (fun i j => Disjoint i.sites j.sites)) ∧
      ∀ x, run ls (arcCode deg x) = arcCode deg
        (step (shift p) (fun v => reflectionOrEmpty (s v) (hu v)) x) := by
  let F : Coins deg := fun v => reflectionOrEmpty (s v) (hu v)
  choose G loc using (fun v => support_local (s v) (hu v))
  have hs := involution Finset.univ p hp (by simp)
  have e : (fun x i => x (p i)) ∘ arcAct (rows F) = arcAct (step (shift p) F) := by
    funext x i
    change amplitude (rows F (toSpace x)) (p i) = amplitude (rows F (toSpace x)) (p.symm i)
    rw [show p.symm i = p i from p.symm_apply_eq.mpr (hp i).symm]
  have r := (rows_compile F (fun v => axisLayers (s v)) G loc).seq hs
  rw [e] at r
  obtain ⟨ls,h,_,q,_,a⟩ := r.onArcs
  exact ⟨ls,h,q,a⟩
end Walks.Compile
end
#print axioms Walks.Compile.specified_support_upper
#print axioms Walks.Compile.specified_support_involution
