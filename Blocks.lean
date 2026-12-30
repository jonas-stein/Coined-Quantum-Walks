import Walks.GraphResult
import Walks.WeakPowers
import Walks.BlockQR

/-!
For any decomposition of the support graph of the final unitary, the two
sides of each component have equal size. The complete product can be
compiled at the sum-of-squares rate for these component sizes. No bound
on the degree of the original walk and no efficient classical preprocessing
assumption is needed.
-/
noncomputable section
namespace Walks.Blocks
open Walks.Cone Walks.Compile Walks.Compile.Layers Walks.Packing Walks.Composition Walks.Filter Finset
open Walks.WeakPhase Walks.PackGap
open scoped InnerProductSpace ComplexConjugate

variable {I V : Type} [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V]
variable (U : UnitaryOp (EuclideanSpace ℂ I)) (p q : I → V)

/-- A support partition may merge components. In particular use the
connected-component labels of the bipartite graph of nonzero entries. -/
def Partition : Prop :=
  ∀ i j, p i ≠ q j → U (basis i) j = 0

def sizeAt (f : I → V) (v : V) := Fintype.card {i // f i = v}

omit [Fintype V] in
theorem balanced (h : Partition U p q) (v : V) : sizeAt p v = sizeAt q v := by
  let w (i j : I) := ‖U (basis i) j‖ ^ 2
  have hc (i : I) : ∑ j, w i j = 1 := by
    change (∑ j, ‖U (basis i) j‖ ^ 2) = 1
    rw [← PiLp.norm_sq_eq_of_L2, U.norm_map]
    simp [basis]
  have hr (j : I) : ∑ i, w i j = 1 := by
    have eq (i : I) : w i j = ‖U.symm (basis j) i‖ ^ 2 := by
      unfold w
      rw [mode_ideal_row]
      simp [basis,EuclideanSpace.inner_single_right]
    simp_rw [eq]
    rw [← PiLp.norm_sq_eq_of_L2, U.symm.norm_map]
    simp [basis]
  have hcount (f : I → V) :
      ((sizeAt f v : ℕ) : ℝ) = ∑ i, if f i = v then (1:ℝ) else 0 := by
    rw [← Finset.sum_filter]
    simp [sizeAt,Fintype.card_subtype]
  apply Nat.cast_injective (R:=ℝ)
  rw [hcount,hcount]
  calc
    _ = ∑ i, ∑ j, if p i = v then w i j else 0 := by
      apply Finset.sum_congr rfl
      intro i _
      by_cases hi : p i = v <;> simp [hi,hc]
    _ = ∑ i, ∑ j, if q j = v then w i j else 0 := by
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      by_cases hij : p i = q j
      · rw [hij]
      · simp [w,h i j hij]
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      by_cases hj : q j = v <;> simp [hj,hr]

def flatten {b : V → ℕ} (f : I → V) (hc : ∀ v, sizeAt f v = b v) :
    Arc b ≃ I :=
  (Equiv.sigmaCongrRight (fun v =>
    (Fintype.equivFinOfCardEq (α:={i // f i = v}) (hc v)).symm)).trans
      (Equiv.sigmaFiberEquiv f)

omit [DecidableEq I] [Fintype V] in
theorem flatten_fiber {b : V → ℕ} (f : I → V) (hc : ∀ v, sizeAt f v = b v)
    (a : Arc b) : f (flatten f hc a) = a.1 := by
  rcases a with ⟨v,i⟩
  exact ((Fintype.equivFinOfCardEq (α:={i // f i = v}) (hc v)).symm i).property


variable {b : V → ℕ} (e f : Arc b ≃ I)

/-- Action of the final unitary in columns. -/
theorem expand (x : EuclideanSpace ℂ I) (j : I) :
    U x j = ∑ i, x i * U (basis i) j := by
  have hx : x = ∑ i, x i • basis i := by
    apply PiLp.ext
    intro k
    simp [Walks.Block.at_sum,basis,EuclideanSpace.single_apply]
  calc
    _ = U (∑ i, x i • basis i) j := congrArg (fun y => U y j) hx
    _ = _ := by simp [map_sum,map_smul,Walks.Block.at_sum]

/-- Restrict columns to a component and keep them in the chosen output order. -/
def cols (v : V) (i : Fin (b v)) : Ports (b v) :=
  (WithLp.equiv 2 _).symm fun j => U (basis (e ⟨v,i⟩)) (f ⟨v,j⟩)

theorem orthogonal
    (hz : ∀ a c : Arc b, a.1 ≠ c.1 → U (basis (e a)) (f c) = 0)
    (v : V) (i j : Fin (b v)) :
    ⟪cols U e f v i,cols U e f v j⟫_ℂ = if i=j then 1 else 0 := by
  let x := U (basis (e ⟨v,i⟩))
  let y := U (basis (e ⟨v,j⟩))
  have g : ⟪x,y⟫_ℂ = if i=j then 1 else 0 := by
    unfold x y
    rw [U.inner_map_map,basis_inner]
    simp [e.injective.eq_iff]
  rw [← g, PiLp.inner_apply, PiLp.inner_apply, ← f.sum_comp (fun a => ⟪x a,y a⟫_ℂ),
      Fintype.sum_sigma, Finset.sum_eq_single v]
  · rfl
  · intro w _ hw
    apply Finset.sum_eq_zero
    intro k _
    have hx : x (f ⟨w,k⟩) = 0 := hz ⟨v,i⟩ ⟨w,k⟩ hw.symm
    rw [hx,inner_zero_left]
  · simp

theorem restrict
    (hz : ∀ a c : Arc b, a.1 ≠ c.1 → U (basis (e a)) (f c) = 0) :
    ∃ F : Coins b, ∀ (x : EuclideanSpace ℂ I) (v : V) (j : Fin (b v)),
      U x (f ⟨v,j⟩) = F v ((WithLp.equiv 2 _).symm fun i => x (e ⟨v,i⟩)) j := by
  refine ⟨fun v => columnsUnitary (cols U e f v) (orthogonal U e f hz v),?_⟩
  intro x v j
  rw [expand, ← e.sum_comp (fun i => x i * U (basis i) (f ⟨v,j⟩)),
      Fintype.sum_sigma, Finset.sum_eq_single v]
  · change _ = (∑ i : Fin (b v), x (e ⟨v,i⟩) • cols U e f v i) j
    rw [Walks.Block.at_sum]
    rfl
  · intro w _ hw
    apply Finset.sum_eq_zero
    intro k _
    rw [hz ⟨w,k⟩ ⟨v,j⟩ hw,mul_zero]
  · simp


/-- Assign the input coordinates to the port blocks. -/
def pack (e : Arc b ≃ I) (x : EuclideanSpace ℂ I) : Space b :=
  (WithLp.equiv 2 _).symm fun v =>
    (WithLp.equiv 2 _).symm fun i => x (e ⟨v,i⟩)

theorem realize
    (hz : ∀ a c : Arc b, a.1 ≠ c.1 → U (basis (e a)) (f c) = 0) :
    ∃ F : Coins b, ∀ x, step (shift (f.trans e.symm)) F (pack e x) = pack e (U x) := by
  obtain ⟨F,hF⟩ := restrict U e f hz
  refine ⟨F,?_⟩
  intro x
  have act (a : Arc b) :
      amplitude (step (shift (f.trans e.symm)) F (pack e x)) a = U x (e a) := by
    obtain ⟨⟨v,i⟩,rfl⟩ := (f.trans e.symm).surjective a
    rw [step_apply,Equiv.trans_apply,e.apply_symm_apply,hF]
    rfl
  apply PiLp.ext
  intro v
  apply PiLp.ext
  intro j
  exact act ⟨v,j⟩

variable {W : Type} [Fintype W] [DecidableEq W] [Nonempty W]

/-- End-to-end bound with the actual disjoint two-qubit gate model. Input
and output component labels can be arbitrary, including the two maps from
the canonical support components. The final permutation is fully charged. -/
theorem split :
    ∃ L : ℕ, ∀ {I V : Type} [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V]
      (U : UnitaryOp (EuclideanSpace ℂ I)) (p q : I → V), Partition U p q →
      ∀ {W : Type} [Fintype W] [DecidableEq W] [Nonempty W] (a : I ↪ W),
      ∃ qs : List (Round W), Good univ qs ∧
        qs.length ≤ L * rate (univ.sup (sizeAt p)) (∑v, sizeAt p v ^ 2) (Fintype.card W) ∧
        ∀ x, run qs (modeCode a x) = modeCode a (U x) := by
  obtain ⟨L,hL⟩ := Walks.Unrestricted.upper
  refine ⟨L,?_⟩
  intro I V _ _ _ _ U p q h W _ _ _ a
  let b := sizeAt p
  let e := flatten (b:=b) p (fun _ => rfl)
  let f := flatten (b:=b) q (fun v => (balanced U p q h v).symm)
  have hz (i j : Arc b) (hne : i.1 ≠ j.1) : U (basis (e i)) (f j) = 0 := by
    apply h
    unfold e f
    rw [flatten_fiber p,flatten_fiber q]
    exact hne
  obtain ⟨F,hF⟩ := realize U e f hz
  let c := e.toEmbedding.trans a
  have enc (x : EuclideanSpace ℂ I) : arcsOn c (pack e x) = modeCode a x := by
    change (∑ i, amplitude (pack e x) i • ket (c i)) = _
    rw [modeCode_apply, ← e.sum_comp (fun i => x i • ket (a i))]
    rfl
  obtain ⟨qs,g,l,t⟩ := hL b c (f.trans e.symm) F
  refine ⟨qs,g,l,?_⟩
  intro x
  rw [← enc,t,hF,enc]


/-- The nonzero entries as edges between two copies of the mode set. -/
def edge : I ⊕ I → I ⊕ I → Prop
  | .inl i, .inr j => U (basis i) j ≠ 0
  | _, _ => False

/-- Undirected connected components, as classes of the equivalence relation
generated by the directed edges. -/
abbrev Component := Quotient (Relation.EqvGen.setoid (edge U))
def source (i : I) : Component U := Quotient.mk _ (.inl i)
def target (j : I) : Component U := Quotient.mk _ (.inr j)

open scoped Classical in
theorem correct : Partition U (source U) (target U) := by
  intro i j h
  by_contra hn
  apply h
  exact Quotient.sound (Relation.EqvGen.rel (r := edge U) (.inl i) (.inr j) hn)

open scoped Classical in
theorem support_split :
    ∃ L : ℕ, ∀ {I : Type} [Fintype I] [DecidableEq I]
      (U : UnitaryOp (EuclideanSpace ℂ I)),
      (∀ v, sizeAt (source U) v = sizeAt (target U) v) ∧
      ∀ {W : Type} [Fintype W] [DecidableEq W] [Nonempty W] (a : I ↪ W),
      ∃ qs : List (Round W), Good univ qs ∧
        qs.length ≤ L * rate (univ.sup (sizeAt (source U)))
          (∑v, sizeAt (source U) v ^ 2) (Fintype.card W) ∧
        ∀ x, run qs (modeCode a x) = modeCode a (U x) := by
  obtain ⟨L,hL⟩ := split
  refine ⟨L,?_⟩
  intro I _ _ U
  refine ⟨balanced U _ _ (correct U),?_⟩
  intro W _ _ _ a
  exact hL U _ _ (correct U) a

end Walks.Blocks
end
#print axioms Walks.Blocks.support_split
