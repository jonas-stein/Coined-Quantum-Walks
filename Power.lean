import Walks.PackGapLower
import Walks.ParamRoots
import Walks.ParamAction

/-!
Static walk lower bound for all powers by specialization at unitary roots.
-/
noncomputable section
namespace Walks.Persistent
open Walks.Composition Walks.Cone Walks.Packing Walks.Filter Walks.Compile
  Walks.Growth Walks.EntryField Walks.Param Finset
open scoped InnerProductSpace
set_option maxHeartbeats 800000
variable {V : Type} [Fintype V] [DecidableEq V] {deg : V → ℕ}
abbrev Entry (deg : V → ℕ) := Σ v, Fin (deg v) × Fin (deg v)
def mat (C : Coins deg) (i : Entry deg) :=
  C i.1 (EuclideanSpace.single i.2.1 1) i.2.2


open Cardinal Set in
theorem independent_generators {ι : Type} [Fintype ι] (g₀ z : ι → ℂ)
    (hz : AlgebraicIndependent ℚ z)
    (h : ∀ i, z i ∈ IntermediateField.adjoin ℚ (insert Complex.I (Set.range g₀))) :
    AlgebraicIndependent ℚ g₀ := by
  let K := IntermediateField.adjoin ℚ (insert Complex.I (Set.range g₀))
  let g : ι → K := fun i =>
    ⟨g₀ i, IntermediateField.subset_adjoin ℚ _ (Set.mem_insert_of_mem _ (Set.mem_range_self i))⟩
  let A := Algebra.adjoin ℚ (Set.range g)
  have gen (x : K) (hx : x ∈ A) : IsAlgebraic A x :=
    isAlgebraic_algebraMap (A:=K) (⟨x,hx⟩ : A)
  haveI alg : Algebra.IsAlgebraic A K := by
    constructor
    rintro ⟨x,hx⟩
    refine IntermediateField.adjoin_induction ℚ
      (s:=insert Complex.I (Set.range g₀)) (p:=fun y hy => IsAlgebraic A (⟨y,hy⟩ : K))
      ?_ ?_ ?_ ?_ ?_ hx
    · intro y hy
      rcases hy with rfl|hy
      · apply IsAlgebraic.of_pow (n:=2) (by decide)
        apply gen
        have e : (⟨Complex.I,IntermediateField.subset_adjoin ℚ _ (Set.mem_insert _ _)⟩ : K)^2 =
            -1 := by
          apply Subtype.ext
          exact Complex.I_sq
        rw [e]
        exact A.neg_mem (A.one_mem)
      · obtain ⟨i,rfl⟩ := hy
        exact gen _ (Algebra.subset_adjoin (show g i ∈ Set.range g from ⟨_,rfl⟩))
    · intro y
      exact gen _ (A.algebraMap_mem y)
    · intro u v _ _ a b
      exact a.add b
    · intro u _ a
      exact a.inv
    · intro u v _ _ a b
      exact a.mul b
  let w : ι → K := fun i => ⟨z i,h i⟩
  have independent : AlgebraicIndependent ℚ w :=
    AlgebraicIndependent.of_comp K.val hz
  have hi := Algebra.IsAlgebraic.isTranscendenceBasis_of_le_trdeg_of_finite ℚ g
    independent.cardinalMk_le_trdeg
  exact hi.1.map' (f:=K.val) Subtype.val_injective

omit [DecidableEq V] in
theorem generic_coin (d : V → ℕ) {x : Entry d → ℝ}
    (hx : AlgebraicIndependent ℚ (fun i => (x i : ℂ))) :
    AlgebraicIndependent ℚ (mat (deg:=d)
      (fun v => coin (fun i j => x ⟨v,i,j⟩))) := by
  refine independent_generators _ _ hx ?_
  rintro ⟨v,i,j⟩
  apply recover_coin (hI:=IntermediateField.subset_adjoin ℚ _ (Set.mem_insert _ _))
    (x:=fun k l => x ⟨v,k,l⟩) _ i j
  intro k l
  exact IntermediateField.subset_adjoin ℚ _ (Set.mem_insert_of_mem _
    ⟨⟨v,k,l⟩,rfl⟩)


open MvPolynomial
variable (p : Equiv.Perm (Arc deg))

def polynomial (a : Arc deg) : ℕ → Arc deg → MvPolynomial (Entry deg) ℚ
  | 0, b => if b = a then 1 else 0
  | t+1, b => let q := p.symm b;
               ∑ i : Fin (deg q.1), polynomial a t ⟨q.1,i⟩ * MvPolynomial.X ⟨q.1,i,q.2⟩

theorem coin_sum {d : ℕ} (C : UnitaryOp (Ports d)) (x : Ports d) (i : Fin d) :
    C x i = ∑ j, x j * C (EuclideanSpace.single j 1) i := by
  have hh : x = ∑ j, x j • basisVec j := by
    apply PiLp.ext
    intro k
    rw [← test k (∑ j, x j • basisVec j),inner_sum]
    simp [inner_smul_right,test,basisVec,EuclideanSpace.single_apply]
  conv_lhs => rw [← test i (C x),hh,map_sum,inner_sum]
  simp only [map_smul,inner_smul_right,basisVec,EuclideanSpace.inner_single_left,map_one,one_mul]

abbrev power (C : Coins deg) (T : ℕ) :=
  steps (fun _ => step (shift p) C) T

theorem eval_poly (C : Coins deg) (v : V) (i : Fin (deg v)) (T : ℕ) (b : Arc deg) :
    aeval (mat C) (polynomial p ⟨v,i⟩ T b) =
      amplitude (power p C T (oneRow v (basisVec i))) b := by
  induction T generalizing b with
  | zero =>
    obtain ⟨w,j⟩ := b
    by_cases h : w = v
    · subst w
      simp [polynomial,power,steps,amplitude,oneRow,basisVec,
        EuclideanSpace.single_apply]
    · simp [polynomial,power,steps,amplitude,oneRow,basisVec,h]
  | succ t ih =>
    obtain ⟨⟨w,j⟩,rfl⟩ := p.surjective b
    rw [polynomial,p.symm_apply_apply, map_sum]
    change _ = amplitude (step (shift p) C (power p C t (oneRow v (basisVec i)))) (p ⟨w,j⟩)
    rw [step_apply,coin_sum]
    simp only [map_mul,aeval_X,ih,amplitude,mat]


variable {p} {A : Blocks deg} {T : ℕ}

def input (A : Blocks deg) (v : V) (i : Fin (blockDegree A v)) : Arc deg :=
  ⟨v,(subblock (A v)).e i⟩

def output (p : Equiv.Perm (Arc deg)) (A : Blocks deg)
    (T : ℕ) (v : V) (j : Fin (blockDegree A v)) : Arc deg :=
  if T%2=0 then input A v j else p (input A v j)

def picked (p : Equiv.Perm (Arc deg)) (A : Blocks deg)
    (T : ℕ) (i : Entry (blockDegree A)) :=
  polynomial p (input A i.1 i.2.1) T (output p A T i.1 i.2.2)

theorem at_roots (hp : Function.Involutive p) (ha : Active p A)
    (R : Coins (blockDegree A)) (v : V) (i j : Fin (blockDegree A v)) (T : ℕ) :
    aeval (mat (restricted (A:=A) R)) (picked p A T ⟨v,i,j⟩) =
      (⇑(R v))^[(T+1)/2] (basisVec i) j := by
  let t := T/2
  have he : oneRow v (basisVec ((subblock (A v)).e i)) = spread A v (basisVec i) := by
    rw [spread,(subblock (A v)).send]
  unfold picked input
  rw [eval_poly,he,output]
  unfold power
  by_cases h : T%2=0
  · rw [if_pos h, show (T+1)/2 = t by unfold t; omega,show T=2*t by unfold t; omega,
      spread_even hp ha]
    exact spread_entry A v _ j
  · rw [if_neg h, show (T+1)/2 = t+1 by unfold t; omega, show T=2*t+1 by unfold t; omega,
      steps,LinearIsometryEquiv.trans_apply,spread_even hp ha,single_turn,
      Function.iterate_succ_apply']
    change amplitude (spread A v _) (p.symm (p (input A v j))) = _
    rw [p.symm_apply_apply]
    exact spread_entry A v _ j

theorem picked_independent (hp : Function.Involutive p) (ha : Active p A) (ht : 0 < T) :
    AlgebraicIndependent ℚ (picked p A T) := by
  obtain ⟨x,hx⟩ := real_independent (Entry (blockDegree A))
  let X := fun v (i j : Fin (blockDegree A v)) => x ⟨v,i,j⟩
  choose R hR using fun v => coin_root (X v) (show 0 < (T+1)/2 by omega)
  apply AlgebraicIndependent.of_comp (aeval (mat (restricted (A:=A) R)))
  have eq : aeval (mat (restricted (A:=A) R)) ∘ picked p A T =
      mat (deg:=blockDegree A) (fun v => coin (X v)) := by
    funext ⟨v,i,j⟩
    rw [Function.comp_apply, at_roots hp ha, hR]
    rfl
  rw [eq]
  exact generic_coin (blockDegree A) hx

theorem chosen_independent (hp : Function.Involutive p) (ha : Active p A) (ht : 0 < T)
    {C : Coins deg} (hc : AlgebraicIndependent ℚ (mat C)) :
    AlgebraicIndependent ℚ (aeval (mat C) ∘ picked p A T) :=
  (picked_independent hp ha ht).map' (f:=aeval (mat C)) hc


variable {W : Type} [Fintype W] [DecidableEq W]
  {C : Coins deg} {a : Arc deg ↪ W} {ls : List (Round W)}

theorem parameter_lower [Nonempty W] (hp : Function.Involutive p) (hf : ∀ a, p a ≠ a)
    (ht : 0 < T) (hc : AlgebraicIndependent ℚ (mat C))
    (herr : ‖defect (arcsOn a) (run ls) (power p C T)‖ ≤ 0) :
    (∑ v, (deg v)^2) ≤ 32*Fintype.card W*ls.length := by
  obtain ⟨A,ha,cA⟩ := orient p hp hf
  obtain ⟨s,c,h⟩ := arc_bound herr
  have card : Fintype.card (Entry (blockDegree A)) ≤ s.card := by
    apply rank_bound (chosen_independent hp ha ht hc)
    rintro ⟨v,i,j⟩
    rw [Function.comp_apply,picked,input,eval_poly]
    have inc : IntermediateField.adjoin ℚ (↑s : Set ℂ) ≤
        IntermediateField.adjoin ℚ (insert Complex.I (s : Set ℂ)) := by
      exact IntermediateField.adjoin_le_iff.mpr fun z hz =>
        IntermediateField.subset_adjoin ℚ _ (Set.mem_insert_of_mem _ hz)
    exact inc (h v ((subblock (A v)).e i) (output p A T v j))
  have dm : dimBlocks A ≤ 8*Fintype.card W*ls.length := by
    simpa only [dimBlocks,Entry,Fintype.card_sigma,Fintype.card_prod,
      Fintype.card_fin,blockDegree,pow_two] using card.trans c
  exact cA.trans ((Nat.mul_le_mul_left 4 dm).trans_eq (by ring))

theorem cone_on_block (hp : Function.Involutive p) (ha : Active p A) (ht : 0 < T)
    (hc : AlgebraicIndependent ℚ (mat C))
    (herr : ‖defect (arcsOn a) (run ls) (power p C T)‖ ≤ 0) (v : V) :
    (A v).card ≤ 2^ls.length + 1 := by
  by_cases pos : 0 < (A v).card
  · let j : Fin (blockDegree A v) := ⟨0,pos⟩
    let b := output p A T v j
    let U := finalMatrix (power p C T)
    let y := EuclideanSpace.single b (1:ℂ)
    let z := U.symm y
    have nonzero (i : Fin (blockDegree A v)) :
        z (input A v i) ≠ 0 := by
      have nz := (chosen_independent hp ha ht hc).ne_zero ⟨v,i,j⟩
      rw [Function.comp_apply,picked,input,eval_poly] at nz
      let x := EuclideanSpace.single (input A v i) (1:ℂ)
      have val : U x b ≠ 0 := by
        change amplitude (power p C T ((flattenArcs deg).symm x)) b ≠ 0
        rw [show (flattenArcs deg).symm x = _ from
          PackGap.basis_row deg v ((subblock (A v)).e i)]
        exact nz
      intro hz
      have adj := U.inner_map_map (U.symm y) x
      rw [U.apply_symm_apply] at adj
      change ⟪EuclideanSpace.single b (1:ℂ),U x⟫_ℂ =
        ⟪z,EuclideanSpace.single (input A v i) (1:ℂ)⟫_ℂ at adj
      rw [EuclideanSpace.inner_single_left,EuclideanSpace.inner_single_right] at adj
      apply val
      simpa only [map_one,one_mul,hz,map_zero,zero_mul,mul_one] using adj
    obtain ⟨F,small,miss⟩ := arc_final_lower herr b
    have inj : Function.Injective (input A v) :=
      ((sourceEmbed deg v).injective.comp (subblock (A v)).e.injective)
    by_cases two : 2 ≤ Fᶜ.card
    · have sub (i : Fin (blockDegree A v)) : input A v i ∈ F := by
        by_contra hn
        have ne := pow_pos (norm_pos_iff.mpr (nonzero i)) 2
        have le := single_le_sum (f:=fun k => ‖z k‖^2) (fun _ _ => sq_nonneg _)
          (Finset.mem_compl.mpr hn)
        exact (not_lt_of_ge (le.trans (show ∑ k ∈ Fᶜ, ‖z k‖^2 ≤ 0 by
          simpa only [zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero] using miss two))) ne
      have c : (A v).card ≤ F.card := by
        have := card_le_card_of_injOn (s:=univ) (t:=F) (input A v)
          (fun i _ => sub i) inj.injOn
        simpa [blockDegree] using this
      exact (c.trans small).trans (Nat.le_succ _)
    rw [card_compl] at two
    have le : (A v).card ≤ Fintype.card (Arc deg) := by
      simpa [blockDegree] using Fintype.card_le_of_injective (input A v) inj
    omega
  simp [Nat.eq_zero_of_not_pos pos]


theorem vertex_cone (hp : Function.Involutive p) (hb : ∀ a, (p a).1 ≠ a.1)
    (ht : 0 < T) (hc : AlgebraicIndependent ℚ (mat C))
    (herr : ‖defect (arcsOn a) (run ls) (power p C T)‖ ≤ 0) (v : V) :
    deg v ≤ 2^ls.length + 1 := by
  let A : Blocks deg := fun w => if w = v then univ else ∅
  have act : Active p A := by
    intro x h h'
    have h₁ : x.1 = v := by
      by_contra hn
      simp [A,hn] at h
    have h₂ : (p x).1 = v := by
      by_contra hn
      simp [A,hn] at h'
    exact hb x (h₂.trans h₁.symm)
  simpa [A] using cone_on_block hp act ht hc herr v

theorem scalar {d S W D : ℕ} (h : d ≤ 2^D + 1) (hs : S ≤ 32*W*D) (ps : 0 < S) :
    PackGap.rate d S W ≤ 35*D := by
  have hw : 0 < W := Nat.pos_of_ne_zero (by intro eq;rw [eq,mul_zero,zero_mul] at hs;omega)
  have dp : 0 < D := Nat.pos_of_ne_zero (by intro eq;rw [eq,mul_zero] at hs;omega)
  have q : S / W ≤ 32*D := by
    apply Nat.le_of_mul_le_mul_right _ hw
    exact (Nat.div_mul_le_self _ _).trans (hs.trans_eq (by ring))
  have p : Nat.clog 2 (d+1) ≤ D+1 := by
    apply (Nat.le_pow_iff_clog_le (by decide : 1 < 2)).mp
    have hpow : 2 ≤ 2^D := by simpa using Nat.pow_le_pow_right (by decide : 0 < 2) dp
    rw [pow_succ]
    omega
  unfold PackGap.rate size
  omega

/-- A single choice of static coins witnesses a lower bound simultaneously at every
positive horizon, all data embeddings, all workspace budgets and all edge reversals. -/
theorem persistent (deg : V → ℕ) (u : V) (hu : 0 < deg u) :
    ∃ C : Coins deg, ∀ T : ℕ, 0 < T →
      ∀ p : Equiv.Perm (Arc deg), Function.Involutive p → (∀ a, (p a).1 ≠ a.1) →
      ∀ (W : Type) [Fintype W] [DecidableEq W] (a : Arc deg ↪ W) (ls : List (Round W)),
      ‖defect (arcsOn a) (run ls) (steps (fun _ => step (shift p) C) T)‖ ≤ 0 →
      (∑v, (deg v)^2) ≤ 32*Fintype.card W*ls.length ∧
      (∀ v, deg v ≤ 2^ls.length + 1) ∧
      PackGap.rate (univ.sup deg) (∑v, (deg v)^2) (Fintype.card W) ≤ 35*ls.length := by
  obtain ⟨x,hx⟩ := real_independent (Entry deg)
  have hc := generic_coin deg hx
  refine ⟨fun v => coin (fun i j => x ⟨v,i,j⟩),?_⟩
  intro T ht p hp hb W _ _ a ls herr
  haveI : Nonempty W := ⟨a ⟨u,⟨0,hu⟩⟩⟩
  have c := parameter_lower hp (fun i e => hb i (congrArg Sigma.fst e)) ht hc herr
  have g := vertex_cone hp hb ht hc herr
  have hpos : 0 < ∑v, (deg v)^2 :=
    (pow_pos hu 2).trans_le (single_le_sum (f:=fun i => (deg i)^2) (fun _ _ => Nat.zero_le _) (mem_univ u))
  exact ⟨c,g,scalar (Finset.sup_le fun v _ => g v) c hpos⟩

#print axioms persistent

end Walks.Persistent

