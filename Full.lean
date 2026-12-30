import WalkReview.ShiftSupport

/-! The full-register selective phase. A Pauli X on a data wire takes
each one-excitation vector to the orthogonal sum of the vacuum and
two-excitation sectors. The ideal phase fixes that vector. A shallow
implementation forces the missed mass of the axis to be small, by
testing a matrix element of the pulled-back X observable. -/
noncomputable section
namespace Walks.Full
open Walks.Cone Walks.Compile Finset
open scoped InnerProductSpace ComplexConjugate BigOperators
variable {W I : Type} [Fintype W] [DecidableEq W] [Fintype I] [DecidableEq I]

/-- Every qubit outside the embedding is in state zero. There is no
restriction on the Hamming weight on data qubits. -/
def Clean (a : I ↪ W) (v : Q W) : Prop :=
  ∀ (b : Bits W) (w : W), w ∉ Set.range a → b w = true → v b = 0

def sign (s v : Q W) : Q W := v - (2 * ⟪s,v⟫_ℂ) • s

omit [Fintype W] in
lemma different (k i l : W) : Cone.flip k (singleBit i) ≠ singleBit l := by
  intro h
  by_cases hk : k = i
  · subst k
    have e := congrFun h l
    rw [show Cone.flip i (singleBit i) = zeroBits from twice i zeroBits] at e
    have he := (bit l l).mpr rfl
    rw [he] at e
    exact Bool.false_ne_true e
  · have hi : i = l := by
      apply (bit l i).mp
      rw [← h]
      simp [Cone.flip,Ne.symm hk]
    subst l
    have e := congrFun h k
    simp [singleBit,Cone.flip,zeroBits,hk] at e

lemma xnorm (i : W) (v : Q W) : ‖X i v‖ = ‖v‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  congr 1
  exact Fintype.sum_equiv (Equiv.ofBijective _ (Function.Involutive.bijective (twice i)))
    _ _ (fun x => rfl)

lemma xx (i : W) (v : Q W) : X i (X i v) = v := by
  apply PiLp.ext
  intro b
  exact congrArg (fun t => v t) (Cone.twice i b)

variable (a : I ↪ W) (s x : EuclideanSpace ℂ I)

omit [DecidableEq I] in
lemma mode_clean : Clean a (modeCode a x) := by
  intro b w hw hb
  have h : ⟪EuclideanSpace.single b (1:ℂ),modeCode a x⟫_ℂ = 0 := by
    rw [modeCode_apply,inner_sum]
    apply Finset.sum_eq_zero
    intro i _
    have ne : b ≠ singleBit (a i) := by
      intro e
      rw [e] at hb
      exact hw ⟨i,((bit (a i) w).mp hb).symm⟩
    simp [inner_smul_right,ket,EuclideanSpace.inner_single_left,EuclideanSpace.single_apply,ne]
  simpa [EuclideanSpace.inner_single_left] using h

omit [DecidableEq I] in
lemma x_clean (j : I) : Clean a (X (a j) (modeCode a x)) := by
  intro b w hw hb
  apply mode_clean a x (Cone.flip (a j) b) w hw
  have ne : w ≠ a j := fun e => hw ⟨j,e.symm⟩
  simp [Cone.flip,ne,hb]

omit [DecidableEq I] in
lemma x_fixed (k : W) : sign (modeCode a s) (X k (modeCode a x)) = X k (modeCode a x) := by
  have h : ⟪modeCode a s,X k (modeCode a x)⟫_ℂ = 0 := by
    rw [modeCode_apply,modeCode_apply,map_sum,sum_inner]
    apply Finset.sum_eq_zero
    intro i _
    rw [inner_sum]
    apply Finset.sum_eq_zero
    intro j _
    rw [map_smul,inner_smul_left,inner_smul_right]
    simp [ket,EuclideanSpace.inner_single_left,X_ap,EuclideanSpace.single_apply,
      different k (a i) (a j)]
  simp [sign,h]

/-- Uniform error on the entire data register, including leakage. -/
def Accurate (V : Uni W) (ε : ℝ) : Prop :=
  ∀ v, Clean a v → ‖V v - sign (modeCode a s) v‖ ≤ ε * ‖v‖

variable {a s} {ε : ℝ} {V : Uni W}

omit [DecidableEq I] in
/-- Compare the matrix element of the backward observable to the
corresponding ideal value. Two uses of the error bound suffice. -/
lemma compare (h : Accurate a s V ε) (j : I) :
    ‖⟪modeCode a x, (back V (X (a j)) * X (a j)) (modeCode a x)⟫_ℂ -
      ⟪sign (modeCode a s) (modeCode a x),modeCode a x⟫_ℂ‖ ≤ 2 * ε * ‖x‖^2 := by
  let k := a j
  let u := modeCode a x
  let y := sign (modeCode a s) u
  let z := X k (V (X k u))
  have hu : ‖u‖ = ‖x‖ := (modeCode a).norm_map _
  have hx : ‖V u - y‖ ≤ ε * ‖x‖ := (h u (mode_clean a x)).trans_eq (by rw [hu])
  have hz : ‖z-u‖ ≤ ε * ‖x‖ := by
    have he := h _ (x_clean a x j)
    rw [x_fixed,xnorm,(modeCode a).norm_map] at he
    have e : z-u = X k (V (X k u)-X k u) := by simp only [map_sub,xx,z]
    rw [e,xnorm]
    exact he
  have part : ⟪u,(back V (X k) * X k) u⟫_ℂ = ⟪V u,z⟫_ℂ := by
    rw [Module.End.mul_apply,back_ap,V.inner_map_eq_flip]
  change ‖⟪u,(back V (X k) * X k) u⟫_ℂ - ⟪y,u⟫_ℂ‖ ≤ _
  rw [part,show ⟪V u,z⟫_ℂ - ⟪y,u⟫_ℂ =
    ⟪V u,z-u⟫_ℂ + ⟪V u-y,u⟫_ℂ by rw [inner_sub_right,inner_sub_left];ring]
  refine (norm_add_le _ _).trans ((add_le_add (norm_inner_le_norm _ _)
    (norm_inner_le_norm _ _)).trans ?_)
  rw [V.norm_map,hu]
  nlinarith [mul_le_mul_of_nonneg_left hz (norm_nonneg x),
    mul_le_mul_of_nonneg_right hx (norm_nonneg x)]

omit [DecidableEq I] in
lemma sign_inner :
    ⟪sign (modeCode a s) (modeCode a x),modeCode a x⟫_ℂ =
      (↑(‖x‖^2) : ℂ) - 2 * (↑(‖⟪s,x⟫_ℂ‖^2) : ℂ) := by
  rw [sign,inner_sub_left,inner_smul_left]
  simp only [(modeCode a).inner_map_map]
  rw [inner_self_eq_norm_sq_to_K]
  have aux (z : ℂ) : conj (2*z)*z = 2*(↑(‖z‖^2) : ℂ) := by
    rw [map_mul,map_ofNat,mul_assoc,← Complex.normSq_eq_conj_mul_self,Complex.normSq_eq_norm_sq]
  rw [aux, Complex.ofReal_pow ‖x‖]
  rfl

/-- In the input cone the estimate is scalar on all missed port vectors.
A nonzero perpendicular vector supplies its calibration. -/
theorem missed (h : Accurate a s V ε) (he : 0 ≤ ε) (j : I) (T : Finset W)
    (hj : a j ∈ T) (hl : Local T (back V (X (a j)))) :
    let F := univ.filter (fun i => a i ∈ T)
    2 ≤ Fᶜ.card → ∑ i ∈ Fᶜ, ‖s i‖^2 ≤ 2*ε := by
  let F := univ.filter (fun i => a i ∈ T)
  let A := back V (X (a j)) * X (a j)
  let r := ((A vac) zeroBits).re
  have ha : Local T A := .mul hl (.x hj)
  have scalar (x : EuclideanSpace ℂ I) (hx : ∀ i ∈ F, x i = 0) :
      |‖x‖^2 * r - (‖x‖^2 - 2*‖⟪s,x⟫_ℂ‖^2)| ≤ 2 * ε * ‖x‖^2 := by
    have e := compare x h j
    rw [sign_inner,mode_code_expect ha a x
      (fun i hi => hx i (mem_filter.mpr ⟨mem_univ _,hi⟩))] at e
    have q := (Complex.abs_re_le_norm _).trans e
    simp only [Complex.sub_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
      zero_mul,sub_zero,mul_zero] at q
    simpa [r] using q
  intro _ hc
  obtain ⟨y,hy,hyF,hys⟩ := outside_kernel s F hc
  have lo : 1-2*ε ≤ r := by
    have t := (abs_le.mp (scalar y hyF)).1
    rw [hys,norm_zero] at t
    apply (mul_le_mul_right (show 0 < ‖y‖^2 by positivity)).mp
    nlinarith
  have hp : 0 ≤ 2*ε := by positivity
  have hm := missed_energy s F (Real.sqrt (2*ε)) (by
    intro x hx
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    rw [mul_pow,Real.sq_sqrt hp]
    have up := (abs_le.mp (scalar x hx)).2
    nlinarith [mul_le_mul_of_nonneg_left lo (sq_nonneg ‖x‖)])
  rwa [Real.sq_sqrt hp] at hm

/-- Full-register reflection lower bound. The implementation error is
uniform over all inputs with zero ancillary wires. The target is a
reflection on this full data register, including all excitation sectors.
The cone argument works at every nonnegative tolerance. -/
theorem lower [Nonempty I] (a : I ↪ W) (s : EuclideanSpace ℂ I)
    (hs : ‖s‖ = 1) (τ : ℝ) (ht : ∀ i, ‖s i‖^2 ≤ τ)
    (ls : List (Round W)) (he : 0 ≤ ε) (h : Accurate a s (run ls) ε) :
    min (↑(Fintype.card I - 1 : ℕ) : ℝ) ((1-2*ε)/τ) ≤ (2:ℝ)^ls.length := by
  obtain ⟨j⟩ := ‹Nonempty I›
  obtain ⟨T,sub,cap,loc⟩ := cone_with_wire ls {a j} (Local.x (mem_singleton_self _))
  let F := univ.filter (fun i => a i ∈ T)
  have hf : F.card ≤ 2^ls.length := by
    have hc : F.card ≤ T.card :=
      card_le_card_of_injOn a (fun i hi => (mem_filter.mp hi).2) a.injective.injOn
    exact hc.trans (by simpa using cap)
  by_cases hc : 2 ≤ Fᶜ.card
  · have hm : ∑ i ∈ Fᶜ, ‖s i‖^2 ≤ 2*ε :=
      missed h he j T (sub (mem_singleton_self _)) loc hc
    have total : ∑ i, ‖s i‖^2 = 1 := by rw [← PiLp.norm_sq_eq_of_L2,hs,one_pow]
    have count (S : Finset I) : ∑ i ∈ S, ‖s i‖^2 ≤ (S.card:ℝ)*τ :=
      (Finset.sum_le_sum (s:=S) (fun i _ => ht i)).trans_eq (by simp)
    have hτ : 0 < τ := by
      by_contra! hτ
      have q := (count univ).trans (mul_nonpos_of_nonneg_of_nonpos (by positivity) hτ)
      linarith
    have hcard : (F.card:ℝ) ≤ (2:ℝ)^ls.length := by exact_mod_cast hf
    apply min_le_of_right_le
    apply (div_le_iff₀ hτ).mpr
    rw [← Finset.sum_add_sum_compl F] at total
    linarith [count F,mul_le_mul_of_nonneg_right hcard hτ.le]
  · have hsize : Fintype.card I - 1 ≤ 2^ls.length := by
      rw [Finset.card_compl] at hc
      omega
    apply min_le_of_left_le
    exact_mod_cast hsize

end Walks.Full
end
#print axioms Walks.Full.lower
