import Walks.Exact

/-! Equal-mass intervals, including a greedy permutation for a general weight
distribution. Prefixes use zero-based ports and a cut b separates ports b-1,b. -/
noncomputable section
namespace Walks.Balance
open Walks.Exact ComplexConjugate
variable {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]

def pref (p : ℕ → ℝ) (n : ℕ) := ∑ i ∈ Finset.range n, p i
@[simp] theorem pref_zero (p : ℕ → ℝ) : pref p 0 = 0 := by simp [pref]
theorem pref_succ (p : ℕ → ℝ) (n : ℕ) : pref p (n+1) = pref p n + p n :=
  Finset.sum_range_succ _ _

omit [Fintype I] in
/-- At offset δ the remaining deviations sum to -δ, so one can pick the
next weight on the opposite side of the mean. -/
theorem greedy (w : I → ℝ) {μ C : ℝ} (hμ : 0 ≤ μ) (hc : μ ≤ C)
    (hw : ∀ i, 0 ≤ w i ∧ w i ≤ C) (S : Finset I) (δ : ℝ) (hδ : |δ| ≤ C)
    (ht : δ + ∑ i ∈ S, (w i - μ) = 0) :
    ∃ σ : ℕ → I, (∀ i < S.card, σ i ∈ S) ∧
      (∀ i < S.card, ∀ j < S.card, σ i = σ j → i=j) ∧
      (∀ j ≤ S.card, |δ + pref (w ∘ σ) j - j*μ| ≤ C) ∧
      δ + pref (w ∘ σ) S.card = S.card*μ := by
  induction S using Finset.strongInductionOn generalizing δ with
  | _ S ih =>
    by_cases empty : S = ∅
    · subst S
      simp at ht
      subst δ
      refine ⟨fun _ => Classical.arbitrary I,?_,?_,?_,?_⟩ <;> simp [hμ.trans hc]
    have hn := Finset.nonempty_iff_ne_empty.mpr empty
    have pick : ∃ x ∈ S, |δ + (w x - μ)| ≤ C := by
      rw [abs_le] at hδ
      by_cases pos : 0 ≤ δ
      · have : ∃ x ∈ S, w x ≤ μ := by
          by_contra! h
          have a := Finset.sum_lt_sum_of_nonempty (f := fun _ => (0:ℝ))
            (g := fun i => w i - μ) hn (fun i hi => sub_pos.mpr (h i hi))
          simp only [Finset.sum_const_zero] at a
          linarith
        obtain ⟨x,hx,xm⟩ := this
        exact ⟨x,hx,abs_le.mpr ⟨by linarith [(hw x).1],by linarith⟩⟩
      · have : ∃ x ∈ S, μ ≤ w x := by
          by_contra! h
          have a := Finset.sum_lt_sum_of_nonempty (f := fun i => w i - μ)
            (g := fun _ => (0:ℝ)) hn (fun i hi => sub_neg.mpr (h i hi))
          simp only [Finset.sum_const_zero] at a
          linarith
        obtain ⟨x,hx,xm⟩ := this
        exact ⟨x,hx,abs_le.mpr ⟨by linarith,by linarith [(hw x).2]⟩⟩
    obtain ⟨x,hx,hxδ⟩ := pick
    have ht' : δ + (w x - μ) + ∑ i ∈ S.erase x, (w i - μ) = 0 := by
      rw [← Finset.add_sum_erase S _ hx] at ht
      linarith
    obtain ⟨τ,mem,inj,bnd,total⟩ := ih _ (Finset.erase_ssubset hx) _ hxδ ht'
    let σ : ℕ → I := fun n => Nat.casesOn n x τ
    have eq (n : ℕ) : pref (w ∘ σ) (n+1) = pref (w ∘ τ) n + w x :=
      Finset.sum_range_succ' (w ∘ σ) n
    have es := Finset.card_erase_add_one hx
    refine ⟨σ,?_,?_,?_,?_⟩
    · rintro (_|i) hi
      · exact hx
      · exact (Finset.mem_erase.mp (mem i (by omega))).2
    · rintro (_|i) hi (_|j) hj h
      · rfl
      · exact False.elim ((Finset.mem_erase.mp (mem j (by omega))).1 h.symm)
      · exact False.elim ((Finset.mem_erase.mp (mem i (by omega))).1 h)
      · exact congrArg Nat.succ (inj i (by omega) j (by omega) h)
    · rintro (_|j) hj
      · simpa using hδ
      · rw [eq, Nat.cast_add,Nat.cast_one]
        convert bnd j (by omega) using 2
        ring
    · rw [← es,eq,Nat.cast_add,Nat.cast_one]
      linarith

structure Cuts (p : ℕ → ℝ) (d r : ℕ) (μ C τ : ℝ) (b : ℕ → ℕ) : Prop where
  low : b 0 = 0
  high : b r = d
  size : ∀ j ≤ r, b j ≤ d
  prefix_error : ∀ i ≤ d, |pref p i - i*μ| ≤ C
  μpos : 0 < μ
  Cpos : 0 < C
  ratio : 4*C ≤ τ
  cap : ∀ i, 0 ≤ p i ∧ p i ≤ C
  hits : ∀ j ≤ r, j*τ ≤ pref p (b j)
  before : ∀ j < r, ∀ i < b j, pref p i < j*τ
  total : pref p d = r*τ

theorem cuts_exist {p : ℕ → ℝ} {d r : ℕ} {μ C τ : ℝ}
    (hr : 0 < r) (hμ : 0 < μ) (hc : 0 < C) (ratio : 4*C ≤ τ)
    (hw : ∀ i, 0 ≤ p i ∧ p i ≤ C)
    (hpre : ∀ i ≤ d, |pref p i - i*μ| ≤ C)
    (ht : pref p d = r*τ) : ∃ b, Cuts p d r μ C τ b := by
  have hex (j : ℕ) (hj : j < r) : ∃ i : ℕ, i ≤ d ∧ j*τ ≤ pref p i := by
    refine ⟨d, le_rfl, ?_⟩
    rw [ht]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hj.le) (by linarith)
  let b := fun j => if hj : j < r then Nat.find (hex j hj) else d
  refine ⟨b,?_,?_,?_,hpre,hμ,hc,ratio,hw,?_,?_,ht⟩
  · simp only [b,dif_pos hr]
    exact Nat.eq_zero_of_le_zero (Nat.find_min' (hex 0 hr) (m:=0) (by simp))
  · simp [b]
  · intro j hj
    by_cases h : j < r
    · simpa [b,h] using (Nat.find_spec (hex j h)).1
    · simp [b,h]
  · intro j hj
    rcases hj.eq_or_lt with rfl|h
    · simp [b,ht]
    · simpa [b,h] using (Nat.find_spec (hex j h)).2
  · intro j hj i hi
    simp only [b,dif_pos hj] at hi
    exact lt_of_not_ge (fun h => Nat.find_min (hex j hj) hi
      ⟨hi.le.trans (Nat.find_spec (hex j hj)).1,h⟩)

namespace Cuts
variable {p : ℕ → ℝ} {d r : ℕ} {μ C τ : ℝ} {b : ℕ → ℕ}
    (H : Cuts p d r μ C τ b)
include H

theorem pos {j : ℕ} (hj : 0 < j) (jr : j ≤ r) : 0 < b j := by
  by_contra! h
  have a := H.hits j jr
  rw [Nat.eq_zero_of_le_zero h,pref_zero] at a
  exact (not_lt.mpr a) (mul_pos (by exact_mod_cast hj) (by linarith [H.Cpos,H.ratio]))

theorem overshoot {j : ℕ} (hj : j < r) :
    pref p (b j) < j*τ + C := by
  by_cases z : j=0
  · subst j; simpa [H.low] using H.Cpos
  have hz := H.pos (Nat.pos_of_ne_zero z) hj.le
  have a := H.before j hj (b j-1) (by omega)
  have e := pref_succ p (b j-1)
  rw [Nat.sub_add_cancel hz] at e
  linarith [(H.cap (b j-1)).2]

theorem cut_est {j : ℕ} (hj : j ≤ r) :
    j*τ-C ≤ (b j:ℝ)*μ ∧ (b j:ℝ)*μ ≤ j*τ+2*C := by
  have h1 := abs_le.mp (H.prefix_error _ (H.size _ hj))
  have h2 := H.hits _ hj
  have h3 : pref p (b j) ≤ j*τ+C := by
    rcases hj.eq_or_lt with rfl|h
    · rw [H.high,H.total]; linarith [H.Cpos]
    · exact (H.overshoot h).le
  constructor <;> linarith

theorem separated {i j : ℕ} (hij : i < j) (jr : j ≤ r) : b i+2 ≤ b j := by
  have hi := H.overshoot (hij.trans_le jr)
  have hj := H.hits j jr
  have hp := H.Cpos
  have hv := H.ratio
  have ht : (i+1:ℝ)*τ ≤ j*τ :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hij) (by linarith)
  have g : (b i:ℝ)*μ < (b j:ℝ)*μ := by
    linarith [(H.cut_est (hij.le.trans jr)).2,(H.cut_est jr).1]
  have lt : b i < b j := by
    exact_mod_cast (lt_of_mul_lt_mul_right g H.μpos.le)
  by_contra! h
  rw [show b j = b i+1 by omega, pref_succ] at hj
  linarith [(H.cap (b i)).2]

theorem length {i : ℕ} (hi : i < r) : ((b (i+1)-b i : ℕ):ℝ)*μ ≤ 2*τ := by
  have hg : b i+2 ≤ b (i+1) := H.separated (Nat.lt_succ_self i) hi
  have hc := (H.cut_est (show i+1 ≤ r from hi)).2
  rw [Nat.cast_add,Nat.cast_one] at hc
  rw [Nat.cast_sub (by omega)]
  linarith [(H.cut_est hi.le).1,H.ratio,H.Cpos]


theorem unique {i j : ℕ} (hi : i ≤ r) (hj : j ≤ r) (eq : b i = b j) : i=j := by
  rcases lt_trichotomy i j with h|h|h
  · have := H.separated h hj; omega
  · exact h
  · have := H.separated h hi; omega

end Cuts

variable {p : ℕ → ℝ} {d r : ℕ} {μ C τ : ℝ} {b : ℕ → ℕ}
def Interior (b : ℕ → ℕ) (r k : ℕ) : Prop :=
  ∃ j, 0 < j ∧ j < r ∧ b j = k

/-- Weight transferred from k-1 to k, zero away from interior cuts. -/
def flux (p : ℕ → ℝ) (r : ℕ) (τ : ℝ) (b : ℕ → ℕ) (k : ℕ) : ℝ := by
  classical
  exact if h : Interior b r k then pref p k - h.choose * τ else 0

def adjusted (p : ℕ → ℝ) (r : ℕ) (τ : ℝ) (b : ℕ → ℕ) (k : ℕ) : ℝ :=
  p k - (flux p r τ b (k+1) - flux p r τ b k)

namespace Cuts
variable (H : Cuts p d r μ C τ b)
include H

theorem at_cut {j : ℕ} (hj : j ≤ r) :
    flux p r τ b (b j) = pref p (b j) - j*τ := by
  unfold flux
  split
  · next h =>
      obtain ⟨_,hr,he⟩ := h.choose_spec
      rw [H.unique hr.le hj he]
  · next h =>
      by_cases z : j=0
      · subst j; simp [H.low]
      have e : j = r := by
        by_contra hne
        exact h ⟨j,by omega,by omega,rfl⟩
      rw [e,H.high,H.total,sub_self]

theorem flux_zero : flux p r τ b 0 = 0 := by
  have e := H.at_cut (j:=0) (Nat.zero_le _)
  simpa [H.low] using e

theorem flux_nonneg (k : ℕ) : 0 ≤ flux p r τ b k := by
  by_cases h : Interior b r k
  · obtain ⟨j,_,hj,rfl⟩ := h
    rw [H.at_cut hj.le]
    exact sub_nonneg.mpr (H.hits _ hj.le)
  · simp [flux,h]

theorem flux_le (k : ℕ) : flux p r τ b (k+1) ≤ p k := by
  by_cases h : Interior b r (k+1)
  · obtain ⟨j,_,hj,hb⟩ := h
    have e := H.at_cut hj.le
    rw [hb,pref_succ] at e
    have hlt : k < b j := by omega
    linarith [H.before j hj k hlt]
  · simpa [flux,h] using (H.cap k).1

theorem adj_nonneg (k : ℕ) : 0 ≤ adjusted p r τ b k := by
  unfold adjusted
  linarith [H.flux_nonneg k,H.flux_le k]

theorem uniform_prefix {j : ℕ} (hj : j ≤ r) :
    pref (adjusted p r τ b) (b j) = j*τ := by
  change (∑ k ∈ Finset.range (b j), (p k - (flux p r τ b (k+1) - flux p r τ b k))) = _
  rw [Finset.sum_sub_distrib,Finset.sum_range_sub,H.flux_zero,H.at_cut hj]
  unfold pref
  ring

theorem interval_weight {i : ℕ} (hi : i < r) :
    ∑ k ∈ Finset.Ico (b i) (b (i+1)), adjusted p r τ b k = τ := by
  have hg : b i+2 ≤ b (i+1) := H.separated (Nat.lt_succ_self i) hi
  rw [Finset.sum_Ico_eq_sub _ (by omega)]
  change pref _ (b (i+1)) - pref _ (b i) = _
  rw [H.uniform_prefix hi,H.uniform_prefix hi.le,Nat.cast_succ]
  ring

theorem separated_start {i j : ℕ} (hi : Interior b r (i+1)) (hj : Interior b r (j+1))
    (lt : i < j) : i+2 ≤ j := by
  obtain ⟨m,_,hm,em⟩ := hi
  obtain ⟨n,_,hn,en⟩ := hj
  rcases lt_trichotomy m n with h|h|h
  · have := H.separated h hn.le; omega
  · subst n; omega
  · have := H.separated h hm.le; omega

theorem transfer {i : ℕ} (hi : Interior b r (i+1)) :
    adjusted p r τ b i = p i - flux p r τ b (i+1) ∧
    adjusted p r τ b (i+1) = p (i+1) + flux p r τ b (i+1) := by
  have hleft : flux p r τ b i = 0 := by
    cases i with
    | zero => exact H.flux_zero
    | succ i =>
      have hn : ¬Interior b r (i+1) := by
        intro h
        have := H.separated_start (i:=i) (j:=i+1) h hi (by omega)
        omega
      simp [flux,hn]
  have hright : ¬Interior b r (i+1+1) := by
    intro h
    have := H.separated_start hi h (by omega)
    omega
  have hz : flux p r τ b (i+1+1) = 0 := by simp [flux,hright]
  unfold adjusted
  rw [hz,hleft]
  constructor <;> ring

end Cuts

/-- An ordering of d actual labels with controlled weights, and the complete
cut conditions for Lemma 4. -/
theorem plan (w : I → ℝ) (hw : ∀ i, 0 ≤ w i) (ht : ∑ i, w i = 1)
    (κ : ℝ) (hk : 1 ≤ κ) (bound : ∀ i, Fintype.card I * w i ≤ κ)
    (r : ℕ) (hr : 0 < r) (hcap : 4*r*κ ≤ Fintype.card I) :
    ∃ (σ : ℕ → I) (b : ℕ → ℕ),
      (∀ i < Fintype.card I, ∀ j < Fintype.card I, σ i = σ j → i=j) ∧
      Cuts (w ∘ σ) (Fintype.card I) r (1/Fintype.card I) (κ/Fintype.card I) (1/r) b := by
  let d := Fintype.card I
  have hd : (0:ℝ) < d := by exact_mod_cast Fintype.card_pos
  have hm : (0:ℝ) < 1 / d := by positivity
  have hc : (1:ℝ) / d ≤ κ / d := div_le_div_of_nonneg_right hk hd.le
  have hp : (0:ℝ) < κ / d := hm.trans_le hc
  have hW (i : I) : 0 ≤ w i ∧ w i ≤ κ / d :=
    ⟨hw i,(le_div_iff₀ hd).mpr (by rw [mul_comm]; exact bound i)⟩
  have htot : (0:ℝ) + ∑ i, (w i - 1 / (d:ℝ)) = 0 := by
    rw [Finset.sum_sub_distrib,ht,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    change 0 + (1 - (d:ℝ) * (1/d)) = 0
    field_simp
  obtain ⟨σ,_,inj,hδ,he⟩ := greedy w hm.le hc hW Finset.univ 0
    (by simpa using hp.le) htot
  rw [Finset.card_univ,zero_add] at he
  rw [Finset.card_univ] at inj hδ
  have ht' : pref (w ∘ σ) d = r*(1/(r:ℝ)) := by
    rw [he]
    change (d:ℝ) * (1/d) = _
    field_simp
  have ratio : 4*(κ/(d:ℝ)) ≤ 1/(r:ℝ) := by
    have hr' : (0:ℝ) < r := by positivity
    rw [← mul_div_assoc,div_le_div_iff₀ hd hr',one_mul]
    convert hcap using 1
    ring
  obtain ⟨b,hb⟩ := cuts_exist hr hm hp ratio (fun i => hW (σ i))
    (by simpa using hδ) ht'
  exact ⟨σ,b,inj,hb⟩


/-- Any transfer of squared mass that conserves the total is one SU(2)
gate. Reduce a pair to its norm and undo the reduction of the target pair. -/
theorem transfer_gate (x y u v : ℂ) (h : ‖x‖^2 + ‖y‖^2 = ‖u‖^2 + ‖v‖^2) :
    ∃ a b, normed a b ∧ a*x+b*y=u ∧ -conj b*x+conj a*y=v := by
  obtain ⟨a,b,ha,hx,hx'⟩ := rotation_exists x y
  obtain ⟨c,e,hc,hy,hy'⟩ := rotation_exists u v
  rw [h,← hy'] at hx'
  refine ⟨conj c * a + e * conj b, conj c * b - e * conj a,?_,?_,?_⟩
  · have eq : conj (conj c * a + e * conj b) * (conj c * a + e * conj b) +
              conj (conj c * b - e * conj a) * (conj c * b - e * conj a)
              = (conj a*a + conj b*b) * (conj c*c + conj e*e) := by
      simp only [map_add,map_sub,map_mul,starRingEnd_self_apply]
      ring
    unfold normed at *
    rw [eq,ha,hc,mul_one]
  · unfold normed at hc
    linear_combination (conj c)*hx' - e*hx + e*hy + u*hc
  · simp only [map_add,map_sub,map_mul,starRingEnd_self_apply]
    unfold normed at hc
    linear_combination (conj e)*hx' + c*hx - c*hy + v*hc

omit [Nonempty I] in
/-- Pack disjoint, adjacent pairs in the auxiliary ordering into one physical
matching, leaving every site outside their union untouched. -/
theorem pack (σ : ℕ → I) (inj : ∀ i < d, ∀ j < d, σ i = σ j → i=j)
    (s : Vec I) (a c : ℕ → ℂ) (T : Finset ℕ)
    (bd : ∀ k ∈ T, k+1 < d)
    (apart : ∀ i ∈ T, ∀ j ∈ T, i < j → i+2 ≤ j)
    (ok : ∀ i ∈ T, normed (a i) (c i)) :
    ∃ F G, Matching I (T.image σ ∪ T.image (fun i => σ (i+1))) T.card F G ∧
    ∀ i ∈ T, F s (σ i) = a i * s (σ i) + c i * s (σ (i+1)) ∧
      F s (σ (i+1)) = -conj (c i) * s (σ i) + conj (a i)*s (σ (i+1)) := by
  induction T using Finset.induction_on with
  | empty => exact ⟨id,id,by simpa using Matching.empty (I:=I) ∅,by simp⟩
  | @insert k T hn ih =>
    have hk : k+1 < d := bd k (by simp)
    have hne : σ k ≠ σ (k+1) := fun h => (Nat.ne_of_lt (Nat.lt_succ_self k))
      (inj k (by omega) _ hk h)
    have he (i : ℕ) (hi : i ∈ T) : i+2 ≤ k ∨ k+2 ≤ i := by
      rcases lt_trichotomy i k with h|h|h
      · exact .inl (apart i (by simp [hi]) k (by simp) h)
      · exact False.elim (hn (h ▸ hi))
      · exact .inr (apart k (by simp) i (by simp [hi]) h)
    have hl (i : ℕ) (hi : i ∈ T) : i+1 < d := bd i (by simp [hi])
    let R := T.image σ ∪ T.image (fun i => σ (i+1))
    have no (n : ℕ) (h : n=k ∨ n=k+1) : σ n ∉ R := by
      intro hx
      rcases Finset.mem_union.mp hx with h'|h'
      · obtain ⟨i,hi,eq⟩ := Finset.mem_image.mp h'
        have := he i hi
        have := hl i hi
        have := inj i (by omega) n (by omega) eq
        omega
      · obtain ⟨i,hi,eq⟩ := Finset.mem_image.mp h'
        have := he i hi
        have := inj (i+1) (hl i hi) n (by omega) eq
        omega
    obtain ⟨F,G,m,good⟩ := ih hl
      (fun i hi j hj => apart i (by simp [hi]) j (by simp [hj]))
      (fun i hi => ok i (by simp [hi]))
    rw [Finset.card_insert_of_not_mem hn]
    refine ⟨_,_,Matching.pair hne (by simp) (by simp) ?_ (no k (.inl rfl))
      (no (k+1) (.inr rfl)) (ok k (by simp)) m,?_⟩
    · exact Finset.union_subset_union
        (Finset.image_mono _ (Finset.subset_insert _ _))
        (Finset.image_mono _ (Finset.subset_insert _ _))
    · intro i hi
      rcases Finset.mem_insert.mp hi with rfl|hi
      · simp [rot,hne.symm,m.fixes s (no i (.inl rfl)),m.fixes s (no (i+1) (.inr rfl))]
      · have hx : σ i ∈ R := Finset.mem_union_left _ (Finset.mem_image_of_mem _ hi)
        have hy : σ (i+1) ∈ R :=
          Finset.mem_union_right _ (Finset.mem_image_of_mem (fun j => σ (j+1)) hi)
        have n₀ := no k (.inl rfl)
        have n₁ := no (k+1) (.inr rfl)
        simp only [Function.comp_apply,rot_off (ne_of_mem_of_not_mem hx n₀)
          (ne_of_mem_of_not_mem hx n₁),rot_off (ne_of_mem_of_not_mem hy n₀)
          (ne_of_mem_of_not_mem hy n₁)]
        exact good i hi


omit [Nonempty I] in
theorem correct_layer (σ : ℕ → I) (inj : ∀ i < d, ∀ j < d, σ i = σ j → i=j)
    (s : Vec I) (H : Cuts (fun i => ‖s (σ i)‖^2) d r μ C τ b) :
    ∃ (S : Finset I) (n : ℕ) (F G : Transform I), Matching I S n F G ∧ n ≤ d ∧
    ∀ i < d, ‖F s (σ i)‖^2 = adjusted (fun k => ‖s (σ k)‖^2) r τ b i := by
  classical
  let w := fun i => ‖s (σ i)‖^2
  let T := (Finset.range d).filter (fun i => Interior b r (i+1))
  let v : ℕ → ℂ := fun i => Real.sqrt (adjusted w r τ b i)
  have vn (k : ℕ) : ‖v k‖^2 = adjusted w r τ b k := by
    simp [v,Complex.norm_real,Real.norm_eq_abs,sq_abs,Real.sq_sqrt (H.adj_nonneg k),w]
  have hi (i : ℕ) (h : i ∈ T) : Interior b r (i+1) := (Finset.mem_filter.mp h).2
  have bd (i : ℕ) (h : i ∈ T) : i+1 < d := by
    obtain ⟨j,_,hj,hb⟩ := hi i h
    have := H.separated hj le_rfl
    rw [hb,H.high] at this
    omega
  have pair (i : ℕ) : ∃ a c : ℂ, normed a c ∧ (i ∈ T →
      a*s (σ i)+c*s (σ (i+1)) = v i ∧
      -conj c*s (σ i) + conj a*s (σ (i+1)) = v (i+1)) := by
    by_cases h : i ∈ T
    · have eq : ‖s (σ i)‖^2 + ‖s (σ (i+1))‖^2 = ‖v i‖^2 + ‖v (i+1)‖^2 := by
        rw [vn,vn,(H.transfer (hi i h)).1,(H.transfer (hi i h)).2]
        ring
      obtain ⟨a,c,hu,ha,hc⟩ := transfer_gate _ _ _ _ eq
      exact ⟨a,c,hu,fun _ => ⟨ha,hc⟩⟩
    · exact ⟨1,0,by simp [normed],fun h' => (h h').elim⟩
  choose a c hu out using pair
  obtain ⟨F,G,mat,eval⟩ := pack σ inj s a c T bd
     (fun i h j h' => H.separated_start (hi i h) (hi j h')) (fun i _ => hu i)
  refine ⟨_,_,_,_,mat, (Finset.card_filter_le _ _).trans (Finset.card_range d).le,?_⟩
  intro i hid
  by_cases hit : Interior b r (i+1)
  · have h : i ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hid,hit⟩
    rw [(eval i h).1,(out i h).1,vn]
  by_cases hb : Interior b r i
  · cases i with
    | zero =>
      obtain ⟨j,hj,hjr,hb'⟩ := hb
      have := H.pos hj hjr.le
      omega
    | succ i =>
      have h : i ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),hb⟩
      rw [(eval i h).2,(out i h).2,vn]
  have off : σ i ∉ T.image σ ∪ T.image (fun i => σ (i+1)) := by
    intro hx
    rcases Finset.mem_union.mp hx with hx|hx
    · obtain ⟨j,hj,he⟩ := Finset.mem_image.mp hx
      have hv := bd j hj
      have hj' := inj j (by omega) i hid he
      exact hit (hj' ▸ hi j hj)
    · obtain ⟨j,hj,he⟩ := Finset.mem_image.mp hx
      have hj' := inj _ (bd j hj) i hid he
      exact hb (hj' ▸ hi j hj)
  rw [mat.fixes s off]
  simp [adjusted,flux,hb,hit]


/-- A tree of matchings with one final single-wire phase on the survivor. -/
inductive Reduction (I : Type) [DecidableEq I] :
    Finset I → ℕ → ℕ → Transform I → Prop
  | phase (S : Finset I) (i : I) (hi : i ∈ S) (u : ℂ) (hu : conj u * u = 1) :
      Reduction I S 1 1 (fun v k => if k=i then u*v i else v k)
  | step {S T : Finset I} {n l c : ℕ} {F G R : Transform I}
      (m : Matching I S n F G) (incl : T ⊆ S) (body : Reduction I T l c R) :
      Reduction I S (l+1) (c+n) (R ∘ F)

omit [Nonempty I] in
theorem Reduction.fixes {S : Finset I} {l c : ℕ} {F : Transform I}
    (m : Reduction I S l c F) {k : I} (hk : k ∉ S) (v : Vec I) : F v k = v k := by
  induction m generalizing v with
  | phase S i hi => simp [(ne_of_mem_of_not_mem hi hk).symm]
  | step m sub _ ih =>
    rw [Function.comp_apply,ih (fun h => hk (sub h)),m.fixes v hk]

omit [Nonempty I] in
theorem reduce (s : Vec I) (S : Finset I) (hS : 0 < S.card)
    (k : ℕ) (size : S.card ≤ 2^k) (τ : ℝ) (mass : ∑ j ∈ S, ‖s j‖^2 = τ) :
    ∃ i ∈ S, ∃ l R, Reduction I S l S.card R ∧ l ≤ k+1 ∧
    ∀ j ∈ S, R s j = if j=i then (Real.sqrt τ:ℂ) else 0 := by
  induction k generalizing S s with
  | zero =>
    rw [pow_zero] at size
    obtain ⟨i,rfl⟩ := Finset.card_eq_one.mp (show S.card = 1 by omega)
    simp only [Finset.sum_singleton] at mass
    obtain ⟨u,hu,he⟩ : ∃ u : ℂ, conj u * u = 1 ∧ u * s i = (Real.sqrt τ:ℂ) := by
      by_cases hz : s i = 0
      · exact ⟨1,by simp,by simp [← mass,hz]⟩
      have hn := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz)
      refine ⟨conj (s i) / ‖s i‖,?_,?_⟩
      · simp only [map_div₀,starRingEnd_self_apply,Complex.conj_ofReal]
        field_simp
        rw [mul_comm,Complex.conj_mul',sq]
      · rw [← mass,Real.sqrt_sq (norm_nonneg _)]
        field_simp
        rw [Complex.conj_mul',sq]
    rw [Finset.card_singleton]
    refine ⟨i,by simp,1,_,Reduction.phase _ i (by simp) u hu,le_rfl,?_⟩
    simp [he]
  | succ k ih =>
    obtain ⟨T,n,F,G,m,hT,ct,cn,hf⟩ := one_round s S
    have mt : ∑ j ∈ T, ‖F s j‖^2 = τ := by
      have cast (x:Vec I) : ((∑ i, ‖x i‖^2 : ℝ):ℂ) = dot x x := by
        simp [dot,Complex.ofReal_sum,Complex.conj_mul']
      have total : ∑ i, ‖F s i‖^2 = ∑ i, ‖s i‖^2 := by
        apply Complex.ofReal_injective
        rw [cast,cast,m.isometry]
      rw [← Finset.sum_add_sum_compl S,← Finset.sum_add_sum_compl S (fun i => ‖s i‖^2)] at total
      have outside : ∑ i ∈ Sᶜ, ‖F s i‖^2 = ∑ i ∈ Sᶜ, ‖s i‖^2 := by
        exact Finset.sum_congr rfl fun i hi => by rw [m.fixes s (Finset.mem_compl.mp hi)]
      rw [outside] at total
      rw [← mass,← add_right_cancel total]
      exact Finset.sum_subset hT fun i hi h => by simp [hf i hi h]
    rw [pow_succ] at size
    obtain ⟨i,hi,l,R,mR,hl,val⟩ := ih (F s) T (by omega) (by omega) mt
    refine ⟨i,hT hi,l+1,_,cn ▸ Reduction.step m hT mR,by omega,?_⟩
    intro j hj
    by_cases h : j ∈ T
    · exact val j h
    · rw [Function.comp_apply,mR.fixes h,hf j hj h,if_neg (ne_of_mem_of_not_mem hi h).symm]


/-- The first matching uses at most d gates. Its output feeds disjoint
trees on a partition of the labels. Their gate counts sum to d. Thus the
parallel depth including this first matching is at most ⌈log₂ ⌈2d/r⌉⌉ + 2. -/
def Prepared (s : Vec I) (r : ℕ) : Prop :=
  ∃ (S : Finset I) (n : ℕ) (F G : Transform I) (A : ℕ → Finset I),
  Matching I S n F G ∧ n ≤ Fintype.card I ∧
  (↑(Finset.range r) : Set ℕ).PairwiseDisjoint A ∧
  (Finset.range r).biUnion A = Finset.univ ∧
  (∑ i ∈ Finset.range r, (A i).card) = Fintype.card I ∧
  (∀ i < r, ∃ j ∈ A i, ∃ l R, Reduction I (A i) l (A i).card R ∧
    l ≤ Nat.clog 2 ⌈2*(Fintype.card I:ℝ)/r⌉₊ + 1 ∧
    ∀ k ∈ A i, R (F s) k = if k=j then (Real.sqrt (1/(r:ℝ)):ℂ) else 0)

theorem equal_mass (s : Vec I) (ht : ∑ i, ‖s i‖^2 = 1)
    (κ : ℝ) (hk : 1 ≤ κ) (bound : ∀ i, Fintype.card I * ‖s i‖^2 ≤ κ)
    (r : ℕ) (hr : 0 < r) (hcap : 4*r*κ ≤ Fintype.card I) : Prepared s r := by
  obtain ⟨σ,b,inj,H⟩ := plan (fun i => ‖s i‖^2) (fun i => sq_nonneg _) ht κ hk bound r hr hcap
  obtain ⟨S,n,F,G,m,count,eval⟩ := correct_layer σ inj s H
  let J := fun i => Finset.Ico (b i) (b (i+1))
  let A := fun i => (J i).image σ
  have bd (i : ℕ) (hi : i < r) (k : ℕ) (hk' : k ∈ J i) : k < Fintype.card I :=
    lt_of_lt_of_le (Finset.mem_Ico.mp hk').2 (H.size _ hi)
  have uniq (i : ℕ) (hi : i < r) : Set.InjOn σ (↑(J i) : Set ℕ) :=
    fun k hk' l hl => inj k (bd i hi k hk') l (bd i hi l hl)
  have card (i : ℕ) (hi : i < r) : (A i).card = b (i+1) - b i :=
    (Finset.card_image_of_injOn (uniq i hi)).trans (Nat.card_Ico _ _)
  have sep (i j : ℕ) (lt : i < j) (jr : j < r) : Disjoint (A i) (A j) := by
    refine Finset.disjoint_left.mpr ?_
    intro x hx hy
    obtain ⟨k,hk',rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨l,hl,e⟩ := Finset.mem_image.mp hy
    have le := inj l (bd j jr l hl) k (bd i (lt.trans jr) k hk') e
    have hk'' := (Finset.mem_Ico.mp hk').2
    have hl' := (Finset.mem_Ico.mp hl).1
    rcases (show i+1 ≤ j from lt).eq_or_lt with he|he
    · rw [he] at hk''
      omega
    · have h := H.separated he jr.le
      omega
  have disj : (↑(Finset.range r) : Set ℕ).PairwiseDisjoint A := by
    intro i hi j hj ne
    rcases lt_or_gt_of_ne ne with lt|lt
    · exact sep _ _ lt (Finset.mem_range.mp hj)
    · exact (sep _ _ lt (Finset.mem_range.mp hi)).symm
  have lengths (j : ℕ) (hj : j ≤ r) : (∑ i ∈ Finset.range j, (A i).card) = b j := by
    induction j with
    | zero => simp [H.low]
    | succ j ih =>
      rw [Finset.sum_range_succ,ih (by omega),card j hj]
      have : b j + 2 ≤ b (j+1) := H.separated (Nat.lt_succ_self j) hj
      omega
  have total := (lengths r le_rfl).trans H.high
  refine ⟨S,n,F,G,A,m,count,disj,Finset.eq_univ_of_card _
    ((Finset.card_biUnion disj).trans total),total,?_⟩
  intro i hi
  have pos : 0 < (A i).card := by
    rw [card i hi]
    have : b i + 2 ≤ b (i+1) := H.separated (Nat.lt_succ_self i) hi
    omega
  have len : (A i).card ≤ ⌈2*(Fintype.card I:ℝ)/r⌉₊ := by
    suffices h : ((A i).card : ℝ) ≤ 2*(Fintype.card I:ℝ)/r by
      exact_mod_cast h.trans (Nat.le_ceil _)
    rw [card i hi]
    have e := H.length hi
    have hd : (0:ℝ) < Fintype.card I := by exact_mod_cast Fintype.card_pos
    have hr' : (0:ℝ) < r := by exact_mod_cast hr
    field_simp at e ⊢
    rw [div_le_iff₀ hd] at e
    rw [div_mul_eq_mul_div] at e
    exact e
  apply reduce (F s) (A i) pos _ (len.trans (Nat.le_pow_clog (by decide) _))
  unfold A
  rw [Finset.sum_image (uniq i hi)]
  exact (Finset.sum_congr rfl fun k hk' => eval k (bd i hi k hk')).trans (H.interval_weight hi)

theorem uniform (r : ℕ) (hr : 0 < r) (hcap : 4*r ≤ Fintype.card I) :
    Prepared (fun _ : I => (Real.sqrt (1/(Fintype.card I:ℝ)) : ℂ)) r := by
  have hd : (0:ℝ) < Fintype.card I := by exact_mod_cast Fintype.card_pos
  have hn : ‖(Real.sqrt (1/(Fintype.card I:ℝ)) : ℂ)‖^2 = 1/(Fintype.card I:ℝ) := by
    simp [Complex.norm_real,Real.norm_eq_abs,sq_abs,Real.sq_sqrt (show (0:ℝ) ≤ 1/Fintype.card I by positivity)]
  refine equal_mass _ ?_ 1 le_rfl ?_ r hr ?_
  · simp only [hn,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    field_simp
  · intro i
    rw [hn]
    field_simp
  · rw [mul_one]
    exact_mod_cast hcap


/-- Assemble a single transformation from the independent interval trees.
Its semantics uses the unique tree containing each output mode. -/
def Circuit (r : ℕ) (V : Transform I) : Prop :=
  ∃ (S : Finset I) (n : ℕ) (F G : Transform I) (A : ℕ → Finset I),
  Matching I S n F G ∧ n ≤ Fintype.card I ∧
  (↑(Finset.range r) : Set ℕ).PairwiseDisjoint A ∧
  (Finset.range r).biUnion A = Finset.univ ∧
  (∑ i ∈ Finset.range r, (A i).card) = Fintype.card I ∧
  (∀ i < r, ∃ l R, Reduction I (A i) l (A i).card R ∧
    l ≤ Nat.clog 2 ⌈2*(Fintype.card I:ℝ)/r⌉₊ + 1 ∧
    ∀ x, ∀ k ∈ A i, V x k = R (F x) k)

omit [Nonempty I] in
theorem Prepared.circuit {s : Vec I} {r : ℕ} (p : Prepared s r) :
    ∃ (V : Transform I) (X : Finset I), Circuit r V ∧ X.card = r ∧
    ∀ k, V s k = if k ∈ X then (Real.sqrt (1/(r:ℝ)):ℂ) else 0 := by
  obtain ⟨S,n,F,G,A,m,nc,disj,cover,total,h⟩ := p
  have hh (i : Fin r) : ∃ j ∈ A i, ∃ l R, Reduction I (A i) l (A i).card R ∧
      l ≤ Nat.clog 2 ⌈2*(Fintype.card I:ℝ)/r⌉₊ + 1 ∧
      ∀ k ∈ A i, R (F s) k = if k=j then (Real.sqrt (1/(r:ℝ)):ℂ) else 0 :=
    h i i.isLt
  choose j hj rest using hh
  choose l R cert size val using rest
  have uniq {i t : Fin r} {k : I} (hi : k ∈ A i) (ht : k ∈ A t) : i=t := by
    by_contra ne
    have d := disj (Finset.mem_range.mpr i.isLt) (Finset.mem_range.mpr t.isLt)
      (fun he => ne (Fin.ext he))
    exact Finset.disjoint_left.mp d hi ht
  have inj : Function.Injective j := by
    intro i t eq
    exact uniq (hj i) (eq.symm ▸ hj t)
  have ex (k : I) : ∃ i : Fin r, k ∈ A i := by
    obtain ⟨i,hi,hk⟩ := Finset.mem_biUnion.mp
      (show k ∈ (Finset.range r).biUnion A by rw [cover]; simp)
    exact ⟨⟨i,Finset.mem_range.mp hi⟩,hk⟩
  choose owner mem using ex
  let V : Transform I := fun x k => R (owner k) (F x) k
  let X := Finset.univ.image j
  refine ⟨V,X,⟨S,n,F,G,A,m,nc,disj,cover,total,?_⟩,?_,?_⟩
  · intro i hi
    let a : Fin r := ⟨i,hi⟩
    refine ⟨l a,R a,cert a,size a,?_⟩
    intro x k hk
    unfold V
    rw [show owner k = a from uniq (mem k) hk]
  · simp [X,Finset.card_image_of_injective _ inj]
  · intro k
    have he : k ∈ X ↔ k = j (owner k) := by
      constructor
      · intro hk
        obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hk
        rw [show owner (j i) = i from uniq (mem _) (hj i)]
      · intro eq
        exact Finset.mem_image.mpr ⟨owner k,Finset.mem_univ _,eq.symm⟩
    unfold V
    simp only [val _ _ (mem k),he]

omit [Nonempty I] in
theorem Reduction.isometry {S : Finset I} {l c : ℕ} {R : Transform I}
    (m : Reduction I S l c R) (x y : Vec I) : dot (R x) (R y) = dot x y := by
  induction m generalizing x y with
  | phase S i hi u hu =>
    unfold dot
    refine Finset.sum_congr rfl ?_
    intro k _
    by_cases h : k=i
    · subst k
      simp only [if_true,map_mul]
      linear_combination conj (x i) * y i * hu
    · simp [h]
  | step m sub _ ih =>
    rw [Function.comp_apply,Function.comp_apply,ih,m.isometry]

omit [Nonempty I] in
theorem Circuit.isometry {r : ℕ} {V : Transform I} (p : Circuit r V) (x y : Vec I) :
    dot (V x) (V y) = dot x y := by
  obtain ⟨S,n,F,G,A,m,nc,disj,cover,total,h⟩ := p
  rw [← m.isometry x y]
  unfold dot
  rw [← cover,Finset.sum_biUnion disj,Finset.sum_biUnion disj]
  refine Finset.sum_congr rfl ?_
  intro i hi
  obtain ⟨l,R,cert,_,ev⟩ := h i (Finset.mem_range.mp hi)
  have he := cert.isometry (F x) (F y)
  unfold dot at he
  rw [← Finset.sum_add_sum_compl (A i),← Finset.sum_add_sum_compl (A i)
    (fun j => conj (F x j) * F y j)] at he
  have off : ∑ j ∈ (A i)ᶜ, conj (R (F x) j) * R (F y) j =
             ∑ j ∈ (A i)ᶜ, conj (F x j) * F y j := by
    refine Finset.sum_congr rfl ?_
    intro k hk
    rw [cert.fixes (Finset.mem_compl.mp hk),cert.fixes (Finset.mem_compl.mp hk)]
  rw [off] at he
  rw [← add_right_cancel he]
  exact Finset.sum_congr rfl fun k hk => by rw [ev x k hk,ev y k hk]

end Walks.Balance

