import Walks.Observe

/-! No oracle or causal assumptions. Both encodings may use arbitrary
distinct input/output wire labels and arbitrarily many initially zero wires. -/
noncomputable section
namespace Walks.Cone
open Finset Walks.Lower
open scoped InnerProductSpace
variable {W : Type} [Fintype W] [DecidableEq W] {d : ℕ} {ε κ : ℝ}

/-- Restriction of the coherent error criterion to real inputs on one vertex.
All amplitudes on *all* wires are included in the output distance. -/
def Accurate (ls : List (Round W)) (a b : Fin d ↪ W) (s : Vec d) (ε : ℝ) : Prop :=
  ∀ x, UnitVec x → ‖run ls (encode a x) - encode b (scatter s x)‖ ≤ ε

theorem physical_test {ls : List (Round W)} {a b : Fin d ↪ W} {s : Vec d}
    (h : Accurate ls a b s ε) (H : Finset (Fin d)) : Test s H ls.length ε := by
  let S := H.image b
  obtain ⟨T,ht,ha⟩ := cone ls S (event_local S)
  let C := univ.filter (fun i => a i ∈ T)
  let f := fun x => ‖evt S (run ls (encode a x))‖
  refine ⟨C,f,?_,?_,?_⟩
  · have c : C.card ≤ T.card :=
      card_le_card_of_injOn a (fun i hi => (mem_filter.mp hi).2) a.injective.injOn
    have e : S.card = H.card := card_image_of_injective H b.injective
    rw [e] at ht
    exact c.trans ht
  · have k : ∀ x, UnitVec x → (∀ i ∈ C, x i = 0) →
        (↑(f x ^ 2) : ℂ) = (back (run ls) (evt S) vac) zeroBits := by
      intro x hx h0
      unfold f
      rw [← mask_sq,LinearIsometryEquiv.inner_map_eq_flip]
      exact local_expect ha a x hx (fun i hi => h0 i (mem_filter.mpr ⟨mem_univ _,hi⟩))
    intro x y hx hy hx0 hy0
    have eq : f x ^ 2 = f y ^ 2 :=
      Complex.ofReal_injective ((k x hx hx0).trans (k y hy hy0).symm)
    have hfx : 0 ≤ f x := norm_nonneg _
    have hfy : 0 ≤ f y := norm_nonneg _
    nlinarith
  · intro x hx
    rw [← ideal_norm b]
    apply (abs_norm_sub_norm_le _ _).trans
    change ‖evt S _ - evt S _‖ ≤ _
    rw [← map_sub]
    exact (mask_contract _ _).trans (h x hx)

theorem weighted_depth (hd : 2 ≤ d) (hk : 1 ≤ κ) (he : 0 < ε) (he' : ε ≤ 1/4) :
    ∃ s : Vec d, UnitVec s ∧ (∀ i, 0 ≤ s i) ∧ (∀ i, d * (s i)^2 ≤ κ) ∧
      (κ = 1 → s = uniform d) ∧
      ∀ (V : Type) [Fintype V] [DecidableEq V] (ls : List (Round V)) (a b : Fin d ↪ V),
      Accurate ls a b s ε → min (d : ℝ) (κ/ε^2) / 20 ≤ (2:ℝ)^ls.length := by
  obtain ⟨s,H,hu,hn,hc,heq,_,h⟩ := finite_error hd hk he he'
  refine ⟨s,hu,hn,hc,heq,?_⟩
  intro V _ _ ls a b acc
  exact (h _ (physical_test acc H)).2

theorem uniform_depth (hd : 2 ≤ d) (he : 0 < ε) (he' : ε ≤ 1/4)
    {ls : List (Round W)} {a b : Fin d ↪ W} (h : Accurate ls a b (uniform d) ε) :
    min (d : ℝ) (1/ε^2) / 20 ≤ (2:ℝ)^ls.length := by
  obtain ⟨H,hH⟩ := uniform_error hd he he'
  exact hH _ (physical_test h H)

theorem exact_depth (hd : 2 ≤ d) {ls : List (Round W)} {a b : Fin d ↪ W}
    (h : Accurate ls a b (uniform d) 0) :
    (d : ℝ) / 20 ≤ (2:ℝ)^ls.length := by
  have hd' : (2:ℝ) ≤ d := by exact_mod_cast hd
  let e := 1 / (2 * (d:ℝ))
  have hd0 : (0:ℝ) < d := by linarith
  have he : 0 < e := by unfold e; positivity
  have hq : e ≤ 1/4 := by unfold e; rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hl : (d:ℝ) ≤ 1/e^2 := by
    unfold e
    field_simp
    nlinarith
  have hh : Accurate ls a b (uniform d) e := fun x hx => (h x hx).trans he.le
  simpa only [min_eq_left hl] using uniform_depth hd he hq hh
theorem sharp_exact_depth (hd : 2 ≤ d) {ls : List (Round W)} {a b : Fin d ↪ W}
    (h : Accurate ls a b (uniform d) 0) : d ≤ 2^ls.length + 2 :=
  uniform_exact hd ⟨0, by omega⟩ (physical_test h _)

end Walks.Cone
