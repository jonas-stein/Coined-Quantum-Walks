import Walks.ParamEntropy
import Walks.ParamSpread
import Walks.ParamPack

/-! A robust parameter bound for static coins at every positive horizon.
It uses one fixed orientation of the graph and an isometric readout. -/
noncomputable section
namespace Walks.Param
open Walks.Composition Walks.Cone Walks.Packing Walks.Filter Walks.Compile
  Module Finset
variable {W V : Type} [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V]
  {deg : V → ℕ} {ε : ℝ} {D T : ℕ} {p : Equiv.Perm (Arc deg)} {A : Blocks deg}

theorem repeated_entropy (a : Arc deg ↪ W) (hp : Function.Involutive p)
    (ha : Active p A) (ht : 0 < T) (s : Finset (Uni W)) (he : 0 < ε) (he' : ε ≤ 1/4)
    (cov : ∀ C : Coins deg, ∃ U ∈ s,
      ‖defect (arcsOn a) U (staticRun p C T)‖ ≤ 3*ε/2) :
    (1/(3*ε))^(dimBlocks A) ≤ (s.card : ℝ) := by
  classical
  obtain ⟨I,fi,U,C,hC,sep,low⟩ := packed_coins (blockDegree A)
    (show 0 < (T+1)/2 by omega) (show 0 < 3*ε by positivity) (by linarith)
  choose F mF hF using fun i : I => cov (restricted (A:=A) (C i))
  let f := fun i : I => (⟨F i,mF i⟩ : ↥s)
  have inj : Function.Injective f := by
    intro i j heq
    have hh := hF i
    rw [show F i = F j from congrArg Subtype.val heq] at hh
    have upper := one_center hh (hF j)
    apply sep i j
    intro v
    exact (recover_block hp ha (C i) (C j) (U i) (U j) T (hC i) (hC j) v).trans
      (upper.trans (by linarith))
  have sz : Fintype.card I ≤ s.card := by simpa using Fintype.card_le_of_injective f inj
  exact low.trans (by exact_mod_cast sz)

theorem approximate_static [Nonempty W] (a : Arc deg ↪ W) (hp : Function.Involutive p)
    (hf : ∀ i, p i ≠ i) (ht : 0 < T) (he : 0 < ε) (he' : ε ≤ 1/4)
    (all : ∀ C : Coins deg, ∃ ls : List (Round W), ls.length ≤ D ∧
      ‖defect (arcsOn a) (run ls) (steps (fun _ => step (shift p) C) T)‖ ≤ ε) :
    (↑(∑ v, (deg v)^2) : ℝ) * Real.log (1/(3*ε)) ≤
      136 * (Fintype.card W*D:ℕ) * Real.log (1 + 4*(Fintype.card W*D:ℕ)/ε) := by
  let N := Fintype.card W * D
  let r : ℝ := ε / (2 * max 1 (N:ℝ))
  have hr : 0 < r := by unfold r; positivity
  obtain ⟨A,ha,cA⟩ := orient p hp hf
  obtain ⟨s,c,cov⟩ := circuit_net W D hr
  have low : (1/(3*ε))^(dimBlocks A) ≤ (s.card : ℝ) := by
    apply repeated_entropy a hp ha ht s he he'
    intro C
    obtain ⟨ls,hl,hh⟩ := all C
    obtain ⟨U,hu,h⟩ := cov ls hl
    refine ⟨U,hu,(amplify_error hh h).trans ?_⟩
    have hn : (N:ℝ) * r ≤ ε/2 := by
      calc
        _ ≤ max 1 (N:ℝ) * r := mul_le_mul_of_nonneg_right (le_max_right _ _) hr.le
        _ = ε/2 := by
          have hpos : 0 < max 1 (N:ℝ) := by positivity
          unfold r
          field_simp
          ring
    change ε + (N:ℝ)*r ≤ _
    linarith
  have cost := log_cost (Fintype.card W) D (dimBlocks A) he he' (r:=r) rfl (low.trans c)
  have size : (↑(∑ v, (deg v)^2) : ℝ) ≤ 4 * (dimBlocks A:ℝ) := by exact_mod_cast cA
  have pos := Real.log_nonneg (show 1 ≤ 1/(3*ε) by rw [le_div_iff₀ (by positivity)];linarith)
  apply (mul_le_mul_of_nonneg_right size pos).trans
  linarith

end Walks.Param

end

namespace Walks.Param

theorem star_log {d D ε : ℝ} (hd : 1 ≤ d) (hD : 0 ≤ D) (he : 0 < ε) (he' : ε ≤ 1/4)
    (h : d^2 * Real.log (1/(3*ε)) ≤ 136 * (2*d*D) * Real.log (1 + 4*(2*d*D)/ε)) :
    d * Real.log (1/(3*ε)) ≤ 544*D * Real.log (1 + 8*d/ε) := by
  let L := 1 + 8*d/ε
  have hp : 0 < d := by linarith
  have hl : 1 ≤ L := by unfold L; linarith [show 0 < 8*d/ε by positivity]
  have hn := Real.log_nonneg hl
  by_cases hlt : d ≤ D
  · have hi : 1/(3*ε) ≤ L := by
      unfold L
      have hh : 1/(3*ε) ≤ 8*d/ε := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith
      linarith
    have hh := Real.log_le_log (by positivity) hi
    exact (mul_le_mul_of_nonneg_left hh hp.le).trans (mul_le_mul_of_nonneg_right (by linarith) hn)
  have heq : 1 + 4*(2*d*D)/ε = 1 + (8*d/ε)*D := by ring
  have hb : 1 + 4*(2*d*D)/ε ≤ L^2 := by
    have hD' : D ≤ 8*d/ε := by
      rw [le_div_iff₀ he]
      nlinarith
    have h8 : 0 < 8*d/ε := by positivity
    rw [heq]
    unfold L
    nlinarith [mul_le_mul_of_nonneg_left hD' h8.le]
  have up := Real.log_le_log (by positivity) hb
  rw [Real.log_pow] at up
  norm_num at up
  apply le_of_mul_le_mul_left _ hp
  calc
    d * (d * Real.log (1/(3*ε))) = d^2 * Real.log (1/(3*ε)) := by ring
    _ ≤ _ := h
    _ ≤ 136 * (2*d*D) * (2 * Real.log L) := mul_le_mul_of_nonneg_left up (by positivity)
    _ = d * (544*D * Real.log (1 + 8*d/ε)) := by unfold L;ring

end Walks.Param

noncomputable section
namespace Walks.Param
open Walks.Composition Walks.Cone Walks.Packing Walks.Filter Walks.Compile

/-- A fixed-error star obstruction at every prescribed static horizon.
The logarithm on the right no longer contains the depth. -/
theorem robust_star {d D T : ℕ} {ε : ℝ} (hd : 0 < d) (ht : 0 < T)
    (he : 0 < ε) (he' : ε ≤ 1/4)
    (all : ∀ C : Coins (starDeg d), ∃ ls : List (Round (Arc (starDeg d))),
      ls.length ≤ D ∧ ‖defect (arcCode (starDeg d)) (run ls)
        (steps (fun _ => step (shift (starFlip d)) C) T)‖ ≤ ε) :
    (d:ℝ) * Real.log (1/(3*ε)) ≤ 544*D * Real.log (1 + 8*d/ε) := by
  have hc : Fintype.card (Arc (starDeg d)) = 2*d := by
    simp [Arc,Fintype.card_sigma,Fintype.sum_option,starDeg,two_mul]
  haveI : Nonempty (Arc (starDeg d)) := Fintype.card_pos_iff.mp (by omega)
  have hf : ∀ i, starFlip d i ≠ i := by
    rintro ⟨_ | v,j⟩ <;> simp [starFlip,starReverse]
  have h := approximate_static (D:=D) (p:=starFlip d) (Function.Embedding.refl _)
    starReverse_involutive hf ht he he' (by rw [arcsOn_refl]; exact all)
  have hg : (∑ v, (starDeg d v)^2) = d^2 + d := by
    simp [Fintype.sum_option,starDeg]
  have hp := Real.log_nonneg (show 1 ≤ 1/(3*ε) by rw [le_div_iff₀ (by positivity)]; linarith)
  rw [hc,hg] at h
  push_cast at h
  apply star_log (by exact_mod_cast hd) (by positivity) he he'
  apply le_trans _ h
  exact mul_le_mul_of_nonneg_right (by simp) hp

end Walks.Param
