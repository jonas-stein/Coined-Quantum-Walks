import Walks.Phase
import Mathlib.Data.Real.Pi.Bounds

/-! Angles of the thirteen-copy commutator on the uniform group modes.
We use zero-based labels, row shift j ↦ j+1 and column angle (6-j)π/13.
The lemmas concern the angles and the resulting scalar actions. -/
noncomputable section
namespace Walks.Short
open Walks.Path Real

def theta (j : ℕ) : ℝ := (6 - (j : ℝ)) * π / 13

/-- All copy phases move points on the unit circle by at most 4/3. -/
theorem centered (j : ℕ) (hj : j ≤ 12) : ‖cis (theta j) - 1‖ ≤ 4/3 := by
  have hn : (j:ℝ) ≤ 12 := by exact_mod_cast hj
  have a : |theta j| ≤ 6 * π / 13 := by
    unfold theta
    apply abs_le.mpr
    constructor <;> nlinarith [mul_le_mul_of_nonneg_right hn pi_pos.le,
      mul_nonneg (Nat.cast_nonneg (α := ℝ) j) pi_pos.le]
  have b : 1/9 ≤ Real.sin (π/26) := by
    have sc := Real.sin_gt_sub_cube (x := π/26) (by positivity) (by linarith [pi_lt_d2])
    have ub := pow_le_pow_left₀ (by positivity : 0 ≤ π/26)
      (by linarith [pi_lt_d2] : π/26 ≤ 1/8) 3
    linarith [pi_gt_d2]
  have c := Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [pi_pos]) a
  rw [Real.cos_abs,show 6 * π / 13 = π/2 - π/26 by ring,Real.cos_pi_div_two_sub] at c
  have hc : (cis (theta j)).re = Real.cos (theta j) := Complex.exp_ofReal_mul_I_re _
  have norm2 : (cis (theta j)).re ^ 2 + (cis (theta j)).im ^ 2 = 1 := by
    simpa [Complex.normSq_apply,pow_two] using (Complex.normSq_eq_norm_sq (cis (theta j)))
  apply (sq_le_sq₀ (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 4/3)).mp
  rw [← Complex.normSq_eq_norm_sq,Complex.normSq_apply,Complex.sub_re,
    Complex.one_re,Complex.sub_im,Complex.one_im,sub_zero]
  nlinarith

def prev13 (j : ℕ) := if j = 0 then 12 else j - 1

/-- Phase on mode j after F S F† S†. The unwanted phase −π/13 is common. -/
theorem uniform_phase (j : ℕ) :
    cis (theta j) * (cis (theta (prev13 j)))⁻¹ =
      (if j = 0 then (-1 : ℂ) else 1) * cis (-(π/13)) := by
  rw [← cis_neg,← cis_add]
  cases j with
  | zero =>
    rw [if_pos rfl,← pi_sign,← cis_add]
    congr 1
    norm_num [theta,prev13]
    ring
  | succ j =>
    rw [if_neg (Nat.succ_ne_zero _),one_mul]
    congr 1
    simp [theta,prev13]
    ring

theorem uniform_error (j : ℕ) :
    ‖cis (theta j) * (cis (theta (prev13 j)))⁻¹ -
      (if j = 0 then (-1 : ℂ) else 1)‖ ≤ 1/4 := by
  have a : ‖cis (-(π/13)) - 1‖ ≤ 1/4 := by
    refine (chord _).trans ?_
    rw [abs_neg,abs_of_nonneg (by positivity : 0 ≤ π/13)]
    linarith [pi_lt_d2]
  rw [uniform_phase]
  split <;> simp only [one_mul,neg_mul]
  · rw [neg_sub_neg, norm_sub_rev]
    exact a
  · exact a

end Walks.Short
#print axioms Walks.Short.centered
#print axioms Walks.Short.uniform_phase
#print axioms Walks.Short.uniform_error
