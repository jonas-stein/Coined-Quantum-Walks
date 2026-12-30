import Commutator
import ShortPhase

/-! Error on the orthogonal sum of 13 uniform group modes and the
remaining Hilbert space E. Uniform input amplitudes are indexed by Fin 13.
The last inequality is the squared norm estimate in these coordinates.
We assume the projection geometry of E through Overlap. -/
noncomputable section
namespace Walks.Short
open Walks.Filter Walks.Path

abbrev Amp := Fin 13 → ℂ

def previous (j : Fin 13) : Fin 13 :=
  ⟨prev13 j.val, by unfold prev13; split <;> omega⟩

def following (j : Fin 13) : Fin 13 :=
  ⟨(j.val + 1) % 13, by omega⟩

def rot13 (v : Amp) : Amp := fun j => cis (theta j.val) * v j
def undo13 (v : Amp) : Amp := fun j => (cis (theta j.val))⁻¹ * v j
def cycle13 (v : Amp) : Amp := fun j => v (previous j)
def back13 (v : Amp) : Amp := fun j => v (following j)
def flip13 (v : Amp) : Amp := fun j => (if j.val = 0 then (-1 : ℂ) else 1) * v j
def steps13 (v : Amp) : Amp := rot13 (cycle13 (undo13 (back13 v)))

theorem cycle_inverse (v : Amp) :
    cycle13 (back13 v) = v ∧ back13 (cycle13 v) = v := by
  have a : ∀ i, following (previous i) = i := by decide
  have b : ∀ i, previous (following i) = i := by decide
  constructor <;> ext j <;> simp [cycle13,back13,a,b]

theorem rot_inverse (v : Amp) :
    rot13 (undo13 v) = v ∧ undo13 (rot13 v) = v := by
  have a : ∀ t, cis t ≠ 0 := fun t => norm_ne_zero_iff.mp
    (by rw [unit]; exact one_ne_zero)
  constructor <;> funext j <;> simp [rot13,undo13,← mul_assoc,a]

theorem coeff_error (v : Amp) (j : Fin 13) :
    ‖steps13 v j - flip13 v j‖ ≤ 1 / 4 * ‖v j‖ := by
  have a : ∀ i, following (previous i) = i := by decide
  unfold steps13 rot13 cycle13 undo13 back13 flip13
  rw [a, ← mul_assoc, ← sub_mul, norm_mul]
  exact mul_le_mul_of_nonneg_right (uniform_error j.val) (norm_nonneg _)

theorem signal_error (v : Amp) :
    (∑ j, ‖steps13 v j - flip13 v j‖ ^ 2) ≤ (1/4:ℝ) ^ 2 * ∑ j, ‖v j‖ ^ 2 := by
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  rw [← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (coeff_error v j) 2

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {X Y : Proj E} {F S : UnitaryOp E} {ρ α : ℝ}

/-- The bound on a sum of orthogonal column displacements. The vector
w j is the projection onto the column modes for group j. -/
theorem column_move (w : Fin 13 → E) :
    (∑ j, ‖(cis (theta j.val) - 1) • w j‖ ^ 2) ≤
      (4/3:ℝ) ^ 2 * ∑ j, ‖w j‖ ^ 2 := by
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  rw [← mul_pow, norm_smul]
  exact pow_le_pow_left₀ (by positivity)
    (mul_le_mul_of_nonneg_right (centered j.val (by omega)) (norm_nonneg _)) 2

/-- On the nonuniform space, assume the two normalized incidence bounds
and the supports of the component rotations as stated in Overlap.
Every amplitude vector on the full direct sum has Euclidean error at
most 1/4 times its norm. No zero-amplitude assumption is imposed. -/
theorem full_error (h : Overlap X Y F S ρ α) (hr : ρ ≤ 2 * Real.sqrt 511 / 512)
    (ha : α ≤ 4 / 3) (v : Amp) (x : E) :
    (∑ j, ‖steps13 v j - flip13 v j‖ ^ 2) +
      ‖F (S (F.symm (S.symm x))) - x‖ ^ 2 ≤
        (1/4:ℝ) ^ 2 * ((∑ j, ‖v j‖ ^ 2) + ‖x‖ ^ 2) := by
  let T := asMap (((S.symm.trans F.symm).trans S).trans F) -
        ContinuousLinearMap.id ℂ E
  have hT : ‖T‖ ≤ 1 / 4 := h.quarter (hr.trans ramanujan_512) ha
  have he : ‖T x‖ ≤ 1 / 4 * ‖x‖ :=
    (T.le_opNorm x).trans (mul_le_mul_of_nonneg_right hT (norm_nonneg _))
  rw [mul_add, ← mul_pow (1/4:ℝ) ‖x‖]
  exact add_le_add (signal_error v) (pow_le_pow_left₀ (norm_nonneg _) he 2)

end Walks.Short

#print axioms Walks.Short.rot_inverse
#print axioms Walks.Short.cycle_inverse
#print axioms Walks.Short.column_move
#print axioms Walks.Short.full_error
