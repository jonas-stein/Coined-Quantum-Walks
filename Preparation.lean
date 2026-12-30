import FidelityCut
import Bridge
import PrepBound

/-! No dependency graph, probabilities or cuts are assumed here.
All non-data wires belong to the environment. -/
noncomputable section
namespace Bridge
open Walks.Cone Finset
open scoped InnerProductSpace
variable {W I : Type} [Fintype W] [DecidableEq W] [Fintype I] [DecidableEq I]
variable (ls : List (Round W)) (a : I ↪ W) (η : Q W) (s : I → ℂ)

def overlap : ℝ := ‖⟪run ls vac, target a η s⟫_ℂ‖ ^ 2

theorem finite_preparation (he : dataVac a η) (hn : ‖η‖ = 1) (hs : ∑ i, ‖s i‖ ^ 2 = 1)
    {τ u : ℝ} (ht : 0 < τ) (hm : ∀ i, ‖s i‖^2 ≤ τ) (hu : 0 < u) :
    Real.sqrt (overlap ls a η s) ≤ Real.sqrt (Real.exp (-1) +
      50 * τ * (4^(ls.length) : ℝ)^4 / u) + Real.sqrt u := by
  have hc := cut_bound a η s he hn hs (run ls vac) (by simp [vac]) τ hm
  have hx := Prep.threshold (fun _ => sq_nonneg _) (sum_one ls) (independent ls a)
    (nb_self ls a) (nb_card ls a) (by exact Nat.one_le_pow _ _ (by decide)) ht hc hu
  push_cast at hx
  exact hx

theorem preparation_gap (he : dataVac a η) (hn : ‖η‖ = 1) (hs : ∑ i, ‖s i‖ ^ 2 = 1)
    {τ ξ : ℝ} (ht : 0 < τ) (hm : ∀ i, ‖s i‖^2 ≤ τ) (hξ : 0 < ξ)
    (hg : Real.exp (-1) + ξ ≤ overlap ls a η s) :
    (Real.sqrt (Real.exp (-1) + ξ) - Real.sqrt (Real.exp (-1))) ^ 3 / 400 ≤
      τ * (4^ls.length : ℝ)^4 := by
  have hc := cut_bound a η s he hn hs (run ls vac) (by simp [vac]) τ hm
  have hx := Prep.gap_cubic (fun _ => sq_nonneg _) (sum_one ls) (independent ls a)
    (nb_self ls a) (nb_card ls a) (by exact Nat.one_le_pow _ _ (by decide)) ht hc hξ hg
  push_cast at hx
  exact hx

def equal (n : ℕ) (_ : Fin n) : ℂ := ↑(Real.sqrt (1 / (n:ℝ)))

theorem uniform_gap {n : ℕ} (h : 0 < n) (b : Fin n ↪ W)
    (he : dataVac b η) (hn : ‖η‖ = 1) {ξ : ℝ} (hξ : 0 < ξ)
    (hg : Real.exp (-1) + ξ ≤ overlap ls b η (equal n)) :
    (n:ℝ) * ((Real.sqrt (Real.exp (-1) + ξ) - Real.sqrt (Real.exp (-1))) ^ 3 / 400)
      ≤ (2:ℝ) ^ (8 * ls.length) := by
  have h0 : 0 < (n:ℝ) := by exact_mod_cast h
  have eq (i : Fin n) : ‖equal n i‖ ^ 2 = 1 / (n:ℝ) := by
    simp [equal,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _),Real.sq_sqrt (by positivity : 0 ≤ 1/(n:ℝ))]
  have hs : ∑ i, ‖equal n i‖ ^ 2 = 1 := by simp [eq,h0.ne']
  have hx := preparation_gap ls b η _ he hn hs (by positivity : 0 < 1 / (n:ℝ))
    (fun i => (eq i).le) hξ hg
  refine (mul_le_mul_of_nonneg_left hx h0.le).trans ?_
  rw [← mul_assoc,mul_one_div_cancel h0.ne',one_mul,← pow_mul,mul_comm ls.length,
    pow_mul, pow_mul]
  norm_num
end Bridge
