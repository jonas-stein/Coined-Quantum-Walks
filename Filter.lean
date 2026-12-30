import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.GCongr

/-!
# Unitary filters on occupied ports

All operators act on a single complex Hilbert space, with the three direct
summands described by projections and a swap. In particular no input is
required to vanish on the shared modes in the final norm estimate.

The proof of the paired estimate uses the commutator with the swap to
avoid introducing any assumptions on the common workspace block.
-/

noncomputable section
namespace Walks.Filter
open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- An orthogonal projector, presented by its idempotence and the
orthogonality of projected and rejected components. -/
structure Proj (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E] where
  p : E →L[ℂ] E
  idem : ∀ x, p (p x) = p x
  orth : ∀ x, ⟪p x, x - p x⟫_ℂ = 0

namespace Proj

variable (X : Proj E)

theorem pyth (x : E) : ‖x‖ ^ 2 = ‖X.p x‖ ^ 2 + ‖x - X.p x‖ ^ 2 := by
  simpa only [add_sub_cancel, pow_two] using
    norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (X.p x) (x - X.p x) (X.orth x)

theorem contract (x : E) : ‖X.p x‖ ≤ ‖x‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  exact X.pyth x ▸ le_add_of_nonneg_right (sq_nonneg _)

theorem reject (x : E) : ‖x - X.p x‖ ≤ ‖x‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [X.pyth x]
  exact le_add_of_nonneg_left (sq_nonneg _)

theorem fixed_of_norm {x : E} (h : ‖X.p x‖ = ‖x‖) : X.p x = x := by
  have hh := X.pyth x
  rw [h] at hh
  have : ‖x - X.p x‖ ^ 2 = 0 := by linarith
  exact (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp this))).symm

def phaseMap (z : ℂ) : E →ₗ[ℂ] E :=
  LinearMap.id + (z - 1) • X.p.toLinearMap

theorem phaseMap_apply (z : ℂ) (v : E) : X.phaseMap z v = v + (z - 1) • X.p v := rfl

theorem phaseMap_mul (z w : ℂ) (v : E) :
    X.phaseMap z (X.phaseMap w v) = X.phaseMap (z*w) v := by
  simp only [phaseMap_apply, map_add, map_smul, X.idem]
  module

theorem phaseMap_norm {z : ℂ} (hz : ‖z‖ = 1) (v : E) : ‖X.phaseMap z v‖ = ‖v‖ := by
  have hzv : ⟪z • X.p v, v - X.p v⟫_ℂ = 0 := by
    rw [inner_smul_left, X.orth, mul_zero]
  have hev : X.phaseMap z v = z • X.p v + (v - X.p v) := by
    rw [phaseMap_apply, sub_smul, one_smul]
    abel
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [X.pyth v, hev, pow_two, norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ hzv,
      norm_smul, hz, one_mul, pow_two, pow_two]

/-- I+(z−1)X as a unitary, including all directions complementary to X. -/
def phase (z : ℂ) (hz : ‖z‖ = 1) : E ≃ₗᵢ[ℂ] E :=
  let hnz : z ≠ 0 := norm_ne_zero_iff.mp (by rw [hz]; exact one_ne_zero)
  { toLinearEquiv :=
      { toLinearMap := X.phaseMap z
        invFun := X.phaseMap z⁻¹
        left_inv := fun v => by
          change X.phaseMap z⁻¹ (X.phaseMap z v) = v
          rw [X.phaseMap_mul, inv_mul_cancel₀ hnz, phaseMap_apply, sub_self, zero_smul, add_zero]
        right_inv := fun v => by
          change X.phaseMap z (X.phaseMap z⁻¹ v) = v
          rw [X.phaseMap_mul, mul_inv_cancel₀ hnz, phaseMap_apply, sub_self, zero_smul, add_zero] }
    norm_map' := X.phaseMap_norm hz }

@[simp] theorem phase_apply (z : ℂ) (hz : ‖z‖ = 1) (v : E) :
    X.phase z hz v = v + (z - 1) • X.p v := rfl

end Proj

abbrev UnitaryOp (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E] :=
  E ≃ₗᵢ[ℂ] E

def asMap (U : UnitaryOp E) : E →L[ℂ] E :=
  U.toContinuousLinearEquiv.toContinuousLinearMap

@[simp] theorem asMap_apply (U : UnitaryOp E) (x : E) : asMap U x = U x := rfl

theorem norm_diff (U : UnitaryOp E) (x y : E) : ‖U x - U y‖ = ‖x - y‖ := by
  rw [← map_sub, U.norm_map]

theorem norm_inner_self (x : E) : ‖⟪x,x⟫_ℂ‖ = ‖x‖^2 := by
  rw [inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal, abs_of_nonneg (norm_nonneg _)]


/-- The selected eigenspace Q is contained in X. The spectral hypothesis
on P is in operator norm. A permutation average preserving the uniform
vector and its dual satisfies the two intertwining identities. -/
structure Mixing (X Q : Proj E) (P : E →L[ℂ] E) (ρ : ℝ) : Prop where
  onX : ∀ v, X.p (Q.p v) = Q.p v
  subX : ∀ v, Q.p (X.p v) = Q.p v
  fixed : ∀ v, P (Q.p v) = Q.p v
  dual : ∀ v, Q.p (P v) = Q.p v
  gap : ‖P - Q.p‖ ≤ ρ

variable {X Q : Proj E} {P : E →L[ℂ] E} {ρ : ℝ}

namespace Mixing
theorem nonneg (h : Mixing X Q P ρ) : 0 ≤ ρ := (norm_nonneg _).trans h.gap

theorem fixed_pow (h : Mixing X Q P ρ) (t : ℕ) (v : E) :
    P^[t] (Q.p v) = Q.p v := by
  induction t with
  | zero => rfl
  | succ t ih => rw [Function.iterate_succ_apply', ih, h.fixed]

theorem dual_pow (h : Mixing X Q P ρ) (t : ℕ) (v : E) :
    Q.p (P^[t] v) = Q.p v := by
  induction t with
  | zero => rfl
  | succ t ih => rw [Function.iterate_succ_apply', h.dual, ih]

theorem converge (h : Mixing X Q P ρ) (t : ℕ) (v : E) :
    ‖P^[t] v - Q.p v‖ ≤ ρ^t * ‖v‖ := by
  induction t with
  | zero => simpa only [Function.iterate_zero_apply, pow_zero, one_mul] using Q.reject v
  | succ t ih =>
    have he : P^[t+1] v - Q.p v = (P - Q.p) (P^[t] v - Q.p v) := by
      rw [Function.iterate_succ_apply', ContinuousLinearMap.sub_apply,
          map_sub, map_sub, h.fixed, h.dual_pow, Q.idem, sub_self, sub_zero]
    rw [he, pow_succ', mul_assoc]
    exact ((P - Q.p).le_opNorm _).trans
      (mul_le_mul h.gap ih (norm_nonneg _) h.nonneg)

end Mixing

/-- W dilates t rounds of the mixer. This is a compression statement, not
an assumption that W acts as P on arbitrary states. -/
def Dilation (X : Proj E) (W : UnitaryOp E) (P : E →L[ℂ] E) (t : ℕ) : Prop :=
  ∀ x, X.p x = x → X.p (W x) = P^[t] x

variable {W : UnitaryOp E} {t : ℕ}

theorem Dilation.fixes_uniform (h : Mixing X Q P ρ) (d : Dilation X W P t)
    (x : E) : W (Q.p x) = Q.p x := by
  have he : X.p (W (Q.p x)) = Q.p x := by rw [d _ (h.onX x), h.fixed_pow]
  have hnorm : ‖X.p (W (Q.p x))‖ = ‖W (Q.p x)‖ := by rw [he, W.norm_map]
  exact (X.fixed_of_norm hnorm).symm.trans he

/-- W† phase(X,z) W. -/
def filterOp (X : Proj E) (W : UnitaryOp E) (z : ℂ) (hz : ‖z‖ = 1) : UnitaryOp E :=
  (W.trans (X.phase z hz)).trans W.symm

theorem filter_bound (h : Mixing X Q P ρ) (d : Dilation X W P t)
    (z : ℂ) (hz : ‖z‖ = 1) (x : E) (hx : X.p x = x) :
    ‖filterOp X W z hz x - Q.phase z hz x‖ ≤ (2*ρ^t)*‖x‖ := by
  have hnorm : ‖z - 1‖ ≤ 2 := by
    refine (norm_sub_le _ _).trans ?_
    rw [hz, norm_one]
    norm_num
  have he : W (filterOp X W z hz x - Q.phase z hz x) =
      (z-1) • (P^[t] x - Q.p x) := by
    rw [map_sub]
    change W (W.symm (X.phase z hz (W x))) - W (Q.phase z hz x) = _
    rw [W.apply_symm_apply, Proj.phase_apply, Proj.phase_apply, map_add, map_smul,
        d _ hx, d.fixes_uniform h, add_sub_add_left_eq_sub, smul_sub]
  rw [← W.norm_map (filterOp X W z hz x - Q.phase z hz x), he, norm_smul, mul_assoc]
  exact mul_le_mul hnorm (h.converge t x) (norm_nonneg _) (by norm_num)

/-- Equation (18), in the operator norm on continuous linear maps. -/
theorem filter_estimate (h : Mixing X Q P ρ) (d : Dilation X W P t)
    (z : ℂ) (hz : ‖z‖ = 1) :
    ‖(asMap (filterOp X W z hz) - asMap (Q.phase z hz)).comp X.p‖ ≤ 2*ρ^t := by
  have hn := mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (pow_nonneg h.nonneg t)
  refine ContinuousLinearMap.opNorm_le_bound _ hn (fun x => ?_)
  exact (filter_bound h d z hz _ (X.idem x)).trans (mul_le_mul_of_nonneg_left (X.contract x) hn)


/-- S interchanges X with a disjoint, equally sized group Y = S X, fixing
all remaining ports. The last condition is the usual coordinate identity
Sv-v = (y-x,x-y,0), for v=(x,y,a). -/
structure Swaps (X : Proj E) (S : UnitaryOp E) : Prop where
  invol : ∀ v, S (S v) = v
  disjoint : ∀ x, X.p x = x → X.p (S x) = 0
  swapdiff : ∀ v, S v - v = X.p (S v - v) - S (X.p (S v - v))

variable {S D : UnitaryOp E} {δ : ℝ}

theorem Swaps.selfadj (s : Swaps X S) (x y : E) :
    ⟪x,S y⟫_ℂ = ⟪S x,y⟫_ℂ := by
  calc
    _ = ⟪S x,S (S y)⟫_ℂ := (S.inner_map_map _ _).symm
    _ = _ := by rw [s.invol]

/-- D agrees with the identity on the second group and approximately on
the first one. No value on the remaining space is assumed. -/
structure LocalError (X : Proj E) (S D : UnitaryOp E) (δ : ℝ) : Prop where
  nonneg : 0 ≤ δ
  onFirst : ∀ x, X.p x = x → ‖D x - x‖ ≤ δ * ‖x‖
  onSecond : ∀ x, X.p x = x → D (S x) = S x

namespace LocalError

theorem inverse (e : LocalError X S D δ) : LocalError X S D.symm δ where
  nonneg := e.nonneg
  onFirst := by
    intro x hx
    rw [← D.norm_map (D.symm x - x), map_sub, D.apply_symm_apply, norm_sub_rev]
    exact e.onFirst x hx
  onSecond := by
    intro x hx
    apply D.injective
    rw [D.apply_symm_apply, e.onSecond x hx]

theorem on_swap_diff (e : LocalError X S D δ) (s : Swaps X S) (v : E) :
    ‖D (S v - v) - (S v - v)‖ ≤ 2*δ*‖v‖ := by
  let w := X.p (S v - v)
  have hw : X.p w = w := X.idem _
  have aux : ‖w‖ ≤ 2*‖v‖ := by
    refine (X.contract _).trans ((norm_sub_le _ _).trans ?_)
    rw [S.norm_map, two_mul]
  have eq : S v - v = w - S w := s.swapdiff v
  calc
    _ = ‖D w - w‖ := by rw [eq, map_sub, e.onSecond w hw, sub_sub_sub_cancel_right]
    _ ≤ δ * ‖w‖ := e.onFirst w hw
    _ ≤ δ * (2 * ‖v‖) := mul_le_mul_of_nonneg_left aux e.nonneg
    _ = 2*δ*‖v‖ := by ring

/-- Dualize the preceding estimate using D† and the self-adjoint swap. -/
theorem swap_on_diff (e : LocalError X S D δ) (s : Swaps X S) (v : E) :
    ‖S (D v - v) - (D v - v)‖ ≤ 2*δ*‖v‖ := by
  let w := S (D v - v) - (D v - v)
  have innerEq : ⟪w,w⟫_ℂ = ⟪D.symm (S w - w) - (S w - w),v⟫_ℂ := by
    calc
      _ = ⟪w,S (D v - v) - (D v - v)⟫_ℂ := rfl
      _ = ⟪S w - w,D v - v⟫_ℂ := by rw [inner_sub_right, s.selfadj, ← inner_sub_left]
      _ = _ := by
        rw [inner_sub_right, inner_sub_left (D.symm (S w - w)) (S w - w) v, D.symm.inner_map_eq_flip,
            LinearIsometryEquiv.symm_symm]
  have hn := mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) e.nonneg) (norm_nonneg v)
  change ‖w‖ ≤ 2*δ*‖v‖
  by_cases hw : w = 0
  · simpa only [hw, norm_zero] using hn
  apply le_of_mul_le_mul_left _ (norm_pos_iff.mpr hw)
  calc
    ‖w‖ * ‖w‖ = ‖⟪w,w⟫_ℂ‖ := by rw [norm_inner_self, pow_two]
    _ = _ := congrArg norm innerEq
    _ ≤ ‖D.symm (S w - w) - (S w - w)‖ * ‖v‖ := norm_inner_le_norm _ _
    _ ≤ 2*δ*‖w‖*‖v‖ := mul_le_mul_of_nonneg_right (e.inverse.on_swap_diff s w) (norm_nonneg _)
    _ = ‖w‖ * (2*δ*‖v‖) := by ring

theorem commutator (e : LocalError X S D δ) (s : Swaps X S) (v : E) :
    ‖D v - S (D (S v))‖ ≤ 4*δ*‖v‖ := by
  have eq : D v - S (D (S v)) =
      (D (S (S v) - S v) - (S (S v) - S v)) -
        (S (D (S v) - S v) - (D (S v) - S v)) := by
    rw [s.invol, map_sub, map_sub, s.invol]
    abel
  rw [eq]
  refine (norm_sub_le _ _).trans ((add_le_add (e.on_swap_diff s (S v))
    (e.swap_on_diff s (S v))).trans ?_)
  rw [S.norm_map]
  exact le_of_eq (by ring)
end LocalError

/-- Apply the exact same operation U with the second group in place of
the first, leaving the original ordered list of auxiliary modes intact. -/
def second (S U : UnitaryOp E) : UnitaryOp E := (S.trans U).trans S

/-- F_X F_Y†, using the same ordered remainder for both calls. -/
def pairOp (S U : UnitaryOp E) : UnitaryOp E := (second S U).symm.trans U

/-- General paired cancellation estimate from a one-group error bound. -/
theorem paired_estimate {F R : UnitaryOp E} (s : Swaps X S)
    (e : LocalError X S (F.trans R.symm) δ) :
    ‖asMap (pairOp S F) - asMap (pairOp S R)‖ ≤ 4*δ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (by norm_num) e.nonneg) ?_
  intro v
  let w := (second S F).symm v
  have hp : (second S R).symm v = S (R.symm (F (S w))) := by
    apply (second S R).injective
    rw [(second S R).apply_symm_apply]
    change v = S (R (S (S (R.symm (F (S w))))))
    rw [s.invol, R.apply_symm_apply]
    exact ((second S F).apply_symm_apply v).symm
  change ‖F w - R ((second S R).symm v)‖ ≤ 4*δ*‖v‖
  rw [hp, ← R.symm.norm_map (F w - R _), map_sub, R.symm_apply_apply]
  have hc := e.commutator s w
  have hw : ‖w‖ = ‖v‖ := (second S F).symm.norm_map _
  rw [hw] at hc
  exact hc

/-- Equation (19), with δ = 2 ρ^t. W leaves the second group untouched.
The resulting norm bound holds on *all* ports, including initially
occupied auxiliary modes. -/
theorem paired_filter (h : Mixing X Q P ρ) (d : Dilation X W P t)
    (s : Swaps X S) (idle : ∀ x, X.p x = x → W (S x) = S x)
    (z : ℂ) (hz : ‖z‖ = 1) :
    ‖asMap (pairOp S (filterOp X W z hz)) - asMap (pairOp S (Q.phase z hz))‖
      ≤ 8*ρ^t := by
  rw [show (8:ℝ)*ρ^t = 4 * (2*ρ^t) by ring]
  apply paired_estimate s
  constructor
  · exact mul_nonneg (by norm_num) (pow_nonneg h.nonneg _)
  · intro x hx
    rw [LinearIsometryEquiv.trans_apply, ← (Q.phase z hz).norm_map
        ((Q.phase z hz).symm (filterOp X W z hz x) - x), map_sub,
        LinearIsometryEquiv.apply_symm_apply]
    exact filter_bound h d z hz x hx
  · intro x hx
    have hu : Q.p (S x) = 0 := by rw [← h.subX, s.disjoint x hx, map_zero]
    have hq : Q.phase z hz (S x) = S x := by rw [Proj.phase_apply, hu, smul_zero, add_zero]
    have hf : filterOp X W z hz (S x) = S x := by
      change W.symm (X.phase z hz (W (S x))) = S x
      apply W.injective
      rw [W.apply_symm_apply, idle x hx, Proj.phase_apply, s.disjoint x hx, smul_zero, add_zero]
    apply (Q.phase z hz).injective
    rw [LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.apply_symm_apply, hf, hq]

end Walks.Filter

