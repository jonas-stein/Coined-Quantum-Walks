import Mathlib.Data.Complex.Basic
import Mathlib.Tactic.Ring

/-! Exact logical identities for disjoint two-arm star registers. Coordinates
are in the ordered outgoing ports. Universality uses the standard gate-set
theorem separately. -/
namespace Walks.Interactions
noncomputable section
open Complex
open scoped ComplexConjugate

def axis (s t : ℂ) (v : ℂ × ℂ) : ℂ × ℂ :=
  let z := conj s * v.1 + conj t * v.2
  (2*s*z-v.1, 2*t*z-v.2)

def equator (a : ℂ) (v : ℂ × ℂ) := (conj a * v.2, a*v.1)

/-- For q = 1/√2, the equatorial reflection has axis (q,qa). -/
theorem eq_axis (q a : ℂ) (realq : conj q = q) (unitq : 2*q*q = 1)
    (ua : a*conj a = 1) (x y : ℂ) :
    axis q (q*a) (x,y) = equator a (x,y) := by
  simp only [axis,equator,map_mul,realq,Prod.mk.injEq]
  constructor
  · rw [show 2*q*(q*x+q*conj a*y) = (2*q*q)*(x+conj a*y) by ring, unitq]
    ring
  · rw [show 2*(q*a)*(q*x+q*conj a*y) = (2*q*q)*(a*x+(a*conj a)*y) by ring, unitq,ua]
    ring

/-- Axis (cos π/8,-sin π/8) followed by the Y reflection. -/
theorem hadamard (s t q x y : ℂ) (hs : conj s = s) (ht : conj t = t)
    (h₁ : 2*s*s = 1+q) (h₂ : 2*t*t = 1-q) (h₃ : 2*s*t = q) :
    equator I (axis s (-t) (x,y)) = (I*q*(x+y),I*q*(x-y)) := by
  have h : axis s (-t) (x,y) = (q*(x-y),-q*(x+y)) := by
    simp only [axis,hs,ht,map_neg,Prod.mk.injEq]
    constructor
    · rw [show 2*s*(s*x + -t*y) = (2*s*s)*x-(2*s*t)*y by ring,h₁,h₃]
      ring
    · rw [show 2*(-t)*(s*x + -t*y) = (2*t*t)*y-(2*s*t)*x by ring,h₂,h₃]
      ring
  rw [h]
  simp only [equator,conj_I,Prod.mk.injEq]
  constructor <;> ring

/-- Taking a = exp(iπ/8) gives the T gate up to its common phase. -/
theorem phase_pair (a x y : ℂ) (ha : a*conj a = 1) :
    equator a (equator 1 (x,y)) = (conj a*x,conj a*(a^2*y)) := by
  simp only [equator,map_one,one_mul,Prod.mk.injEq,true_and]
  rw [show conj a*(a^2*y) = (a*conj a)*(a*y) by ring,ha,one_mul]

/-- On one-hot basis states the physical gate sees the two logical bits. -/
def rail (i : Bool) : Bool × Bool := (!i, i)
def cz (i j : Bool) : ℂ := if i && j then -1 else 1
theorem occupied_cz (i j : Bool) : cz (rail i).2 (rail j).2 = cz i j := rfl
end
end Walks.Interactions
#print axioms Walks.Interactions.hadamard
#print axioms Walks.Interactions.phase_pair
#print axioms Walks.Interactions.eq_axis
#print axioms Walks.Interactions.occupied_cz
