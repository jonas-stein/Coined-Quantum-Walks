import Walks.TreeCompileCounts

/-! The exact fixed-port lower bound in the same full-qubit circuit
language as the physical compiler. No unary assumption on intermediate
states is made. Each competing gate can preserve the vacuum up to a phase.
Ancilla qubits can be any wires outside the image of the port embedding. -/
noncomputable section
namespace Walks.Compile
open Walks.Cone Walks.Packing Layers
open scoped InnerProductSpace ComplexConjugate
variable {W : Type} [Fintype W] [DecidableEq W] {d : ℕ}

def VacuumGates (ls : List (Round W)) : Prop :=
  ∀ r ∈ ls, ∀ g ∈ r.gates, ∃ z : ℂ, g.u vac = z • vac

def portsOn (a : Fin d ↪ W) : Ports d →ₗ[ℂ] Q W where
  toFun x := ∑ i, x i • ket (a i)
  map_add' x y := by simp [add_smul,Finset.sum_add_distrib]
  map_smul' z x := by simp [Finset.smul_sum,mul_smul]

namespace Cut

theorem vacuum_gates (gs : List (Gate W)) (h : ∀ g ∈ gs, ∃ z : ℂ, g.u vac = z • vac) :
    ∃ z : ℂ, runG gs vac = z • vac := by
  induction gs with
  | nil => exact ⟨1,(one_smul _ _).symm⟩
  | cons g gs ih =>
    obtain ⟨p,hp⟩ := h g (by simp)
    obtain ⟨q,hq⟩ := ih (fun g hg => h _ (List.mem_cons_of_mem _ hg))
    exact ⟨p*q,by rw [runG,LinearIsometryEquiv.trans_apply,hp,map_smul,hq,mul_smul]⟩

theorem vacuum_rounds (ls : List (Round W)) (h : VacuumGates ls) :
    ∃ z : ℂ, run ls vac = z • vac := by
  induction ls with
  | nil => exact ⟨1,(one_smul _ _).symm⟩
  | cons l ls ih =>
    obtain ⟨p,hp⟩ := vacuum_gates _ (h l (by simp))
    obtain ⟨q,hq⟩ := ih (fun r hr => h _ (List.mem_cons_of_mem _ hr))
    exact ⟨p*q,by rw [run,LinearIsometryEquiv.trans_apply,hp,map_smul,hq,mul_smul]⟩

theorem inv_vacuum (ls : List (Round W)) (h : VacuumGates ls) :
    ∃ z : ℂ, run (invert ls) vac = z • vac := by
  obtain ⟨z,hz⟩ := vacuum_rounds ls h
  have hh := invert_undo ls vac
  rw [hz,map_smul] at hh
  have ne : z ≠ 0 := by
    intro he
    rw [he,zero_smul] at hh
    have e := congrArg (fun x : Q W => x zeroBits) hh
    simp [vac] at e
  exact ⟨z⁻¹,(inv_smul_smul₀ ne _).symm.trans (congrArg (fun y : Q W => z⁻¹ • y) hh)⟩

/-- Keeping the distinguished wire in its own backward cone accounts
for the minus one in the midpoint bound. -/
theorem anchored (ls : List (Round W)) (q : W) :
    ∃ T : Finset W, q ∈ T ∧ T.card ≤ 2^ls.length ∧ Local T (back (run ls) (P q)) := by
  induction ls with
  | nil =>
    have e : back (run ([] : List (Round W))) (P q) = P q := by
      apply LinearMap.ext
      intro
      rfl
    rw [e]
    exact ⟨{q},by simp,by simp,.p (by simp)⟩
  | cons l ls ih =>
    obtain ⟨T,ht,hc,hl⟩ := ih
    refine ⟨enlarge l T,Finset.mem_union_left _ ht,?_,?_⟩
    · rw [List.length_cons,pow_succ]
      exact (double_card l T).trans (Nat.mul_le_mul_right _ hc)
    · have e : back (run (l::ls)) (P q) = back (runG l.gates) (back (run ls) (P q)) := by
        apply LinearMap.ext
        intro
        rfl
      rw [e]
      exact runG_support l T l.gates (fun _ x => x) (hl.mono Finset.subset_union_left)

theorem projection (ls : List (Round W)) (hv : ∃ z : ℂ, run ls vac = z • vac) (q : W) :
    ∃ T : Finset W, q ∈ T ∧ T.card ≤ 2^ls.length ∧
      ∀ i, i ∉ T → P q (run ls (ket i)) = 0 := by
  obtain ⟨T,ht,hc,hl⟩ := anchored ls q
  obtain ⟨z,hz⟩ := hv
  refine ⟨T,ht,hc,?_⟩
  intro i hi
  have h₀ : P q vac = (0 : Q W) := by
    apply PiLp.ext
    intro x
    by_cases h : x = zeroBits
    · subst x
      simp [P,zeroBits]
    · simp [P,vac,EuclideanSpace.single_apply,h]
  have hb : back (run ls) (P q) vac = 0 := by rw [back_ap,hz,map_smul,h₀,smul_zero,map_zero]
  have eq : back (run ls) (P q) (X i vac) = X i (back (run ls) (P q) vac) :=
    DFunLike.congr_fun (hl.disj (Local.x (Finset.mem_singleton_self i))
      (Finset.disjoint_singleton_right.mpr hi)).eq vac
  rw [ketX,hb,map_zero,back_ap] at eq
  apply (run ls).symm.injective
  rwa [map_zero]

theorem some_projection (v : Q W) (h : ∀ z : ℂ, v ≠ z • vac) :
    ∃ q, P q v ≠ 0 := by
  by_contra! hz
  apply h (v zeroBits)
  apply PiLp.ext
  intro x
  by_cases hx : x = zeroBits
  · subst x
    simp [vac]
  obtain ⟨q,hq⟩ : ∃ q, x q = true := by
    by_contra! hh
    exact hx (funext fun q => Bool.eq_false_iff.mpr (hh q))
  have eq := congrArg (fun y : Q W => y x) (hz q)
  simpa [P,hq,vac,EuclideanSpace.single_apply,hx] using eq

theorem ports_on (a : Fin d ↪ W) (s : Ports d) (i : Fin d) :
    portsOn a s (singleBit (a i)) = s i := by
  have he : ⟪ket (a i),portsOn a s⟫_ℂ = s i := by
    change ⟪ket (a i),∑ j, s j • ket (a j)⟫_ℂ = s i
    rw [inner_sum]
    simp only [inner_smul_right,inner_kets,a.injective.eq_iff,mul_ite,mul_zero,mul_one,
      Finset.sum_ite_eq,Finset.mem_univ,if_true]
  simpa [ket,EuclideanSpace.inner_single_left] using he

theorem ports_basis (a : Fin d ↪ W) (i : Fin d) :
    portsOn a (EuclideanSpace.single i (1:ℂ)) = ket (a i) := by
  simp [portsOn,EuclideanSpace.single_apply]

theorem column (a : Fin d ↪ W) (s : Ports d) (hu : ‖s‖ = 1) (ls : List (Round W))
    (h : ∀ x, run ls (portsOn a x) = portsOn a (Path.reflection s hu x)) (i : Fin d) :
    run ls (ket (a i)) = (2 * conj (s i)) • portsOn a s - ket (a i) := by
  have hh := h (EuclideanSpace.single i (1:ℂ))
  rw [ports_basis,Path.reflection_apply,map_sub,map_smul,map_smul,ports_basis] at hh
  simpa [EuclideanSpace.inner_single_right,mul_smul] using hh

end Cut

theorem physical_fixed_cut (a : Fin d ↪ W) (s : Ports d) (hu : ‖s‖ = 1)
    (hs : ∀ i, s i ≠ 0) (hd : 0 < d)
    (ls : List (Round W)) (hv : VacuumGates ls)
    (act : ∀ x, run ls (portsOn a x) = portsOn a (Path.reflection s hu x))
    (k : ℕ) (hk : k ≤ ls.length) : d + 1 ≤ 2^k + 2^(ls.length-k) := by
  let L := ls.take k
  let R := ls.drop k
  have he : L ++ R = ls := List.take_append_drop k ls
  have hL : L.length = k := by simp [L,Nat.min_eq_left hk]
  have hR : R.length = ls.length-k := by simp [R]
  rw [← he] at hv
  have vL : VacuumGates L := fun r hr => hv _ (List.mem_append_left _ hr)
  have vR : VacuumGates R := fun r hr => hv _ (List.mem_append_right _ hr)
  let v := run (invert R) (portsOn a s)
  have nz (z : ℂ) : v ≠ z • vac := by
    intro hz
    have e : run R v = portsOn a s := by
      unfold v
      obtain ⟨x,hx⟩ := (run R).surjective (portsOn a s)
      rw [← hx,invert_undo]
    obtain ⟨w,hw⟩ := Cut.vacuum_rounds R vR
    rw [hz,map_smul,hw] at e
    let j : Fin d := ⟨0,hd⟩
    have ne : singleBit (a j) ≠ zeroBits := by
      intro hh
      have hh' : singleBit (a j) (a j) = true := by simp
      rw [hh] at hh'
      contradiction
    have eq := congrArg (fun x : Q W => x (singleBit (a j))) e
    apply hs j
    simpa [Cut.ports_on,vac,EuclideanSpace.single_apply,ne] using eq.symm
  obtain ⟨q,hq⟩ := Cut.some_projection v nz
  obtain ⟨S,qs,hS,ps⟩ := Cut.projection L (Cut.vacuum_rounds L vL) q
  obtain ⟨T,qt,hT,pt⟩ := Cut.projection (invert R) (Cut.inv_vacuum R vR) q
  rw [hL] at hS
  rw [invert_length,hR] at hT
  have cover (i : Fin d) : a i ∈ S ∪ T := by
    by_contra hi
    rw [Finset.mem_union,not_or] at hi
    have e := Cut.column a s hu ls act i
    rw [← he,append_run] at e
    have e' := congrArg (run (invert R)) e
    rw [invert_undo,map_sub,map_smul] at e'
    have h := ps _ hi.1
    rw [e',map_sub,map_smul,pt _ hi.2,sub_zero] at h
    exact (smul_ne_zero (show (2:ℂ)*conj (s i) ≠ 0 from
      mul_ne_zero (by norm_num) (by simpa using hs i)) hq) h
  have hc : d ≤ (S ∪ T).card := by
    simpa using (Finset.card_le_card_of_injOn (s := Finset.univ) (t := S ∪ T)
      a (fun i _ => cover i) a.injective.injOn)
  have hi : 0 < (S ∩ T).card := Finset.card_pos.mpr ⟨q,Finset.mem_inter.mpr ⟨qs,qt⟩⟩
  have := Finset.card_union_add_card_inter S T
  omega

theorem physical_midpoint (a : Fin d ↪ W) (s : Ports d) (hu : ‖s‖ = 1)
    (hs : ∀ i, s i ≠ 0) (hd : 0 < d)
    (ls : List (Round W)) (hv : VacuumGates ls)
    (act : ∀ x, run ls (portsOn a x) = portsOn a (Path.reflection s hu x)) :
    d ≤ 2^(ls.length/2) + 2^((ls.length+1)/2) - 1 := by
  have hh := physical_fixed_cut a s hu hs hd ls hv act (ls.length/2) (by omega)
  rw [show ls.length - ls.length/2 = (ls.length+1)/2 by omega] at hh
  omega

theorem physical_power (a : Fin d ↪ W) (s : Ports d) (hu : ‖s‖ = 1)
    (hs : ∀ i, s i ≠ 0) (h : ℕ) (hd : d = 2^h)
    (ls : List (Round W)) (hv : VacuumGates ls)
    (act : ∀ x, run ls (portsOn a x) = portsOn a (Path.reflection s hu x)) :
    2*h-1 ≤ ls.length := by
  cases h with
  | zero => omega
  | succ h =>
    by_contra ht
    have a := physical_midpoint a s hu hs (by rw [hd]; positivity) ls hv act
    have e1 : 2^(ls.length/2) ≤ 2^h := Nat.pow_le_pow_right (by decide) (by omega)
    have e2 : 2^((ls.length+1)/2) ≤ 2^h := Nat.pow_le_pow_right (by decide) (by omega)
    have hpos : 0 < 2^h := by positivity
    rw [pow_succ] at hd
    omega

/-- The matching upper and lower bounds for the same qubit circuit language. -/
theorem power_optimal (s : Ports d) (hu : ‖s‖ = 1) (hs : ∀ i, s i ≠ 0)
    (h : ℕ) (hd : d = 2^h) :
    ∃ ls : List (Round (Fin d)), ls.length = 2*h-1 ∧ VacuumGates ls ∧
      (∀ r ∈ ls, r.gates.Pairwise (fun i j => Disjoint i.sites j.sites)) ∧
      (∀ x, run ls (portsOn (Function.Embedding.refl _) x) =
        portsOn (Function.Embedding.refl _) (Path.reflection s hu x)) ∧
      ∀ (I : Type) [Fintype I] [DecidableEq I] (a : Fin d ↪ I) (rs : List (Round I)),
        VacuumGates rs →
        (∀ x, run rs (portsOn a x) = portsOn a (Path.reflection s hu x)) →
        ls.length ≤ rs.length := by
  have hp : 0 < d := by rw [hd]; positivity
  obtain ⟨ls,ld,_,_,_,dis,hv,act⟩ := exact_physical s hu hp
  have e := Axis.height_clog (show 0 < (d:ℝ) by positivity)
  rw [Nat.ceil_natCast] at e
  have ce : Nat.clog 2 d = h := by rw [hd,Nat.clog_pow _ _ (by decide)]
  rw [← e,ce] at ld
  refine ⟨ls,ld,?_,dis,act,?_⟩
  · intro l hl g hg
    exact ⟨1,by rw [hv l hl g hg,one_smul]⟩
  · intro I _ _ a rs vk act'
    rw [ld]
    exact physical_power a s hu hs h hd rs vk act'

end Walks.Compile
