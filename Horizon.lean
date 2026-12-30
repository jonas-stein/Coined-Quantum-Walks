import Walks.EndToEnd

/-!
Physical schedules for a prescribed final time. Each step may use a different
unitary and have its own budget. The compiler constructs one list of legal
rounds. Error is measured in the full physical output and hence covers leakage.
The star construction gives a family of revivals that obstructs per-instance lower
bounds obtained by multiplying a one-step bound by the horizon. Two swap
layers suffice even for non-involutive shifts on an odd number of arcs.
-/

noncomputable section
namespace Walks.Compile

open Walks.Cone Walks.Composition Walks.Packing Walks.Filter Walks.Resources
open scoped InnerProductSpace

section Schedules
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {W : Type} [Fintype W] [DecidableEq W]

/-- Every step may have its own unitary, layer, gate and error budgets. -/
theorem schedule_physical (J : H →ₗᵢ[ℂ] Q W) (U : ℕ → UnitaryOp H)
    (T : ℕ) (D g : ℕ → ℕ) (e : ℕ → ℝ)
    (h : ∀ t < T, ∃ ls : List (Round W), ls.length ≤ D t ∧ gateCount ls ≤ g t ∧
      (∀ r ∈ ls, r.gates.Pairwise (fun i j => Disjoint i.sites j.sites)) ∧
      ‖defect J (run ls) (U t)‖ ≤ e t) :
    ∃ ls : List (Round W), ls.length ≤ ∑ t ∈ Finset.range T, D t ∧
      gateCount ls ≤ ∑ t ∈ Finset.range T, g t ∧
      (∀ r ∈ ls, r.gates.Pairwise (fun i j => Disjoint i.sites j.sites)) ∧
      ‖defect J (run ls) (steps U T)‖ ≤ ∑ t ∈ Finset.range T, e t := by
  induction T with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty]
    refine ⟨[],le_rfl,le_rfl,by simp, (encoded_bound le_rfl).mpr ?_⟩
    intro x
    change ‖J x - J x‖ ≤ (0:ℝ) * ‖x‖
    simp
  | succ n ih =>
    obtain ⟨a,da,ga,pa,ea⟩ := ih (fun t ht => h t (by omega))
    obtain ⟨b,db,gb,pb,eb⟩ := h n (Nat.lt_succ_self _)
    simp only [Finset.sum_range_succ]
    refine ⟨a ++ b, ?_, ?_, ?_, ?_⟩
    · rw [List.length_append]
      exact Nat.add_le_add da db
    · rw [Layers.append_count]
      exact Nat.add_le_add ga gb
    · intro r hr
      exact (List.mem_append.mp hr).elim (pa r) (pb r)
    · have ha := (norm_nonneg _).trans ea
      have hb := (norm_nonneg _).trans eb
      apply (encoded_bound (add_nonneg ha hb)).mpr
      intro x
      rw [Layers.append_run,steps,LinearIsometryEquiv.trans_apply,add_mul]
      have tri := dist_triangle (run b (run a (J x))) (run b (J (steps U n x)))
        (J (U n (steps U n x)))
      simp only [dist_eq_norm,norm_diff] at tri
      refine tri.trans (add_le_add ((encoded_bound ha).mp ea x) ?_)
      simpa only [LinearIsometryEquiv.norm_map] using (encoded_bound hb).mp eb (steps U n x)

/-- A time-varying sequence with uniform upper bounds on each step. -/
theorem horizon_physical (J : H →ₗᵢ[ℂ] Q W) (U : ℕ → UnitaryOp H) (T D g : ℕ) (ε : ℝ)
    (h : ∀ t < T, ∃ ls : List (Round W), ls.length ≤ D ∧ gateCount ls ≤ g ∧
      (∀ r ∈ ls, r.gates.Pairwise (fun i j => Disjoint i.sites j.sites)) ∧
      ‖defect J (run ls) (U t)‖ ≤ ε) :
    ∃ ls : List (Round W), ls.length ≤ T * D ∧ gateCount ls ≤ T * g ∧
      (∀ r ∈ ls, r.gates.Pairwise (fun i j => Disjoint i.sites j.sites)) ∧
      ‖defect J (run ls) (steps U T)‖ ≤ (T : ℝ) * ε := by
  simpa using schedule_physical J U T (fun _ => D) (fun _ => g) (fun _ => ε) h

/-- Exact implementation, including the clean workspace condition encoded by J. -/
theorem horizon_physical_exact (J : H →ₗᵢ[ℂ] Q W) (U : ℕ → UnitaryOp H) (T D g : ℕ)
    (h : ∀ t < T, ∃ ls : List (Round W), ls.length ≤ D ∧ gateCount ls ≤ g ∧
      (∀ r ∈ ls, r.gates.Pairwise (fun i j => Disjoint i.sites j.sites)) ∧
      ∀ x, run ls (J x) = J (U t x)) :
    ∃ ls : List (Round W), ls.length ≤ T * D ∧ gateCount ls ≤ T * g ∧
      (∀ r ∈ ls, r.gates.Pairwise (fun i j => Disjoint i.sites j.sites)) ∧
      ∀ x, run ls (J x) = J (steps U T x) := by
  have he (t : ℕ) (ht : t < T) : ∃ ls : List (Round W), ls.length ≤ D ∧ gateCount ls ≤ g ∧
      (∀ r ∈ ls, r.gates.Pairwise (fun i j => Disjoint i.sites j.sites)) ∧
      ‖defect J (run ls) (U t)‖ ≤ 0 := by
    obtain ⟨ls,ld,lg,dis,act⟩ := h t ht
    exact ⟨ls,ld,lg,dis,(encoded_bound le_rfl).mpr (by intro x; simp [act])⟩
  obtain ⟨ls,ld,lg,dis,err⟩ := horizon_physical J U T D g 0 he
  rw [mul_zero] at err
  refine ⟨ls,ld,lg,dis,?_⟩
  intro x
  have hx := (encoded_bound le_rfl).mp err x
  rw [zero_mul] at hx
  exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hx (norm_nonneg _)))

end Schedules

section Reflections
variable {V : Type} [Fintype V] [DecidableEq V] {deg : V → ℕ}
  {M Δ T : ℕ} {ε κ : ℝ}

/-- The exact tree and the shift for any number of steps. Axes and shifts may vary. -/
theorem exact_walk_horizon (T : ℕ) (hd : ∀ v, 0 < deg v) (hm : ∀ v, deg v ≤ Δ)
    (edges : ∑ v, deg v = 2*M) (p : ℕ → Equiv.Perm (Arc deg))
    (hp : ∀ t < T, Function.Involutive (p t))
    (s : ℕ → ∀ v, Ports (deg v)) (hu : ∀ t v, ‖s t v‖ = 1) :
    ∃ ls : List (Round (Arc deg)), ls.length ≤ T * max 1 (2 * height Δ) ∧
      gateCount ls ≤ T * (7*M) ∧
      (∀ r ∈ ls, r.gates.Pairwise (fun i j => Disjoint i.sites j.sites)) ∧
      ∀ x, run ls (arcCode deg x) = arcCode deg
        (steps (fun t => step (shift (p t)) (fun v => Path.reflection (s t v) (hu t v))) T x) := by
  apply horizon_physical_exact
  intro t ht
  obtain ⟨ls,ld,_,lg,dis,_,act⟩ :=
    exact_step_physical hd hm edges (p t) (hp t ht) (s t) (hu t)
  exact ⟨ls,ld,lg,dis,act⟩

/-- Final coherent error ε from per-step tolerance ε/T. No additional wires. -/
theorem approximate_walk_horizon (ht : 0 < T)
    (hd : ∀ v, 0 < deg v) (hm : ∀ v, deg v ≤ Δ)
    (edges : ∑ v, deg v = 2*M) (p : ℕ → Equiv.Perm (Arc deg))
    (hp : ∀ t < T, Function.Involutive (p t))
    (he : 0 < ε) (hs : ε ≤ 1/4) (hk : 1 ≤ κ)
    (s : ℕ → ∀ v, Ports (deg v)) (hu : ∀ t v, ‖s t v‖ = 1)
    (bound : ∀ t < T, ∀ v i, (deg v:ℝ)*‖s t v i‖^2 ≤ κ) :
    ∃ ls : List (Round (Arc deg)),
      ls.length ≤ T * (2840 + 564 * height (min (Δ:ℝ) (κ/(ε/T)^2))) ∧
      gateCount ls ≤ T * (49*M) ∧
      (∀ r ∈ ls, r.gates.Pairwise (fun i j => Disjoint i.sites j.sites)) ∧
      ‖defect (arcCode deg) (run ls)
        (steps (fun t => step (shift (p t)) (fun v => Path.reflection (s t v) (hu t v))) T)‖ ≤ ε := by
  have ht' : (1:ℝ) ≤ T := by exact_mod_cast ht
  have he' : 0 < ε / T := by positivity
  have hs' : ε / T ≤ 1/4 := (div_le_self he.le ht').trans hs
  have ht0 : (T:ℝ) ≠ 0 := by positivity
  have upper := horizon_physical (arcCode deg)
    (fun t => step (shift (p t)) (fun v => Path.reflection (s t v) (hu t v))) T
    (2840 + 564 * height (min (Δ:ℝ) (κ/(ε/T)^2))) (49*M) (ε/T) (by
      intro t htt
      obtain ⟨ls,_,_,ld,_,lg,dis,_,_,_,err⟩ := walk_physical hd hm edges
        (p t) (hp t htt) he' hs' hk (s t) (hu t) (bound t htt)
      exact ⟨ls,ld,lg,dis,err⟩)
  rwa [mul_div_cancel₀ _ ht0] at upper

end Reflections

section Isolated
variable {V : Type} [Fintype V] [DecidableEq V] {deg : V → ℕ}
  {M Δ T : ℕ} {ε κ : ℝ}

/-- The unique empty-port action at an isolated vertex. No normalization
or coin invocation is needed at such a vertex. -/
def reflectionOrEmpty {d : ℕ} (s : Ports d) (hu : 0 < d → ‖s‖ = 1) :
    UnitaryOp (Ports d) :=
  if h : 0 < d then Path.reflection s (hu h) else LinearIsometryEquiv.refl ℂ _

theorem exact_horizon_all_degrees (T : ℕ) (hm : ∀ v, deg v ≤ Δ)
    (edges : ∑ v, deg v = 2*M) (p : ℕ → Equiv.Perm (Arc deg))
    (hp : ∀ t < T, Function.Involutive (p t))
    (s : ℕ → ∀ v, Ports (deg v)) (hu : ∀ t v, 0 < deg v → ‖s t v‖ = 1) :
    ∃ ls : List (Round (Arc deg)), ls.length ≤ T * max 1 (2 * height Δ) ∧
      gateCount ls ≤ T * (7*M) ∧
      (∀ r ∈ ls, r.gates.Pairwise (fun i j => Disjoint i.sites j.sites)) ∧
      ∀ x, run ls (arcCode deg x) = arcCode deg
        (steps (fun t => step (shift (p t)) (fun v => reflectionOrEmpty (s t v) (hu t v))) T x) := by
  apply horizon_physical_exact
  intro t ht
  let D := 2 * height Δ - 1
  let g := fun v => (2 * deg v - 3) + (deg v - 2)
  let F : Coins deg := fun v => reflectionOrEmpty (s t v) (hu t v)
  have loc (v : V) : Realize Finset.univ D (g v) (Axis.act (F v)) := by
    by_cases h : 0 < deg v
    · simp only [F,reflectionOrEmpty,dif_pos h]
      have hmon := height_mono (by exact_mod_cast h : (0:ℝ) < deg v)
        (by exact_mod_cast hm v : (deg v:ℝ) ≤ Δ)
      exact (exact_local_compile (s t v) (hu t v h) h).weaken
        (Finset.subset_univ _) (by unfold D; omega) le_rfl
    · simp only [F,reflectionOrEmpty,dif_neg h]
      exact Realize.nil.weaken (Finset.empty_subset _) (Nat.zero_le _) (Nat.zero_le _)
  obtain ⟨ls,ld,lg,dis,_,act⟩ := graph_physical F (fun _ => D) g loc (p t) (hp t ht) edges
  have sm : (Finset.univ.sup fun _ : V => D) ≤ D := Finset.sup_le fun _ _ => le_rfl
  have dcap : D+1 ≤ max 1 (2 * height Δ) := by unfold D; omega
  exact ⟨ls,ld.trans ((Nat.add_le_add_right sm 1).trans dcap),
    lg.trans (exact_step_size edges),dis,act⟩

private theorem approximate_all_degrees_local {d : ℕ} (hm : d ≤ Δ)
    (he : 0 < ε) (hs : ε ≤ 1/4) (hk : 1 ≤ κ)
    (s : Ports d) (hu : 0 < d → ‖s‖ = 1)
    (bound : ∀ i, (d:ℝ)*‖s i‖^2 ≤ κ) :
    ∃ U : UnitaryOp (Ports d),
      Realize Finset.univ (2839 + 564 * height (min (Δ:ℝ) (κ/ε^2)))
        (coinSize d κ ε) (Axis.act U) ∧ ‖asMap U - asMap (reflectionOrEmpty s hu)‖ ≤ ε := by
  by_cases hd : 0 < d
  · obtain ⟨U,cost,err⟩ := row hd he hs hk s (hu hd) bound
    have hpos : (0:ℝ) < d := by exact_mod_cast hd
    have hk' : 0 < κ := by linarith
    have hmon : min (d:ℝ) (κ/ε^2) ≤ min (Δ:ℝ) (κ/ε^2) :=
      min_le_min (by exact_mod_cast hm) le_rfl
    have hhh := height_mono (by positivity) hmon
    have dd := logarithmic_budget hd hk he hs
    refine ⟨U, cost.weaken (Finset.subset_univ _) (by omega) le_rfl, ?_⟩
    simpa only [reflectionOrEmpty,dif_pos hd] using err
  · refine ⟨reflectionOrEmpty s hu,?_,by simpa using he.le⟩
    simp only [reflectionOrEmpty,dif_neg hd]
    exact Realize.nil.weaken (Finset.empty_subset _) (Nat.zero_le _) (Nat.zero_le _)

/-- Time-dependent reflection walks with isolated vertices explicitly allowed. -/
theorem approximate_horizon_all_degrees (ht : 0 < T)
    (hm : ∀ v, deg v ≤ Δ) (edges : ∑ v, deg v = 2*M)
    (p : ℕ → Equiv.Perm (Arc deg)) (hp : ∀ t < T, Function.Involutive (p t))
    (he : 0 < ε) (hs : ε ≤ 1/4) (hk : 1 ≤ κ)
    (s : ℕ → ∀ v, Ports (deg v)) (hu : ∀ t v, 0 < deg v → ‖s t v‖ = 1)
    (bound : ∀ t < T, ∀ v i, (deg v:ℝ)*‖s t v i‖^2 ≤ κ) :
    ∃ ls : List (Round (Arc deg)),
      ls.length ≤ T * (2840 + 564 * height (min (Δ:ℝ) (κ/(ε/T)^2))) ∧
      gateCount ls ≤ T * (49*M) ∧
      (∀ r ∈ ls, r.gates.Pairwise (fun i j => Disjoint i.sites j.sites)) ∧
      ‖defect (arcCode deg) (run ls)
        (steps (fun t => step (shift (p t))
          (fun v => reflectionOrEmpty (s t v) (hu t v))) T)‖ ≤ ε := by
  have ht' : (1:ℝ) ≤ T := by exact_mod_cast ht
  have he' : 0 < ε / T := by positivity
  have hs' : ε / T ≤ 1/4 := (div_le_self he.le ht').trans hs
  have ht0 : (T:ℝ) ≠ 0 := by positivity
  let D := 2839 + 564 * height (min (Δ:ℝ) (κ/(ε/T)^2))
  have upper := horizon_physical (arcCode deg)
    (fun t => step (shift (p t)) (fun v => reflectionOrEmpty (s t v) (hu t v))) T
    (2840 + 564 * height (min (Δ:ℝ) (κ/(ε/T)^2))) (49*M) (ε/T) (by
      intro t htt
      choose U cost err using fun v =>
        approximate_all_degrees_local (hm v) he' hs' hk (s t v) (hu t v) (bound t htt v)
      obtain ⟨ls,ld,lg,dis,_,_,cert⟩ := graph_physical_error U
        (fun v => reflectionOrEmpty (s t v) (hu t v)) (fun _ => D)
        (fun v => coinSize (deg v) κ (ε/T)) cost (p t) (hp t htt) edges he'.le err
      have sm : (Finset.univ.sup fun _ : V => D) ≤ D := Finset.sup_le fun _ _ => le_rfl
      refine ⟨ls,ld.trans ((Nat.add_le_add_right sm 1).trans ?_),
        lg.trans (step_size deg M edges hk _),dis,cert⟩
      unfold D
      omega)
  rwa [mul_div_cancel₀ _ ht0] at upper

end Isolated

section Star
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The two blocks are the center-to-leaf amplitudes and leaf-to-center
amplitudes, in matching edge order. Each degree-one reflection is identity. -/
def starStep (s : H) (hs : ‖s‖ = 1) (x : H × H) : H × H :=
  (x.2, Path.reflection s hs x.1)

theorem reflection_twice (s : H) (hs : ‖s‖ = 1) (x : H) :
    Path.reflection s hs (Path.reflection s hs x) = x := by
  rw [Path.reflection_apply,Path.reflection_apply]
  have h : ⟪s,s⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K,hs]; simp
  rw [inner_sub_right,inner_smul_right,inner_smul_right,h]
  have a : (2:ℂ) * (⟪s,x⟫_ℂ * 1) - ⟪s,x⟫_ℂ = ⟪s,x⟫_ℂ := by ring
  rw [a,sub_sub_cancel]

theorem star_four (s : H) (hs : ‖s‖ = 1) :
    (starStep s hs)^[4] = id := by
  funext x
  change (Path.reflection s hs (Path.reflection s hs x.1),
    Path.reflection s hs (Path.reflection s hs x.2)) = x
  rw [reflection_twice,reflection_twice]

theorem star_four_mul (s : H) (hs : ‖s‖ = 1) (k : ℕ) :
    (starStep s hs)^[4*k] = id := by
  rw [Function.iterate_mul,star_four,Function.iterate_id]

end Star

section StarArcs

/-- Center `none`, leaves `some i`, with one port on every leaf. -/
def starDeg (d : ℕ) : Option (Fin d) → ℕ
  | none => d
  | some _ => 1

variable {d : ℕ}

def starReverse : Arc (starDeg d) → Arc (starDeg d)
  | ⟨none,i⟩ => ⟨some i,(0 : Fin 1)⟩
  | ⟨some i,_⟩ => ⟨none,i⟩

theorem starReverse_involutive : Function.Involutive (@starReverse d) := by
  rintro ⟨_ | i,j⟩
  · rfl
  · change (⟨some i,(0 : Fin 1)⟩ : Arc (starDeg d)) = ⟨some i,j⟩
    have hj : j = (0 : Fin 1) := @Subsingleton.elim (Fin 1) _ j 0
    rw [hj]

def starFlip (d : ℕ) : Equiv.Perm (Arc (starDeg d)) :=
  ⟨starReverse,starReverse,starReverse_involutive,starReverse_involutive⟩

def starCoin (s : Ports d) (hs : ‖s‖ = 1) : Coins (starDeg d)
  | none => Path.reflection s hs
  | some _ => LinearIsometryEquiv.refl ℂ _

def starBlocks (x : Space (starDeg d)) : Ports d × Ports d :=
  (x none,(WithLp.equiv 2 _).symm fun i => x (some i) (0 : Fin 1))

theorem starBlocks_injective : Function.Injective (@starBlocks d) := by
  intro x y heq
  apply PiLp.ext
  rintro (_ | i)
  · exact congrArg Prod.fst heq
  · apply PiLp.ext
    intro j
    have hj : j = (0 : Fin 1) := @Subsingleton.elim (Fin 1) _ j 0
    rw [hj]
    exact congrArg (fun z : Ports d × Ports d => z.2 i) heq

theorem starBlocks_step (s : Ports d) (hs : ‖s‖ = 1) (x : Space (starDeg d)) :
    starBlocks (step (shift (starFlip d)) (starCoin s hs) x) =
      starStep s hs (starBlocks x) := rfl

theorem starBlocks_steps (s : Ports d) (hs : ‖s‖ = 1) (T : ℕ) (x : Space (starDeg d)) :
    starBlocks (steps (fun _ => step (shift (starFlip d)) (starCoin s hs)) T x) =
      (starStep s hs)^[T] (starBlocks x) := by
  induction T with
  | zero => rfl
  | succ n ih =>
    rw [steps,LinearIsometryEquiv.trans_apply,starBlocks_step,ih,Function.iterate_succ_apply']

/-- For every collection of unit axes on a fixed star, the empty circuit
implements the final action exactly at every multiple of four steps. -/
theorem star_physical_empty (s : ∀ v, Ports (starDeg d v)) (hs : ∀ v, ‖s v‖ = 1)
    (k : ℕ) (x : Space (starDeg d)) :
    run [] (arcCode (starDeg d) x) = arcCode (starDeg d)
      (steps (fun _ => step (shift (starFlip d))
        (fun v => Path.reflection (s v) (hs v))) (4*k) x) := by
  have coins : (fun v => Path.reflection (s v) (hs v)) = starCoin (s none) (hs none) := by
    funext v
    cases v with
    | none => rfl
    | some i => exact Grover.singleton (s (some i)) (hs (some i))
  rw [coins]
  apply congrArg (arcCode (starDeg d))
  apply starBlocks_injective
  rw [starBlocks_steps,star_four_mul]
  rfl

end StarArcs

section Routing

/-- Two involutions realize any fixed permutation. Choose one origin per
orbit. On integer coordinates, reflect about zero and then about one half.
The calculation is independent of the chosen representative of a coordinate. -/
theorem permutation_two_involutions {I : Type} (p : Equiv.Perm I) :
    ∃ f g : I → I, Function.Involutive f ∧ Function.Involutive g ∧ ∀ x, f (g x) = p x := by
  let orb (x : I) := {y | ∃ n : ℤ, (p^n) x = y}
  have eq (x : I) (k : ℤ) : orb ((p ^ k) x) = orb x := by
    ext y
    constructor
    · rintro ⟨n,hn⟩
      exact ⟨n+k,by rw [zpow_add]; exact hn⟩
    · rintro ⟨n,hn⟩
      refine ⟨n-k,?_⟩
      change ((p ^ (n-k)) * (p ^ k)) x = y
      rw [← zpow_add,sub_add_cancel,hn]
  have nn (x : I) : (orb x).Nonempty := ⟨x,0,by simp⟩
  let base (A : {s : Set I // s.Nonempty}) := Classical.choose A.property
  let b (x : I) := base ⟨orb x,nn x⟩
  have inv (x : I) (k : ℤ) : b ((p^k) x) = b x :=
    congrArg base (Subtype.ext (eq x k))
  have reach (x : I) : ∃ m : ℤ, (p^m) (b x) = x := by
    obtain ⟨k,hk⟩ : ∃ k : ℤ, (p^k) x = b x := Classical.choose_spec (nn x)
    refine ⟨-k,?_⟩
    rw [← hk,zpow_neg]
    exact (p^k).symm_apply_apply x
  choose a ha using reach
  let f (r : ℤ) (x : I) := (p ^ (r - a x)) (b x)
  have eval (r m : ℤ) (x : I) : f r ((p^m) (b x)) = (p ^ (r-m)) (b x) := by
    let y := (p^m) (b x)
    have byx : b y = b x := by
      have hh := inv (b x) (a x)
      rw [ha] at hh
      exact (inv (b x) m).trans hh.symm
    have lhs : (p ^ a y) (b x) = (p^m) (b x) := by
      rw [← byx,ha]
      exact congrArg (p ^ m) byx.symm
    change (p^(r-a y)) (b y) = _
    rw [byx]
    have h := congrArg (p ^ (r - a y - m)) lhs
    change (p ^ (r - a y - m) * p ^ a y) (b x) = (p ^ (r - a y - m) * p ^ m) (b x) at h
    rw [← zpow_add,← zpow_add,show r-a y-m+a y = r-m by omega, sub_add_cancel] at h
    exact h.symm
  have hf (r : ℤ) : Function.Involutive (f r) := by
    intro x
    change f r ((p^(r-a x)) (b x)) = x
    rw [eval,sub_sub_cancel,ha]
  refine ⟨f 1,f 0,hf 1,hf 0,?_⟩
  intro x
  change f 1 ((p^(0-a x)) (b x)) = p x
  rw [eval,show 1-(0-a x) = 1+a x by omega,zpow_add,zpow_one]
  exact congrArg p (ha x)

variable {V : Type} [Fintype V] [DecidableEq V] {deg : V → ℕ}

/-- An arbitrary arc permutation costs at most two swap layers. -/
theorem permutation_step_physical (F : Coins deg) (D G : V → ℕ)
    (h : ∀ v, Realize Finset.univ (D v) (G v) (Axis.act (F v)))
    (p : Equiv.Perm (Arc deg)) :
    ∃ ls : List (Round (Arc deg)), ls.length ≤ Finset.univ.sup D + 2 ∧
      gateCount ls ≤ (∑ v, G v) + ∑ v, deg v ∧
      (∀ r ∈ ls, r.gates.Pairwise (fun i j => Disjoint i.sites j.sites)) ∧
      run ls vac = vac ∧
      ∀ x, run ls (arcCode deg x) = arcCode deg (step (shift p) F x) := by
  obtain ⟨f,g,hf,hg,fg⟩ := permutation_two_involutions p.symm
  have hs := (involution Finset.univ f hf (by simp)).seq (involution Finset.univ g hg (by simp))
  have hc : (Finset.univ : Finset (Arc deg)).card = ∑ v, deg v := by
    simp [Arc,Fintype.card_sigma]
  have e : ((fun x i => x (g i)) ∘ (fun x i => x (f i))) ∘ arcAct (rows F) =
      arcAct (step (shift p) F) := by
    funext x i
    change amplitude (rows F (toSpace x)) (f (g i)) = amplitude (rows F (toSpace x)) (p.symm i)
    rw [fg]
  have r := (rows_compile F D G h).seq hs
  rw [e,hc] at r
  exact (r.weaken (Finset.subset_univ _) le_rfl (show _ ≤ (∑ v, G v) + ∑ v, deg v by omega)).onArcs


/-- Repeated implementation for time-dependent coins and arbitrary permutation
shifts, without a parity condition on the number of arcs. -/
theorem permutation_horizon (T : ℕ) (p : ℕ → Equiv.Perm (Arc deg))
    (F : ℕ → Coins deg) (D G : V → ℕ)
    (h : ∀ t < T, ∀ v, Realize Finset.univ (D v) (G v) (Axis.act (F t v))) :
    ∃ ls : List (Round (Arc deg)), ls.length ≤ T * (Finset.univ.sup D + 2) ∧
      gateCount ls ≤ T * ((∑ v, G v) + ∑ v, deg v) ∧
      (∀ r ∈ ls, r.gates.Pairwise (fun i j => Disjoint i.sites j.sites)) ∧
      ∀ x, run ls (arcCode deg x) =
        arcCode deg (steps (fun t => step (shift (p t)) (F t)) T x) := by
  apply horizon_physical_exact
  intro t ht
  obtain ⟨ls,ld,lg,dis,_,act⟩ := permutation_step_physical (F t) D G (h t ht) (p t)
  exact ⟨ls,ld,lg,dis,act⟩

/-- Explicit exact reflection bound with arbitrary shifts, including directed
graphs, and without any auxiliary wires. -/
theorem exact_horizon_permutation {Δ : ℕ} (T : ℕ) (hm : ∀ v, deg v ≤ Δ)
    (p : ℕ → Equiv.Perm (Arc deg))
    (s : ℕ → ∀ v, Ports (deg v)) (hu : ∀ t v, 0 < deg v → ‖s t v‖ = 1) :
    ∃ ls : List (Round (Arc deg)), ls.length ≤ T * (2 * height Δ - 1 + 2) ∧
      gateCount ls ≤ T * ((∑ v, ((2*deg v-3) + (deg v-2))) + ∑ v, deg v) ∧
      (∀ r ∈ ls, r.gates.Pairwise (fun i j => Disjoint i.sites j.sites)) ∧
      ∀ x, run ls (arcCode deg x) = arcCode deg
        (steps (fun t => step (shift (p t)) (fun v => reflectionOrEmpty (s t v) (hu t v))) T x) := by
  let D := 2 * height Δ - 1
  let g := fun v => (2 * deg v - 3) + (deg v - 2)
  let F : ℕ → Coins deg := fun t v => reflectionOrEmpty (s t v) (hu t v)
  have loc (t : ℕ) (_ : t < T) (v : V) :
      Realize Finset.univ D (g v) (Axis.act (F t v)) := by
    by_cases h : 0 < deg v
    · simp only [F,reflectionOrEmpty,dif_pos h]
      have hmon := height_mono (by exact_mod_cast h : (0:ℝ) < deg v)
        (by exact_mod_cast hm v : (deg v:ℝ) ≤ Δ)
      exact (exact_local_compile (s t v) (hu t v h) h).weaken
        (Finset.subset_univ _) (by unfold D; omega) le_rfl
    · simp only [F,reflectionOrEmpty,dif_neg h]
      exact Realize.nil.weaken (Finset.empty_subset _) (Nat.zero_le _) (Nat.zero_le _)
  obtain ⟨ls,ld,lg,dis,act⟩ := permutation_horizon T p F (fun _ => D) g loc
  have sm : (Finset.univ.sup fun _ : V => D) ≤ D := Finset.sup_le fun _ _ => le_rfl
  exact ⟨ls,ld.trans (Nat.mul_le_mul_left T (Nat.add_le_add_right sm 2)),lg,dis,act⟩

end Routing

end Walks.Compile
