import W863SubtypeChains
import W863ConvexFilling

/-! Pushforward of the registered rational chains along maps of subspaces.
A retraction through a nonempty convex set gives a smooth filling if both
maps preserve the ambient smooth simplices of their respective subspaces.
All support and boundary statements use the registered chain definitions. -/

namespace W863ChartTransport

open OMA.S_wp_hodge_conjecture W863SubtypeChains

section Topological

variable {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]

noncomputable def push (j : ℕ) (f : C(A, B)) : Chain j A →ₗ[ℚ] Chain j B :=
  Finsupp.lmapDomain ℚ ℚ (fun s : Simplex j A => f.comp s)

theorem push_single (j : ℕ) (f : C(A, B)) (s : Simplex j A) (q : ℚ) :
    push j f (Finsupp.single s q) = Finsupp.single (f.comp s) q :=
  Finsupp.mapDomain_single

theorem push_face (j : ℕ) (f : C(A, B)) (s : Simplex (j+1) A) (i : Fin (j+2)) :
    f.comp (simplexFace s i) = simplexFace (f.comp s) i :=
  ContinuousMap.ext fun _ => rfl

theorem push_boundary (j : ℕ) (f : C(A, B)) (c : Chain (j+1) A) :
    boundary j (push (j+1) f c) = push j f (boundary j c) := by
  have h : (boundary j).comp (push (j+1) f) = (push j f).comp (boundary j) := by
    apply Finsupp.lhom_ext
    intro s q
    simp only [LinearMap.comp_apply, push_single, boundary,
      Finsupp.linearCombination_single, map_smul, map_sum, push_face]
  exact DFunLike.congr_fun h c

theorem push_cycle {j : ℕ} (f : C(A, B)) (c : Chain j A) (hc : IsCycle c) :
    IsCycle (push j f c) := by
  cases j with
  | zero => trivial
  | succ j =>
    change boundary j c = 0 at hc
    change boundary j (push (j+1) f c) = 0
    rw [push_boundary, hc, map_zero]

theorem retraction (j : ℕ) (f : C(A, B)) (g : C(B, A)) (hl : Function.LeftInverse g f)
    (c : Chain j A) : push j g (push j f c) = c := by
  have h : (push j g).comp (push j f) = LinearMap.id := by
    apply Finsupp.lhom_ext
    intro s q
    simp only [LinearMap.comp_apply, push_single, LinearMap.id_apply]
    exact congrArg (fun a : Simplex j A => Finsupp.single a q)
      (ContinuousMap.ext fun t => hl (s t))
  exact DFunLike.congr_fun h c

theorem inside_include {j : ℕ} (X : Set A) (a : Chain j X) : ChainIn X (includeChains j X a) :=
  (chainIn_iff_existsUnique j X _).mpr
    ⟨a, rfl, fun _ h => includeChains_injective j X h⟩

end Topological

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {X : Set E} {U : Set F}

/-- Inclusion of the intrinsic chain records exactly the smoothness on each
generator. This equivalence uses injectivity of inclusion, even with repeated
images under a subsequent map of subspaces. -/
theorem smooth_include_iff {j : ℕ} (X : Set E) (a : Chain j X) :
    IsSmoothChain (includeChains j X a) ↔
      ∀ s : Simplex j X, a s ≠ 0 → IsSmoothSimplex (includeSimplex j X s) := by
  constructor
  · intro hs s ha
    exact hs _ (by rwa [includeChains_coeff])
  · intro h s hs
    classical
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp
      (Finsupp.mapDomain_support (f := includeSimplex j X) (s := a)
        (Finsupp.mem_support_iff.mpr hs))
    exact h u (Finsupp.mem_support_iff.mp hu)

theorem smooth_push {j : ℕ} (f : C(X, U)) (a : Chain j X)
    (hs : IsSmoothChain (includeChains j X a))
    (pres : ∀ s : Simplex j X, IsSmoothSimplex (includeSimplex j X s) →
      IsSmoothSimplex (includeSimplex j U (f.comp s))) :
    IsSmoothChain (includeChains j U (push j f a)) := by
  classical
  apply (smooth_include_iff U _).mpr
  intro s hs'
  obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp
    (Finsupp.mapDomain_support (f := fun t : Simplex j X => f.comp t) (s := a)
      (Finsupp.mem_support_iff.mpr hs'))
  exact pres t ((smooth_include_iff X a).mp hs t (Finsupp.mem_support_iff.mp ht))

/-- Every positive-degree smooth cycle in a subspace admitting a smooth
retraction through a nonempty convex parameter set bounds smoothly there.
The maps themselves live on the subspaces and need no ambient continuations. -/
theorem filling {j : ℕ} (f : C(X, U)) (g : C(U, X)) (left : Function.LeftInverse g f)
    (conv : Convex ℝ U) (nonempty : U.Nonempty)
    (forward : ∀ s : Simplex (j+1) X, IsSmoothSimplex (includeSimplex _ X s) →
      IsSmoothSimplex (includeSimplex _ U (f.comp s)))
    (back : ∀ s : Simplex (j+2) U, IsSmoothSimplex (includeSimplex _ U s) →
      IsSmoothSimplex (includeSimplex _ X (g.comp s)))
    (c : Chain (j+1) E) (inside : ChainIn X c) (smooth : IsSmoothChain c) (cycle : IsCycle c) :
    ∃ b : Chain (j+2) E, ChainIn X b ∧ IsSmoothChain b ∧ boundary (j+1) b = c := by
  obtain ⟨a, ha, _⟩ := (chainIn_iff_existsUnique _ X c).mp inside
  subst c
  let z := push (j+1) f a
  have hz : IsCycle z := push_cycle f a ((isCycle_includeChains _ X a).mp cycle)
  obtain ⟨p, hp⟩ := nonempty
  obtain ⟨b, hb, hs, hd⟩ := W863ConvexFilling.filling conv p hp (includeChains _ U z)
    (inside_include U z) (smooth_push f a smooth forward) ((isCycle_includeChains _ U z).mpr hz)
  obtain ⟨v, hv, _⟩ := (chainIn_iff_existsUnique _ U b).mp hb
  subst b
  have dv : boundary (j+1) v = z := includeChains_injective _ U <|
    (DFunLike.congr_fun (boundary_includeChains (j+1) U) v).symm.trans hd
  refine ⟨includeChains _ X (push (j+2) g v), inside_include X _,
    smooth_push g v hs back, ?_⟩
  calc
    _ = includeChains _ X (boundary (j+1) (push (j+2) g v)) :=
      DFunLike.congr_fun (boundary_includeChains (j+1) X) _
    _ = includeChains _ X (push (j+1) g z) := by rw [push_boundary, dv]
    _ = includeChains _ X a := congrArg (includeChains _ X) (retraction _ f g left a)

end W863ChartTransport
