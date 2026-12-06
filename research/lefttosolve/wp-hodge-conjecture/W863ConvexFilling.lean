import W863SmoothCone
import W863ConeChains
import W863SmoothComparison

/-! Smooth supported fillings and the smooth-to-continuous comparison on
nonempty convex subsets, in every positive degree. -/

namespace W863ConvexFilling

open OMA.S_wp_hodge_conjecture W863SmoothCone W863SmoothSupport W863SmoothComparison

theorem filling {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {j : ℕ} {X : Set E} (hc : Convex ℝ X) (p : E) (hp : p ∈ X)
    (c : Chain (j+1) E) (inside : ChainIn X c) (smooth : IsSmoothChain c) (cycle : IsCycle c) :
    ∃ b : Chain (j+2) E, ChainIn X b ∧ IsSmoothChain b ∧ boundary (j+1) b = c :=
  W863ConeChains.fill_smooth_cycle (fun {r} (s : Simplex r E) => cone p s)
    c inside smooth cycle
    (fun s hs => face_zero p s (smooth s (Finsupp.mem_support_iff.mp hs)))
    (fun s hs i => face_succ p s (smooth s (Finsupp.mem_support_iff.mp hs)) i)
    (fun s hs hx => ⟨smooth_cone p s, stays_in hc p hp s hs hx⟩)

theorem all_cycles_bound {n j : ℕ} {X : Set (HSpace n)} (hc : Convex ℝ X) (hX : X.Nonempty) :
    smoothBoundaries (j+1) X = ⊤ := by
  apply le_antisymm le_top
  intro z _
  obtain ⟨p, hp⟩ := hX
  obtain ⟨⟨inside, smooth⟩, cycle⟩ := (mem_smoothCycles _ X z.val).mp z.property
  exact (mem_smoothBoundaries _ X z).mpr (filling hc p hp z.val inside smooth cycle)

theorem comparison_injective {n j : ℕ} {X : Set (HSpace n)} (hc : Convex ℝ X) (hX : X.Nonempty) :
    Function.Injective (comparison (j+1) X) := by
  obtain ⟨p, hp⟩ := hX
  exact (comparison_injective_iff _ X).mpr fun c inside smooth cycle _ =>
    filling hc p hp c inside smooth cycle

end W863ConvexFilling
