import OMAStatements.S_arxiv_2609_07551
import Mathlib

/-
JD Jones proved Euclidean midpoint rigidity. Source commit 4929a3c843e8b8c2905581575d9d5644694e0c79.
The catalog tensor/closed-endpoint interface was added in the W100 research branch.
MIT License

Copyright (c) 2026 JD Jones

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
-/


noncomputable section
open Set Filter Metric
open scoped ContDiff Topology
namespace MidpointCatalogBridge.QuarticDetection

/-- A bounded lower semicontinuous natural-number rank is constant on a nonempty
open subset of every nonempty open patch. -/
theorem exists_open_constant_rank {E : Type*} [TopologicalSpace E]
    {Ω U : Set E} {rank : E → ℕ}
    (thresholds : ∀ k : ℕ, IsOpen (Ω ∩ {x | k ≤ rank x}))
    (openU : IsOpen U) (nonempty : U.Nonempty) (inside : U ⊆ Ω)
    (n : ℕ) (bound : ∀ x ∈ U, rank x ≤ n) :
    ∃ V : Set E, IsOpen V ∧ V.Nonempty ∧ V ⊆ U ∧ ∃ k : ℕ, ∀ x ∈ V, rank x = k := by
  induction n with
  | zero =>
    exact ⟨U,openU,nonempty,Subset.rfl,0,fun x hx ↦ Nat.le_zero.mp (bound x hx)⟩
  | succ n ih =>
    by_cases reached : ∃ x ∈ U, rank x = n+1
    · obtain ⟨p,hp,eq⟩ := reached
      let V := U ∩ (Ω ∩ {x | n+1 ≤ rank x})
      refine ⟨V,openU.inter (thresholds _),⟨p,hp,inside hp,by simp [eq]⟩,
        inter_subset_left,n+1,?_⟩
      exact fun x hx ↦ le_antisymm (bound x hx.1) hx.2.2
    · apply ih
      intro x hx
      have ne : rank x ≠ n+1 := fun eq ↦ reached ⟨x,hx,eq⟩
      have le := bound x hx
      omega

/-- On an open preconnected domain, it suffices to establish derivative vanishing
on the locally constant rank strata of any bounded lower semicontinuous rank. -/
theorem constant_of_vanishing_on_rank_strata {E W : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup W] [NormedSpace ℝ W]
    {Ω : Set E} {F : E → W} {rank : E → ℕ} (hΩ : IsOpen Ω) (conn : IsPreconnected Ω)
    (smooth : ContDiffOn ℝ 1 F Ω)
    (thresholds : ∀ k : ℕ, IsOpen (Ω ∩ {x | k ≤ rank x}))
    (n : ℕ) (bound : ∀ x ∈ Ω, rank x ≤ n)
    (stationary : ∀ x ∈ Ω, (∀ᶠ y in 𝓝 x, rank y = rank x) → fderiv ℝ F x = 0) :
    ∃ c : W, ∀ x ∈ Ω, F x = c := by
  have denseZero (x : E) (hx : x ∈ Ω) (r : ℝ) (hr : 0 < r) :
      ∃ y ∈ Ω, y ∈ ball x r ∧ fderiv ℝ F y = 0 := by
    let U := Ω ∩ ball x r
    have sub : U ⊆ Ω := inter_subset_left
    have hn : U.Nonempty := ⟨x,hx,mem_ball_self hr⟩
    obtain ⟨V,openV,⟨y,hy⟩,subV,k,constant⟩ :=
      exists_open_constant_rank thresholds (hΩ.inter isOpen_ball) hn sub n
        (fun q hq ↦ bound q (sub hq))
    refine ⟨y,(subV hy).1,(subV hy).2,stationary y (subV hy).1 ?_⟩
    exact (show ∀ᶠ q in 𝓝 y, q ∈ V from openV.mem_nhds hy).mono
      fun q hq ↦ (constant q hq).trans (constant y hy).symm
  apply hΩ.exists_is_const_of_fderiv_eq_zero conn (smooth.differentiableOn (by norm_num))
  intro x hx
  change fderiv ℝ F x = 0
  by_contra nonzero
  have hc := smooth.continuousOn_fderiv_of_isOpen hΩ (le_refl 1) x hx
  obtain ⟨r,hr,close⟩ := Metric.continuousWithinAt_iff.mp hc _ (norm_pos_iff.mpr nonzero)
  obtain ⟨y,hy,near,zero⟩ := denseZero x hx r hr
  have contradiction := close hy (mem_ball.mp near)
  simp [zero] at contradiction

end MidpointCatalogBridge.QuarticDetection
end
