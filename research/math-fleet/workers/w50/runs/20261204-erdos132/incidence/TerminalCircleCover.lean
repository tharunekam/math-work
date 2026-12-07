import TerminalAnnulus
import CircleIncidence
import Mathlib.Tactic.Linarith

namespace Erdos132.TerminalCircleCover

open Finset EuclideanGeometry Erdos132.CircleIncidence
open scoped Classical

noncomputable def spectrum (A : Finset Plane) : Finset ℝ :=
  A.offDiag.image (fun e => dist e.1 e.2)

noncomputable def count (A : Finset Plane) : ℕ :=
  (TerminalAnnulus.terminals (spectrum A)).card+1

/-- A diameter covers a nontrivial subset by at most twice the terminal
annular bound in positive-radius circles whose centers belong to that subset. -/
theorem diameter_cover (A S : Finset Plane) (sub : S ⊆ A) (big : 1<S.card) :
    ∃ F : Finset (Sphere Plane), (∀ C ∈ F, C.center ∈ S ∧ 0<C.radius) ∧
      (∀ x ∈ S, ∃ C ∈ F, x ∈ C) ∧ F.card≤2*count A := by
  classical
  obtain ⟨x,hx,y,hy,ne⟩ := one_lt_card.mp big
  let P := S ×ˢ S
  have inhabited : P.Nonempty := ⟨(x,y),mem_product.mpr ⟨hx,hy⟩⟩
  obtain ⟨⟨a,b⟩,edge,maximal⟩ := P.exists_max_image (fun p => dist p.1 p.2) inhabited
  obtain ⟨ha,hb⟩ := mem_product.mp edge
  let D := dist a b
  have bound (u v : Plane) (hu : u ∈ S) (hv : v ∈ S) : dist u v≤D :=
    maximal (u,v) (mem_product.mpr ⟨hu,hv⟩)
  have pos : 0<D := lt_of_lt_of_le (dist_pos.mpr ne) (bound x y hx hy)
  let radii := TerminalAnnulus.closed (spectrum A) (D/2)
  let centers : Finset Plane := {a,b}
  let mk (p : Plane × ℝ) : Sphere Plane := ⟨p.1,p.2⟩
  let F := (centers ×ˢ radii).image mk
  refine ⟨F,?_,?_,?_⟩
  · intro C hC
    obtain ⟨⟨z,r⟩,h,rfl⟩ := mem_image.mp hC
    obtain ⟨hz,hr⟩ := mem_product.mp h
    have pair : z=a ∨ z=b := by simpa only [centers,mem_insert,mem_singleton] using hz
    have on : z ∈ S := pair.elim (fun h => h.symm ▸ ha) (fun h => h.symm ▸ hb)
    have lo : D/2≤r := (mem_filter.mp hr).2.1
    exact ⟨on,by change 0<r; linarith⟩
  · intro z hz
    have one (o : Plane) (ho : o ∈ S) (hc : o ∈ centers) (large : D/2≤dist z o) :
        ∃ C ∈ F, z ∈ C := by
      have positive : 0<dist z o := by linarith
      have length : dist z o ∈ spectrum A :=
        mem_image.mpr ⟨(z,o),mem_offDiag.mpr ⟨sub hz,sub ho,dist_pos.mp positive⟩,rfl⟩
      have band : dist z o ∈ radii := mem_filter.mpr ⟨length,large,by
        have h := bound z o hz ho
        linarith⟩
      exact ⟨mk (o,dist z o),mem_image.mpr ⟨(o,dist z o),mem_product.mpr ⟨hc,band⟩,rfl⟩,
        mem_sphere.mpr rfl⟩
    by_cases h : D/2≤dist z a
    · exact one a ha (by simp [centers]) h
    · have triangle := dist_triangle a z b
      rw [dist_comm a z] at triangle
      exact one b hb (by simp [centers]) (by change dist a b/2≤dist z b; dsimp [D] at h; linarith)
  · have rbound : radii.card≤count A := TerminalAnnulus.closed_card _ _ (by linarith)
    have cbound : centers.card≤2 := card_le_two
    exact (card_image_le.trans (by rw [card_product]; exact Nat.mul_le_mul cbound rbound))

end Erdos132.TerminalCircleCover

#print axioms Erdos132.TerminalCircleCover.diameter_cover
