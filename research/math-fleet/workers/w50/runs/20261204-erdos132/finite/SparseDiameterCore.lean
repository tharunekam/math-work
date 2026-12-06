import DiameterMatchingCrossings
import PaletteGraph

namespace Erdos132.SparseDiameterCore

open Finset SimpleGraph
open Erdos132.ScarceColourCover (Plane spectrum)
open OMA.S_erdos_132 (pairMultiplicity)
open Erdos132.DiameterMatchingCrossings (side separate)

private theorem three_signs {x y z : ℝ} (xy : x*y<0) (yz : y*z<0) (xz : x*z<0) : False := by
  rcases mul_neg_iff.mp xy with h | h <;> rcases mul_neg_iff.mp yz with k | k <;>
    rcases mul_neg_iff.mp xz with l | l <;> rcases h with ⟨_,_⟩ <;>
    rcases k with ⟨_,_⟩ <;> rcases l with ⟨_,_⟩ <;> linarith

/-- A disjoint diameter edge cannot strictly separate all three vertex pairs
of an equilateral diameter triangle. -/
theorem no_triangle_and_edge {A : Finset Plane} {D : ℝ} (x : Fin 5 ↪ A)
    (upper : ∀ a ∈ A, ∀ b ∈ A, dist a b ≤ D)
    (triangle01 : dist (x 0 : Plane) (x 1 : Plane) = D)
    (triangle12 : dist (x 1 : Plane) (x 2 : Plane) = D)
    (triangle02 : dist (x 0 : Plane) (x 2 : Plane) = D)
    (edge : dist (x 3 : Plane) (x 4 : Plane) = D) : False := by
  let p (i : Fin 5) : Plane := x i
  have inj : Function.Injective p := Subtype.val_injective.comp x.injective
  have cut (i j : Fin 5) (i3 : i ≠ 3) (i4 : i ≠ 4) (j3 : j ≠ 3) (j4 : j ≠ 4)
      (eq : dist (p i) (p j) = D) : side (p 3) (p 4) (p i) * side (p 3) (p 4) (p j) < 0 :=
    separate (x 3).property (x 4).property (x i).property (x j).property edge eq
      (inj.ne i3) (inj.ne i4) (inj.ne j3) (inj.ne j4) upper
  exact three_signs (cut 0 1 (by decide) (by decide) (by decide) (by decide) triangle01)
    (cut 1 2 (by decide) (by decide) (by decide) (by decide) triangle12)
    (cut 0 2 (by decide) (by decide) (by decide) (by decide) triangle02)

/-- At most m+2 copies of a diameter on 2m+1 planar sites, m≥2, always
leave an (m+1)-site diameter-free subset. The unique equality case of Turán's
bound would force the five forbidden vertices above. -/
theorem core {A : Finset Plane} {D : ℝ} {m : ℕ} (hm : 2 ≤ m) (size : A.card = 2*m+1)
    (upper : ∀ a ∈ A, ∀ b ∈ A, dist a b ≤ D) (few : pairMultiplicity A D ≤ m+2) :
    ∃ B ⊆ A, B.card = m+1 ∧ D ∉ spectrum B := by
  classical
  rcases PaletteGraph.odd_palette_boundary {D} (by omega : 1 ≤ m) size (by simpa using few) with
    ⟨B,hB,n,dis⟩ | ⟨_,⟨iso⟩⟩
  · exact ⟨B,hB,n,fun h => Finset.disjoint_left.mp dis h (by simp)⟩
  · exfalso
    let f := iso.symm
    let v : Fin 5 → Fin (2*m+1) := ![⟨0,by omega⟩,⟨m,by omega⟩,⟨2*m,by omega⟩,
      ⟨1,by omega⟩,⟨m+1,by omega⟩]
    have vi : Function.Injective v := by
      intro i j eq
      have h := congrArg Fin.val eq
      fin_cases i <;> fin_cases j <;> simp [v] at h ⊢ <;> omega
    let x : Fin 5 ↪ A := ⟨fun i => f (v i), f.injective.comp vi⟩
    have same (i j : Fin 5) (ij : i ≠ j) (res : (v i).val % m = (v j).val % m) :
        dist (x i : Plane) (x j : Plane) = D := by
      have diff : x i ≠ x j := x.injective.ne ij
      by_contra no
      have h : (PaletteGraph.graph A {D})ᶜ.Adj (x i) (x j) :=
        ((PaletteGraph.graph A {D}).compl_adj _ _).mpr ⟨diff,fun h => no (by simpa using h.2)⟩
      exact (turanGraph_adj.mp (f.map_adj_iff.mp h)) res
    apply no_triangle_and_edge x upper
    all_goals apply same _ _ (by decide)
    all_goals simp [v,two_mul,Nat.add_mod,Nat.mod_eq_of_lt (show 1<m by omega)]

end Erdos132.SparseDiameterCore
#print axioms Erdos132.SparseDiameterCore.no_triangle_and_edge
#print axioms Erdos132.SparseDiameterCore.core
