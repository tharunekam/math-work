import OMAStatements.S_erdos_132
import Mathlib.Data.Finset.Prod

namespace Erdos132.TenStarCounts
open Finset
open OMA.S_erdos_132 (pairMultiplicity)
abbrev Plane := EuclideanSpace ℝ (Fin 2)
noncomputable section
open scoped Classical

def row (A : Finset Plane) (x : Plane) (d : ℝ) : ℕ :=
  (A.filter (fun y => dist x y=d)).card

/-- Adding one site adds exactly one unordered pair for each old site at the
chosen distance. The assertion includes the zero distance. -/
theorem insert_count (A : Finset Plane) {v : Plane} (fresh : v∉A) (d : ℝ) :
    pairMultiplicity (insert v A) d = pairMultiplicity A d + row A v d := by
  classical
  let E := A.offDiag.filter (fun e => dist e.1 e.2=d)
  let N := A.filter (fun y => dist v y=d)
  have L : (({v} : Finset Plane) ×ˢ A).filter (fun e => dist e.1 e.2=d) = {v} ×ˢ N := by
    ext ⟨x,y⟩
    simp only [N,mem_filter,mem_product,mem_singleton]
    constructor
    · rintro ⟨⟨rfl,hy⟩,eq⟩
      exact ⟨rfl,hy,eq⟩
    · rintro ⟨rfl,hy,eq⟩
      exact ⟨⟨rfl,hy⟩,eq⟩
  have R : (A ×ˢ ({v} : Finset Plane)).filter (fun e => dist e.1 e.2=d) = N ×ˢ {v} := by
    ext ⟨x,y⟩
    simp only [N,mem_filter,mem_product,mem_singleton]
    constructor
    · rintro ⟨⟨hx,rfl⟩,eq⟩
      exact ⟨⟨hx,(dist_comm v x).trans eq⟩,rfl⟩
    · rintro ⟨⟨hx,eq⟩,rfl⟩
      exact ⟨⟨hx,rfl⟩,(dist_comm x v).trans eq⟩
  have sub : N⊆A := filter_subset _ _
  have left : Disjoint E (({v} : Finset Plane) ×ˢ N) := by
    apply disjoint_left.mpr
    intro e he h
    have hv : e.1=v := mem_singleton.mp (mem_product.mp h).1
    exact fresh (hv ▸ (mem_offDiag.mp (mem_filter.mp he).1).1)
  have right : Disjoint (E ∪ ({v} : Finset Plane) ×ˢ N) (N ×ˢ {v}) := by
    apply disjoint_left.mpr
    intro e he h
    have hv : e.2=v := mem_singleton.mp (mem_product.mp h).2
    rcases mem_union.mp he with old | spoke
    · exact fresh (hv ▸ (mem_offDiag.mp (mem_filter.mp old).1).2.1)
    · exact fresh (hv ▸ sub (mem_product.mp spoke).2)
  change ((insert v A).offDiag.filter (fun e => dist e.1 e.2=d)).card/2 = E.card/2+N.card
  rw [offDiag_insert fresh,filter_union,filter_union,L,R]
  change ((E ∪ ({v} : Finset Plane) ×ˢ N) ∪ N ×ˢ {v}).card/2=_
  rw [card_union_of_disjoint right,card_union_of_disjoint left]
  simp only [card_product,card_singleton,one_mul,mul_one]
  omega

theorem insert_row (A : Finset Plane) {v : Plane} (fresh : v∉A) (x : Plane) (d : ℝ) :
    row (insert v A) x d=row A x d+(if dist x v=d then 1 else 0) := by
  classical
  by_cases eq : dist x v=d <;> simp [row,filter_insert,eq,fresh,mem_filter,Nat.add_comm]

theorem erase_count (A : Finset Plane) {v : Plane} (hv : v∈A) {d : ℝ} (positive : 0<d) :
    pairMultiplicity (A.erase v) d=pairMultiplicity A d-row A v d := by
  classical
  have step := insert_count (A.erase v) (v:=v) (by simp) d
  rw [insert_erase hv] at step
  have same : row (A.erase v) v d=row A v d := by
    unfold row
    rw [filter_erase,erase_eq_of_notMem]
    simp [ne_of_lt positive]
  omega

end
end Erdos132.TenStarCounts

#print axioms Erdos132.TenStarCounts.insert_count
#print axioms Erdos132.TenStarCounts.insert_row
#print axioms Erdos132.TenStarCounts.erase_count
