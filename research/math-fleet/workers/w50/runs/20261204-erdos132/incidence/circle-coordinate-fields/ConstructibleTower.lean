import ConstructibleRows
import CircleFieldTower
import RelativeDistanceBudget

namespace Erdos132.ConstructibleTower
open Finset CircleFieldStep CircleFieldTower ArbitraryFieldRows
open scoped ComplexConjugate Classical

private theorem saved (K:IntermediateField ℚ ℂ) {x y:ℂ} (kx:x∈K) (ky:y∈K)
    (cx:conj x∈K) (cy:conj y∈K) : value x y∈K := by
  have formula : value x y=(x-y)*(conj x-conj y) := by
    rw [value,dist_eq_norm,Complex.sq_norm,←Complex.mul_conj,map_sub]
  rw [formula]
  exact K.mul_mem (K.sub_mem kx ky) (K.sub_mem cx cy)

private theorem gain (A U:Finset ℂ) (sub:U⊆A) (p:ℂ) (pa:p∈A)
    (K L:IntermediateField ℚ ℂ) (inc:K≤L) (pk:p∈L) (ck:conj p∈L)
    (inside:∀x∈U,x∈K) (stable:∀x∈U,conj x∈K) :
    (known A K).card+(fresh K U p).card≤(known A L).card := by
  classical
  have disjoint : Disjoint (known A K) (fresh K U p) := by
    apply disjoint_left.mpr
    intro d old newLength
    obtain ⟨x,hx,rfl⟩ := mem_image.mp newLength
    exact (mem_filter.mp hx).2 (mem_filter.mp old).2
  rw [←card_union_of_disjoint disjoint]
  apply card_le_card
  intro d hd
  rcases mem_union.mp hd with old|newVal
  · obtain ⟨realized,inside⟩ := mem_filter.mp old
    exact mem_filter.mpr ⟨realized,inc inside⟩
  · obtain ⟨x,hx,rfl⟩ := mem_image.mp newVal
    obtain ⟨xb,notIn⟩ := mem_filter.mp hx
    have ne:p≠x := by
      rintro rfl
      apply notIn
      simpa [value] using K.zero_mem
    exact mem_filter.mpr ⟨mem_image.mpr ⟨(p,x),mem_offDiag.mpr ⟨pa,sub xb,ne⟩,rfl⟩,
      saved L pk (inc (inside x xb)) ck (inc (stable x xb))⟩

/-- Sharp relative field budget on actual Euclidean squared-distance
spectra for every finite chain of observers outside the current
quadratics. The stored set can vary freely by stage. -/
theorem relative (A B:Finset ℂ) (Bsub:B⊆A) (two:2≤B.card)
    (n:ℕ) (K:ℕ→IntermediateField ℚ ℂ) (U:ℕ→Finset ℂ) (p:ℕ→ℂ)
    (base:∀x∈B,x∈K 0 ∧ conj x∈K 0) (inc:∀i<n,K i≤K (i+1))
    (stored:∀i<n,U i⊆A) (large:∀i<n,B.card+i≤(U i).card)
    (inside:∀i<n,∀x∈U i,x∈K i) (stable:∀i<n,∀x∈U i,conj x∈K i)
    (active:∀i<n,p i∈A) (no:∀i<n,OutsideQuadratics (K i) (p i))
    (point_mem:∀i<n,p i∈K (i+1)) (conj_mem:∀i<n,conj (p i)∈K (i+1)) :
    let r:= ∑i∈range n,ConstructibleRows.weight (K i) (U i) (p i)
    r^2+4*B.card*r+8*(spectrum B).card ≤ 8*(spectrum A).card+2*r := by
  classical
  let w (i:ℕ) := ConstructibleRows.weight (K i) (U i) (p i)
  let r (i:ℕ) := ∑j∈range i,w j
  let D (i:ℕ) := (known A (K i)).card
  have walk (i:ℕ) (hi:i<n) : 2*D i+w i*(B.card+i)≤2*D (i+1) := by
    have big := large i hi
    have lower := Nat.mul_le_mul_left (w i) big
    have score : w i*(U i).card≤2*(fresh (K i) (U i) (p i)).card :=
      ConstructibleRows.cost _ _ _ (by omega) (no i hi) (inside i hi) (stable i hi)
    have add : D i+(fresh (K i) (U i) (p i)).card≤D (i+1) :=
      gain A (U i) (stored i hi) (p i) (active i hi) (K i) (K (i+1))
        (inc i hi) (point_mem i hi) (conj_mem i hi) (inside i hi) (stable i hi)
    omega
  have start : (spectrum B).card≤D 0 := by
    apply card_le_card
    intro d hd
    obtain ⟨⟨x,y⟩,pair,rfl⟩ := mem_image.mp hd
    obtain ⟨xb,yb,ne⟩ := mem_offDiag.mp pair
    exact mem_filter.mpr ⟨mem_image.mpr ⟨(x,y),mem_offDiag.mpr ⟨Bsub xb,Bsub yb,ne⟩,rfl⟩,
      saved (K 0) (base x xb).1 (base y yb).1 (base x xb).2 (base y yb).2⟩
  have finish : D n≤(spectrum A).card := card_le_card (filter_subset _ _)
  have actual := RelativeDistanceBudget.square_budget B.card n r D w (by simp [r])
    (fun i _ => by simp only [r,sum_range_succ])
    (fun i _ => by dsimp [w,ConstructibleRows.weight];split <;> decide) walk
  change (r n)^2+4*B.card*r n+8*(spectrum B).card≤8*(spectrum A).card+2*r n
  calc
    _≤(r n)^2+4*B.card*r n+8*D 0 := Nat.add_le_add_left (Nat.mul_le_mul_left 8 start) _
    _≤8*D n+2*r n := actual
    _≤_ := Nat.add_le_add_right (Nat.mul_le_mul_left 8 finish) _

end Erdos132.ConstructibleTower
#print axioms Erdos132.ConstructibleTower.relative
