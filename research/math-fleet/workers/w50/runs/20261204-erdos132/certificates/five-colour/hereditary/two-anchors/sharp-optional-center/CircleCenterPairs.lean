import CircleSharpDefect

namespace Erdos132.CircleCenterPairs
open Finset
open CircleIncidence (Plane)
open PinnedIncidences (edges)
open OMA.S_erdos_132 (pairMultiplicity)
open scoped Classical Pointwise

/-- Inserting the center adds exactly one unordered radial pair for each
original site, including when the radius was already realized. -/
theorem insert_center {B : Finset Plane} {o : Plane} {r : ℝ}
    (out : o∉B) (circle : ∀x∈B,dist o x=r) :
    pairMultiplicity (insert o B) r=pairMultiplicity B r+B.card := by
  classical
  let U := ({o} : Finset Plane) ×ˢ B
  let V := B ×ˢ ({o} : Finset Plane)
  have uv : Disjoint U V := by
    apply disjoint_left.mpr
    intro e hu hv
    exact out ((mem_singleton.mp (mem_product.mp hu).1) ▸ (mem_product.mp hv).1)
  have internal : Disjoint (edges B r) (U∪V) := by
    apply disjoint_left.mpr
    intro p pair cross
    obtain ⟨h1,h2,_⟩ := mem_offDiag.mp (mem_filter.mp pair).1
    rcases mem_union.mp cross with hu | hv
    · exact out ((mem_singleton.mp (mem_product.mp hu).1) ▸ h1)
    · exact out ((mem_singleton.mp (mem_product.mp hv).2) ▸ h2)
  have decompose : edges (insert o B) r=edges B r∪(U∪V) := by
    apply subset_antisymm
    · rintro ⟨x,y⟩ he
      obtain ⟨old,atR⟩ := mem_filter.mp he
      obtain ⟨hx,hy,ne⟩ := mem_offDiag.mp old
      rcases mem_insert.mp hx with rfl | bx <;> rcases mem_insert.mp hy with rfl | by'
      · exact (ne rfl).elim
      · exact mem_union_right _ (mem_union_left _ (mem_product.mpr ⟨mem_singleton_self _,by'⟩))
      · exact mem_union_right _ (mem_union_right _ (mem_product.mpr ⟨bx,mem_singleton_self _⟩))
      · exact mem_union_left _ (mem_filter.mpr ⟨mem_offDiag.mpr ⟨bx,by',ne⟩,atR⟩)
    · rintro ⟨x,y⟩ he
      rcases mem_union.mp he with old | cross
      · obtain ⟨off,atR⟩ := mem_filter.mp old
        obtain ⟨bx,by',ne⟩ := mem_offDiag.mp off
        exact mem_filter.mpr ⟨mem_offDiag.mpr ⟨mem_insert_of_mem bx,mem_insert_of_mem by',ne⟩,atR⟩
      · rcases mem_union.mp cross with hu | hv
        · obtain ⟨fixed,hy⟩ := mem_product.mp hu
          obtain rfl := mem_singleton.mp fixed
          exact mem_filter.mpr ⟨mem_offDiag.mpr ⟨mem_insert_self _ _,mem_insert_of_mem hy,
            fun eq => out (eq.symm ▸ hy)⟩,circle _ hy⟩
        · obtain ⟨hx,fixed⟩ := mem_product.mp hv
          obtain rfl := mem_singleton.mp fixed
          exact mem_filter.mpr ⟨mem_offDiag.mpr ⟨mem_insert_of_mem hx,mem_insert_self _ _,
            fun eq => out (eq ▸ hx)⟩,(dist_comm _ _).trans (circle _ hx)⟩
  have tally := congrArg Finset.card decompose
  rw [card_union_of_disjoint internal,card_union_of_disjoint uv,PinnedIncidences.twice_multiplicity,
    PinnedIncidences.twice_multiplicity] at tally
  simp only [U,V,card_product,card_singleton,one_mul,mul_one] at tally
  omega

/-- Two different edges at one site already give two unordered pairs. -/
theorem two_at_pin {B : Finset Plane} {x y z : Plane} {r : ℝ}
    (hx : x∈B) (hy : y∈B) (hz : z∈B) (xy : x≠y) (yz : y≠z) (xz : x≠z)
    (first : dist x y=r) (second : dist y z=r) : 2≤pairMultiplicity B r := by
  classical
  let K : Finset (Plane×Plane) := {(x,y),(y,x),(y,z),(z,y)}
  have sub : K⊆edges B r := by
    intro p hp
    simp only [K,mem_insert,mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl
    · exact mem_filter.mpr ⟨mem_offDiag.mpr ⟨hx,hy,xy⟩,first⟩
    · exact mem_filter.mpr ⟨mem_offDiag.mpr ⟨hy,hx,xy.symm⟩,(dist_comm _ _).trans first⟩
    · exact mem_filter.mpr ⟨mem_offDiag.mpr ⟨hy,hz,yz⟩,second⟩
    · exact mem_filter.mpr ⟨mem_offDiag.mpr ⟨hz,hy,yz.symm⟩,(dist_comm _ _).trans second⟩
  have qty : K.card=4 := by simp [K,xy,xy.symm,yz,yz.symm,xz,xz.symm]
  have total := card_le_card sub
  rw [qty,PinnedIncidences.twice_multiplicity] at total
  omega

end Erdos132.CircleCenterPairs
#print axioms Erdos132.CircleCenterPairs.insert_center
#print axioms Erdos132.CircleCenterPairs.two_at_pin
