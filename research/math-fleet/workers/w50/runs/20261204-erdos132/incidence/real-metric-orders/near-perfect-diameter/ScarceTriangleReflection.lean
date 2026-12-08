import FifteenCircleSparseHoles

noncomputable section
namespace Erdos132.NearPerfectMatching
open Finset
open scoped Classical BigOperators
open Erdos132.ScarceColourCover (Plane spectrum)
open OMA.S_erdos_132 (pairMultiplicity)

/-- Two different edges with a common endpoint contribute two unordered
witnesses of their shared physical length. -/
theorem repeated_triangle_chord {A : Finset Plane} {x y z : Plane}
    (hx : x∈A) (hy : y∈A) (hz : z∈A) (xy : x≠y) (xz : x≠z) (yz : y≠z)
    (same : dist x y=dist x z) : 2≤pairMultiplicity A (dist x y) := by
  classical
  let T := A.erase x
  let d := dist x y
  let E := A\T
  have sub : T⊆A := erase_subset _ _
  have xe : x∈E := mem_sdiff.mpr ⟨hx,notMem_erase _ _⟩
  have pair : ({y,z} : Finset Plane)⊆T.filter (fun w=>dist x w=d) := by
    intro w hw
    rcases mem_insert.mp hw with rfl | h
    · exact mem_filter.mpr ⟨mem_erase.mpr ⟨xy.symm,hy⟩,rfl⟩
    · have e := mem_singleton.mp h
      subst w
      exact mem_filter.mpr ⟨mem_erase.mpr ⟨xz.symm,hz⟩,same.symm⟩
  have lo := card_le_card pair
  rw [card_pair yz] at lo
  have row := single_le_sum (fun w (_ : w∈E)=>Nat.zero_le (T.filter (fun t=>dist w t=d)).card) xe
  have total := matching_extension_rows A T sub (dist_pos.mpr xy)
  change pairMultiplicity T d+(∑w∈E,(T.filter (fun t=>dist w t=d)).card)≤pairMultiplicity A d at total
  change 2≤pairMultiplicity A d
  omega

/-- An involution preserving the three sides of a scalene physical triangle
fixes each vertex. The vertices may be stored in arbitrary coordinates. -/
theorem sparse_triangle_fixed {α : Type*} (H : Finset α) (size : H.card=3) (f : α→α)
    (inside : ∀u∈H,f u∈H) (inv : ∀u,f (f u)=u)
    (site : α ↪ Plane) (iso : ∀u v,dist (site (f u)) (site (f v))=dist (site u) (site v))
    (rare : ∀d∈spectrum (H.map site),pairMultiplicity (H.map site) d≤1) :
    ∀u∈H,f u=u := by
  classical
  intro x hx
  by_contra moved
  let y := f x
  have hy : y∈H := inside x hx
  have xy : x≠y := Ne.symm moved
  have fy : f y=x := inv x
  obtain ⟨z,hz,zx,zy⟩ : ∃z∈H,z≠x ∧ z≠y := by
    by_contra! all
    have sub : H⊆{x,y} := by
      intro w hw
      by_cases wx : w=x
      · exact mem_insert.mpr (Or.inl wx)
      · exact mem_insert.mpr (Or.inr (mem_singleton.mpr (all w hw wx)))
    have cap := (card_le_card sub).trans card_le_two
    omega
  have sub : ({x,y,z} : Finset α)⊆H := by
    intro w hw
    simp only [mem_insert,mem_singleton] at hw
    rcases hw with rfl|rfl|rfl
    · exact hx
    · exact hy
    · exact hz
  have yne : y∉({z} : Finset α) := by simpa using zy.symm
  have xne : x∉({y,z} : Finset α) := by simp [xy,zx.symm]
  have triple : ({x,y,z} : Finset α)=H := by
    apply eq_of_subset_of_card_le sub
    rw [card_insert_of_notMem xne,card_insert_of_notMem yne,card_singleton,size]
  have fz : f z=z := by
    have mem := inside z hz
    rw [←triple] at mem
    simp only [mem_insert,mem_singleton] at mem
    rcases mem with eq|eq|eq
    · exact (zy (by change z=f x; rw [←eq,inv])).elim
    · exact (zx (by rw [←inv z,eq,fy])).elim
    · exact eq
  have len : dist (site z) (site x)=dist (site z) (site y) := by
    have e := iso z x
    rw [fz] at e
    exact e.symm
  have zS : site z∈H.map site := mem_map.mpr ⟨z,hz,rfl⟩
  have xS : site x∈H.map site := mem_map.mpr ⟨x,hx,rfl⟩
  have yS : site y∈H.map site := mem_map.mpr ⟨y,hy,rfl⟩
  have old : dist (site z) (site x)∈spectrum (H.map site) := mem_image.mpr
    ⟨(site z,site x),mem_offDiag.mpr ⟨zS,xS,site.injective.ne zx⟩,rfl⟩
  have two := repeated_triangle_chord zS xS yS (site.injective.ne zx) (site.injective.ne zy)
    (site.injective.ne xy) len
  have one := rare _ old
  omega

end Erdos132.NearPerfectMatching
#print axioms Erdos132.NearPerfectMatching.repeated_triangle_chord
#print axioms Erdos132.NearPerfectMatching.sparse_triangle_fixed
