import ShapeBisectors
import ShapeSpokeCounts

namespace Erdos132.ShapeBisectors

open ShapeField (Site lengthSq rationalOver squareClosed no_two_old no_equal_spokes_of_old)
open scoped Classical

theorem pair_unique (u v : Site) : Unique {u,v} := by
  classical
  intro p hp q hq r hr s hs pq rs _eq
  simp only [Finset.mem_insert,Finset.mem_singleton] at hp hq hr hs
  grind

/-- With distinct old bisectors, at most one spoke is lost to a repeated
length or to the old palette. This holds for every new site outside K. -/
theorem almost_all_new {K : Subfield ℝ} (closed : squareClosed K) (A : Finset Site)
    (old : Finset ℝ) (x : Site) (sites : ∀p∈A,rationalOver K p)
    (labels : ∀d∈old,d∈K) (fresh : ¬rationalOver K x) (unique : Unique A) :
    A.card ≤ ((A.image (lengthSq x)) \ old).card+1 := by
  classical
  let f := lengthSq x
  let G := A.image f \ old
  have erased {p : Site} (hp : p∈A) (inj : Set.InjOn f (↑(A.erase p) : Set Site))
      (avoid : ∀q∈A.erase p,f q∉old) : A.card≤G.card+1 := by
    have sub : (A.erase p).image f ⊆ G := by
      intro d hd
      obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hd
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_of_mem_erase hq),avoid q hq⟩
    have bound := Finset.card_le_card sub
    rw [Finset.card_image_of_injOn inj,Finset.card_erase_of_mem hp] at bound
    omega
  by_cases oldhit : ∃p∈A,f p∈old
  · obtain ⟨p,hp,hit⟩ := oldhit
    have pKnown : lengthSq x p∈K := labels _ hit
    apply erased hp
    · intro a ha b hb equal
      by_contra ne
      exact no_equal_spokes_of_old closed fresh (sites p hp) (sites a (Finset.mem_of_mem_erase ha))
        (sites b (Finset.mem_of_mem_erase hb)) ne pKnown equal
    · intro q hq hitq
      obtain ⟨qp,qa⟩ := Finset.mem_erase.mp hq
      exact no_two_old closed fresh (sites p hp) (sites q qa) qp.symm pKnown (labels _ hitq)
  have noOld (p : Site) (hp : p∈A) : f p∉old := fun hit => oldhit ⟨p,hp,hit⟩
  by_cases repeated : ∃p∈A,∃q∈A,p≠q ∧ f p=f q
  · obtain ⟨p,hp,q,hq,pq,dup⟩ := repeated
    apply erased hp
    · intro a ha b hb equal
      by_contra ab
      obtain ⟨ap,aA⟩ := Finset.mem_erase.mp ha
      obtain ⟨bp,bA⟩ := Finset.mem_erase.mp hb
      have same := single_line fresh (sites _ hp) (sites _ hq) (sites _ aA) (sites _ bA)
        pq ab dup equal
      rcases unique p hp q hq a aA b bA pq ab same with u | v
      · exact ap u.1.symm
      · exact bp v.1.symm
    · exact fun q hq => noOld q (Finset.mem_of_mem_erase hq)
  · have inj : Set.InjOn f (↑A : Set Site) := by
      intro a ha b hb equal
      by_contra ab
      exact repeated ⟨a,ha,b,hb,ab,equal⟩
    have sub : A.image f⊆G := by
      intro d hd
      obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hd
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_image_of_mem _ hp,noOld p hp⟩
    have bound := Finset.card_le_card sub
    rw [Finset.card_image_of_injOn inj] at bound
    change A.card≤G.card+1
    omega

#print axioms pair_unique
#print axioms almost_all_new

end Erdos132.ShapeBisectors
