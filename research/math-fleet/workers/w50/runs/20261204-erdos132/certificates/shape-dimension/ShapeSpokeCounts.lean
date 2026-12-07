import ShapeCircumcenter

namespace Erdos132.ShapeField

open Finset
open scoped Classical BigOperators

/-- Over any square-root-closed field containing the old sites and palette,
a site outside the old field forces at least half the old population in fresh labels. -/
theorem half_new_spokes (K : Subfield ℝ) (closed : squareClosed K)
    (A : Finset Site) (old : Finset ℝ) (x : Site)
    (sites : ∀p∈A,rationalOver K p) (labels : ∀d∈old,d∈K)
    (outside : ¬rationalOver K x) (enough : 2≤A.card) :
    A.card ≤ 2*((A.image (lengthSq x)) \ old).card := by
  classical
  let f := lengthSq x
  by_cases hit : ∃p∈A,f p∈old
  · obtain ⟨p,hp,hpo⟩ := hit
    have first : lengthSq x p∈K := labels _ hpo
    have inj : Set.InjOn f (↑(A.erase p) : Set Site) := by
      intro a ha b hb same
      by_contra differ
      exact no_equal_spokes_of_old closed outside (sites _ hp)
        (sites _ (Finset.mem_of_mem_erase ha)) (sites _ (Finset.mem_of_mem_erase hb)) differ first same
    have sub : (A.erase p).image f ⊆ A.image f \ old := by
      intro d hd
      obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hd
      obtain ⟨yp,yA⟩ := Finset.mem_erase.mp hy
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_image_of_mem _ yA,?_⟩
      intro yold
      exact no_two_old closed outside (sites _ hp) (sites _ yA) yp.symm first (labels _ yold)
    have h := Finset.card_le_card sub
    rw [Finset.card_image_of_injOn inj, Finset.card_erase_of_mem hp] at h
    change A.card≤2*(A.image f \ old).card
    omega
  · have allNew : A.image f \ old=A.image f := by
      apply Finset.Subset.antisymm
      · intro d hd
        exact (Finset.mem_sdiff.mp hd).1
      intro d hd
      obtain ⟨y,hy,e⟩ := Finset.mem_image.mp hd
      refine Finset.mem_sdiff.mpr ⟨hd,?_⟩
      intro bad
      apply hit
      refine ⟨y,hy,?_⟩
      rwa [e]
    have bounded (d : ℝ) : (A.filter fun p => f p=d).card≤2 := by
      by_contra! large
      obtain ⟨p,hp,q,hq,r,hr,pq,pr,qr⟩ := Finset.two_lt_card.mp large
      obtain ⟨pa,ep⟩ := Finset.mem_filter.mp hp
      obtain ⟨qa,eq⟩ := Finset.mem_filter.mp hq
      obtain ⟨ra,er⟩ := Finset.mem_filter.mp hr
      exact outside (three_equal (sites _ pa) (sites _ qa) (sites _ ra)
        pq pr qr (eq.trans ep.symm) (er.trans ep.symm))
    change A.card≤2*(A.image f \ old).card
    rw [allNew]
    calc
      A.card = ∑ d ∈ A.image f, (A.filter fun p => f p=d).card := Finset.card_eq_sum_card_image f A
      _ ≤ ∑ _d ∈ A.image f, (2:ℕ) := Finset.sum_le_sum (fun d _ => bounded d)
      _ = 2*(A.image f).card := by simp [Nat.mul_comm]

#print axioms half_new_spokes

end Erdos132.ShapeField
