import Regular14SingleOrbit

namespace Erdos132.RegularFourteenOffsetForcing

open RegularFourteenOffsets RegularFourteenOffsets.Cubic RegularFourteenCoreCounts RegularFourteenPinSound
open RegularFourteenRows RegularFourteenDoubleRing
open scoped Classical

private theorem quotient_of_shared {b : ℝ} (nu : b^2≠1) {x : ℝ} (old : x∈O)
    (newOld : x*b^2∈O) :
    ∃u w : Fin 7,u≠w ∧ oldLength u.val=b^2*oldLength w.val := by
  obtain ⟨j,_,hj⟩ := Finset.mem_image.mp old
  obtain ⟨i,_,hi⟩ := Finset.mem_image.mp newOld
  have eq : oldLength i.val=b^2*oldLength j.val := by rw [hi,hj,mul_comm]
  have nz : value generator (RegularFourteenOffsets.old j.val)≠0 := by
    apply value_ne_of_norm generator_cubic
    exact (show ∀k : Fin 7,(RegularFourteenOffsets.old k.val).norm≠0 by decide +kernel) j
  refine ⟨i,j,?_,eq⟩
  rintro rfl
  apply nu
  exact mul_right_cancel₀ nz (show b^2*oldLength i.val=1*oldLength i.val by simpa using eq.symm)

/-- Three observed old offsets on the secondary orbit force its radius
to be a ratio of primary chords. This step is valid for either phase. -/
theorem ratio (D I : Finset ℝ) (v : Bool) (b : ℝ) (bn : b≠0) (nu : b^2≠1)
    (cap : D.card≤14) (oldD : O⊆D) (rowD : P v b⊆D) (oldI : I⊆O)
    (three : 3≤I.card) (secondary : ∀u∈I,u*b^2∈D) :
    ∃u w : Fin 7,u≠w ∧ oldLength u.val=b^2*oldLength w.val := by
  classical
  by_cases pair : 1<(P v b∩O).card
  · obtain ⟨d,hd,e,he,ne⟩ := Finset.one_lt_card.mp pair
    exact (two_records nu hd he ne).2.1
  by_cases yes : ∃x∈I,x*b^2∈O
  · obtain ⟨x,h,o⟩ := yes
    exact quotient_of_shared nu (oldI h) o
  let S := I.image (fun x => x*b^2)
  have inOld : S⊆scaledOld b := by
    intro x hx
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hx
    exact Finset.mem_image_of_mem _ (oldI hy)
  have inD : S⊆D := by
    intro x hx
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hx
    exact secondary y hy
  have dis : Disjoint S O := by
    apply Finset.disjoint_left.mpr
    intro x hi ho
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hi
    exact yes ⟨y,hy,ho⟩
  have lower : S.card=I.card := Finset.card_image_of_injective _ (fun _ _ e => mul_right_cancel₀ (pow_ne_zero 2 bn) e)
  have cross : P v b∩S⊆P v b∩scaledOld b := fun x h =>
    Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp h).1,inOld (Finset.mem_inter.mp h).2⟩
  have co := (Finset.card_le_card cross).trans (secondary_overlap v b bn nu)
  have bound := three_budget (P v b) S O D rowD inD oldD
  rw [Finset.disjoint_iff_inter_eq_empty.mp dis,Finset.card_empty,oCard,lower,pCard v bn] at bound
  cases v <;> simp at bound co <;> omega

#print axioms ratio

end Erdos132.RegularFourteenOffsetForcing
