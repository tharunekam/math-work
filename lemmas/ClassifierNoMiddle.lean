import ClassifierCoordinates
import ClassifierIncidenceMatching

/-! # No minimum distance component of size six through seventeen
Session sess-20261210-0059-a615. -/
namespace Cage70.Fiber
open Matrix Finset

lemma card_in (A : Finset V) : Fintype.card {x // x ∈ A} = A.card :=
  Fintype.card_coe A

lemma card_out (A : Finset V) : Fintype.card {x // x ∉ A} = 35 - A.card := by
  have e := Fintype.card_congr (Equiv.sumCompl (fun x : V => x ∈ A))
  rw [Fintype.card_sum, card_in] at e
  change A.card + Fintype.card {x // x ∉ A} = 35 at e
  omega

lemma separate {D : Mat} {A : Finset V} (ha : Closed D A) {i j : V}
    (hi : i ∈ A) (hj : j ∉ A) : D i j = 0 := by
  by_contra ne
  have e := ha i j ne
  simp [ind,hi,hj] at e

theorem no_middle {B D E : Mat} (h : Frame B D E) (ht : Frame Bᵀ E D)
    {A : Finset V} (ha : Closed D A) (lo : 6 ≤ (A.card : ℤ)) (hi : (A.card : ℤ) ≤ 17)
    (mp : least D A.card) (ml : least E A.card) : False := by
  classical
  obtain ⟨a14,l21,b1,b3,ext2⟩ := force_sizes h ht ha lo hi mp ml
  let L := level (hit B A) 2
  have cn : L.card = 21 := by exact_mod_cast (show (L.card : ℤ) = 21 from l21)
  have hl : Closed E L := level_closed (transport h.lines h.points h.dual ha) 2
  obtain ⟨z,row,col⟩ := matching_counts h b1 b3 ext2
  obtain ⟨e,idn⟩ := matching h row col
  let a : Fin 14 ≃ {x // x ∈ A} := Fintype.equivOfCardEq (by rw [Fintype.card_fin,card_in,a14])
  let b : Fin 21 ≃ {x // x ∉ A} := Fintype.equivOfCardEq
    (by rw [Fintype.card_fin,card_out,a14])
  let c : Fin 14 ≃ {x // x ∉ L} := Fintype.equivOfCardEq
    (by rw [Fintype.card_fin,card_out,cn])
  let p : Label := (Equiv.sumCongr a b).trans (Equiv.sumCompl (fun x => x ∈ A))
  let l : Label := ((Equiv.sumCongr c (b.trans e)).trans
    (Equiv.sumComm _ _)).trans (Equiv.sumCompl (fun x => x ∈ L))
  apply coordinates_impossible h ht p l
  · intro i j
    exact no_entry h (a i).property (z _ (c j).property)
  · intro i j
    change B (b i) (e (b j)) = _
    rw [idn]
    by_cases eij : i = j
    · subst j; simp
    · rw [if_neg (b.injective.ne eij), if_neg eij]
  · intro i j
    exact separate ha (a i).property (b j).property
  · intro i j
    rw [h.lines.symm]
    exact separate hl (e (b j)).property (c i).property

end Cage70.Fiber
#print axioms Cage70.Fiber.no_middle
