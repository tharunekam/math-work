import W34Difference

/-! # Half-density bound for positive differences at an actual gap

If a>b belong to a B3 set, the excess of twice the number of positive
differences at most a-b over a-b+1 is bounded by twice the number of labels
strictly between b and a. The estimate applies at every represented gap.
-/

namespace W34DifferencePrefix

open W34Signed W34Difference

noncomputable def positiveThrough (A : Finset ℕ) (T : ℤ) : Finset ℤ :=
  differenceSet A ∩ Finset.Icc 1 T

theorem reflected_overlap {A : Finset ℕ} (h : IsB3 A) {a b : ℕ}
    (ha : a∈A) (hb : b∈A) (hab : b<a) :
    let z := (a:ℤ)-b
    let P := positiveThrough A z
    (P ∩ P.image (fun y => z-y)).card ≤ 2*(A ∩ Finset.Ioo b a).card := by
  classical
  let z := (a:ℤ)-b
  let P := positiveThrough A z
  let B := A ∩ Finset.Ioo b a
  let L := B.image (fun v : ℕ => (a:ℤ)-v)
  let R := B.image (fun u : ℕ => (u:ℤ)-b)
  have hsub : P ∩ P.image (fun y => z-y) ⊆ L ∪ R := by
    intro x hx
    obtain ⟨hxP,hxQ⟩ := Finset.mem_inter.mp hx
    obtain ⟨y,hyP,hyx⟩ := Finset.mem_image.mp hxQ
    obtain ⟨hxd,hxi⟩ := Finset.mem_inter.mp hxP
    obtain ⟨hyd,hyi⟩ := Finset.mem_inter.mp hyP
    obtain ⟨hx1,_⟩ := Finset.mem_Icc.mp hxi
    obtain ⟨hy1,_⟩ := Finset.mem_Icc.mp hyi
    obtain ⟨c,hc,d,hd,hcd⟩ := mem_differenceSet.mp hyd
    have hneg : -y ∈ differenceSet A :=
      mem_differenceSet.mpr ⟨d,hd,c,hc,by omega⟩
    have hstar : x ∈ differenceSet A ∩ translateSet (differenceSet A) ((a:ℤ)-b) := by
      apply Finset.mem_inter.mpr
      refine ⟨hxd,Finset.mem_image.mpr ⟨-y,hneg,?_⟩⟩
      change -y+z=x
      omega
    rw [difference_inter_translate h ha hb (by omega)] at hstar
    rcases Finset.mem_union.mp hstar with hleft | hright
    · obtain ⟨v,hv,hval⟩ := Finset.mem_image.mp hleft
      change (a:ℤ)-v=x at hval
      have hvI : v ∈ Finset.Ioo b a := by
        apply Finset.mem_Ioo.mpr
        dsimp only [z] at hyx
        constructor <;> omega
      exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨v,Finset.mem_inter.mpr ⟨hv,hvI⟩,hval⟩)
    · obtain ⟨u,hu,hval⟩ := Finset.mem_image.mp hright
      change (u:ℤ)-b=x at hval
      have huI : u ∈ Finset.Ioo b a := by
        apply Finset.mem_Ioo.mpr
        dsimp only [z] at hyx
        constructor <;> omega
      exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨u,Finset.mem_inter.mpr ⟨hu,huI⟩,hval⟩)
  have hl : L.card≤B.card := Finset.card_image_le
  have hr : R.card≤B.card := Finset.card_image_le
  have hh := (Finset.card_le_card hsub).trans (Finset.card_union_le L R)
  change (P ∩ P.image (fun y => z-y)).card ≤ 2*B.card
  omega

theorem positive_prefix_bound {A : Finset ℕ} (h : IsB3 A) {a b : ℕ}
    (ha : a∈A) (hb : b∈A) (hab : b<a) :
    2*(positiveThrough A ((a:ℤ)-b)).card ≤ a-b+1+2*(A ∩ Finset.Ioo b a).card := by
  classical
  let z := (a:ℤ)-b
  let P := positiveThrough A z
  let Q := P.image (fun y => z-y)
  have heq : Q.card=P.card := Finset.card_image_of_injective _ (fun y w h => by omega)
  have hsub : P ∪ Q ⊆ Finset.Icc (0:ℤ) z := by
    intro x hx
    rcases Finset.mem_union.mp hx with hx | hx
    · obtain ⟨hl,hr⟩ := Finset.mem_Icc.mp (Finset.mem_inter.mp hx).2
      exact Finset.mem_Icc.mpr ⟨by omega,hr⟩
    · obtain ⟨y,hy,hyx⟩ := Finset.mem_image.mp hx
      obtain ⟨hl,hr⟩ := Finset.mem_Icc.mp (Finset.mem_inter.mp hy).2
      exact Finset.mem_Icc.mpr ⟨by omega,by omega⟩
  have hcu := Finset.card_le_card hsub
  rw [Int.card_Icc] at hcu
  have hover : (P ∩ Q).card ≤ 2*(A ∩ Finset.Ioo b a).card := reflected_overlap h ha hb hab
  have htotal := Finset.card_union_add_card_inter P Q
  change 2*P.card≤a-b+1+2*(A ∩ Finset.Ioo b a).card
  dsimp only [z] at hcu
  omega

end W34DifferencePrefix
