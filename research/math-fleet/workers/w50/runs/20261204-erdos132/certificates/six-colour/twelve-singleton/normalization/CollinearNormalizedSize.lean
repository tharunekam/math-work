import CollinearFourAnchorCap
import CollinearFiveAnchor

namespace Erdos132.TwelveSingleton.NormalizedAnchors
open Finset
open scoped Classical
abbrev XY := ℝ × ℝ
def axis (x : ℝ) : XY := (x,0)
def sq (p z : XY) : ℝ := (p.1-z.1)^2+(p.2-z.2)^2

private theorem horizontal_size (A : Finset XY) (L : Finset ℝ) (flat : ∀p∈A, p.2=0)
    (cover : ∀p∈A, ∀z∈A, p≠z → sq p z∈L) : A.card-1≤L.card := by
  classical
  obtain none|some := A.eq_empty_or_nonempty
  · simp [none]
  obtain ⟨m,hm,least⟩ := A.exists_min_image Prod.fst some
  rw [←card_erase_of_mem hm]
  apply card_le_card_of_injOn (fun p => sq p m)
  · intro p hp
    obtain ⟨ne,pa⟩ := mem_erase.mp hp
    exact cover p pa m hm ne
  · intro p hp z hz eq
    have pa := (mem_erase.mp hp).2
    have za := (mem_erase.mp hz).2
    change (p.1-m.1)^2+(p.2-m.2)^2=(z.1-m.1)^2+(z.2-m.2)^2 at eq
    rw [flat p pa,flat z za,flat m hm] at eq
    have square : (p.1-m.1)^2=(z.1-m.1)^2 := by linarith
    have abs := (sq_eq_sq_iff_abs_eq_abs _ _).mp square
    rw [abs_of_nonneg (sub_nonneg.mpr (least p pa)),abs_of_nonneg (sub_nonneg.mpr (least z za))] at abs
    exact Prod.ext (by linarith) ((flat p pa).trans (flat z za).symm)

/-- A normalized 012324 collinear anchor cannot occur among seven distinct
sites with its five anchor distances as their entire palette. -/
theorem five_hue_size (A : Finset XY) (t : ℝ) (good : CollinearFiveAnchor.Separate t)
    (h0 : axis 0∈A) (h1 : axis 1∈A) (h2 : axis 2∈A) (ht : axis t∈A)
    (palette : ∀p∈A, ∀z∈A, p≠z → ∃ i : Fin 5, sq p z=CollinearFiveAnchor.value t i) :
    A.card≤6 := by
  classical
  have flat (p : XY) (hp : p∈A) : p.2=0 := by
    by_contra ne
    have at_distance (r : ℝ) (ha : axis r∈A) : ∃i : Fin 5,
        (p.1-r)^2+p.2^2=CollinearFiveAnchor.value t i := by
      have distinct : p≠axis r := fun h => ne (congrArg Prod.snd h)
      simpa [axis,sq] using palette p hp (axis r) ha distinct
    obtain ⟨a,ha⟩ := at_distance 0 h0
    obtain ⟨b,hb⟩ := at_distance 1 h1
    obtain ⟨d,hd⟩ := at_distance 2 h2
    obtain ⟨e,he⟩ := at_distance t ht
    exact ne (CollinearFiveAnchor.no_vertical_extension t p.1 p.2 good a b d e (by simpa using ha) hb hd he)
  let L := (univ : Finset (Fin 5)).image (CollinearFiveAnchor.value t)
  have cap : L.card≤5 := by simpa [L] using (card_image_le
    (s := (univ : Finset (Fin 5))) (f := CollinearFiveAnchor.value t))
  have size := horizontal_size A L flat (fun p hp z hz ne => by
    obtain ⟨i,eq⟩ := palette p hp z hz ne
    exact mem_image.mpr ⟨i,mem_univ _,eq.symm⟩)
  omega

/-- A normalized 012323 collinear anchor leaves at most two external sites
when all pair lengths lie in the four anchor values and one optional value. -/
theorem four_hue_size (A : Finset XY) (q : ℝ) (good : CollinearFourAnchor.admissible q)
    (h0 : axis 0∈A) (h2 : axis 2∈A) (h3 : axis 3∈A) (h4 : axis 4∈A)
    (palette : ∀p∈A, ∀z∈A, p≠z → ∃ i : Fin 5, sq p z=CollinearFourAnchor.value q i) :
    A.card≤6 := by
  classical
  let C : Finset XY := {axis 0,axis 2,axis 3,axis 4}
  let B := A \ C
  have core : C.card=4 := by norm_num [C,axis]
  have candidate (p : XY) (hp : p∈B) : CollinearFourAnchor.possible q (4*p.1) (16*p.2^2) := by
    obtain ⟨pa,not_anchor⟩ := mem_sdiff.mp hp
    have row (r : ℝ) (hr : axis r∈A) (hc : axis r∈C) : ∃i : Fin 5,
        (p.1-r)^2+p.2^2=CollinearFourAnchor.value q i := by
      have ne : p≠axis r := fun h => not_anchor (h.symm ▸ hc)
      simpa [sq,axis] using palette p pa (axis r) hr ne
    obtain ⟨a,ha⟩ := row 0 h0 (by simp [C])
    obtain ⟨b,hb⟩ := row 2 h2 (by simp [C])
    obtain ⟨d,hd⟩ := row 3 h3 (by simp [C])
    obtain ⟨e,he⟩ := row 4 h4 (by simp [C])
    exact CollinearFourAnchor.coordinate_cases q p.1 p.2 good a b d e (by simpa using ha) hb hd he
  have join (p : XY) (hp : p∈B) (z : XY) (hz : z∈B) (ne : p≠z) :
      CollinearFourAnchor.permitted q p z := by
    obtain ⟨i,eq⟩ := palette p (mem_sdiff.mp hp).1 z (mem_sdiff.mp hz).1 ne
    fin_cases i
    · exact Or.inl eq
    · exact Or.inr (Or.inl eq)
    · exact Or.inr (Or.inr (Or.inl eq))
    · exact Or.inr (Or.inr (Or.inr (Or.inl eq)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr eq)))
  have cap := CollinearFourAnchor.at_most_two_external q B candidate join
  have sub : A⊆B∪C := by
    intro p hp
    by_cases h : p∈C
    · exact mem_union_right _ h
    · exact mem_union_left _ (mem_sdiff.mpr ⟨hp,h⟩)
  have bound := (card_le_card sub).trans (card_union_le B C)
  omega

end Erdos132.TwelveSingleton.NormalizedAnchors
#print axioms Erdos132.TwelveSingleton.NormalizedAnchors.five_hue_size
#print axioms Erdos132.TwelveSingleton.NormalizedAnchors.four_hue_size
