import Mathlib.Data.Finset.Sum
import Mathlib.Data.Fintype.Prod
import TrianglePalette

namespace Erickson.TriangleDirections
open Finset

abbrev Vertex (p L e : ℕ) := Option (Fin p ⊕ Side L e)
abbrev Shade (p L e d : ℕ) := Option ((Fin p × Side L e) ⊕ Fin d)

noncomputable def edge {p L e d : ℕ} (hd : d≤L) : Vertex p L e → Vertex p L e → Shade p L e d
  | some (.inl i),some (.inr j) => some (.inl (i,j))
  | some (.inr j),some (.inl i) => some (.inl (i,j))
  | some (.inr x),some (.inr y) => (marker hd x y).map Sum.inr
  | _,_ => none

theorem edge_sym {p L e d : ℕ} (odd : L%2=1) (hd : d≤L) (x y : Vertex p L e) :
    edge hd x y=edge hd y x := by
  rcases x with _|(i|x) <;> rcases y with _|(j|y) <;>
    first | rfl | exact congrArg (Option.map Sum.inr) (marker_symmetric odd hd _ _)

noncomputable def pal {p L e d : ℕ} (hd : d≤L) (U : Finset (Vertex p L e)) :
    Finset (Shade p L e d) :=
  open Classical in
  insert (edge hd none none) (((U ×ˢ U).filter fun xy => xy.1≠xy.2).image fun xy => edge hd xy.1 xy.2)

noncomputable def leftPart {p L e : ℕ} (U : Finset (Vertex p L e)) : Finset (Fin p) :=
  open Classical in univ.filter fun i => some (.inl i)∈U

noncomputable def rightPart {p L e : ℕ} (U : Finset (Vertex p L e)) : Finset (Side L e) :=
  open Classical in univ.filter fun j => some (.inr j)∈U

/-- The palette consists of the background, every selected cross edge, and exactly the
marker colors on the selected right-hand vertices. -/
theorem pal_eq {p L e d : ℕ} (hd : d≤L) (U : Finset (Vertex p L e)) :
    pal hd U=(((leftPart U ×ˢ rightPart U).disjSum (markersSeen hd (rightPart U))).insertNone) := by
  classical
  let S := leftPart U
  let T := rightPart U
  let G := ((S ×ˢ T).disjSum (markersSeen hd T)).insertNone
  have left_mem (k : Shade p L e d) : k∈pal hd U ↔
      k=none ∨ ∃ x∈U, ∃ y∈U, x≠y ∧ edge hd x y=k := by
    simp only [pal,edge,mem_insert,mem_image,mem_filter,mem_product,Prod.exists]
    constructor
    · rintro (z | ⟨a,b,⟨⟨ha,hb⟩,ne⟩,eq⟩)
      · exact Or.inl z
      · exact Or.inr ⟨a,ha,b,hb,ne,eq⟩
    · rintro (z | ⟨a,ha,b,hb,ne,eq⟩)
      · exact Or.inl z
      · exact Or.inr ⟨a,b,⟨⟨ha,hb⟩,ne⟩,eq⟩
  ext k
  change k∈pal hd U ↔ k∈G
  rw [left_mem]
  constructor
  · rintro (rfl | ⟨x,hx,y,hy,xy,rfl⟩)
    · exact none_mem_insertNone
    · have cross (a : Fin p) (b : Side L e)
          (ha : some (.inl a : Fin p ⊕ Side L e)∈U) (hb : some (.inr b : Fin p ⊕ Side L e)∈U) :
          some (Sum.inl (a,b))∈G := by simp [G,S,T,leftPart,rightPart,ha,hb]
      have inside (a b : Side L e) (ha : some (.inr a : Fin p ⊕ Side L e)∈U)
          (hb : some (.inr b : Fin p ⊕ Side L e)∈U) (ne : a≠b) :
          (marker hd a b).map Sum.inr∈G := by
        cases hm : marker hd a b with
        | none => exact none_mem_insertNone
        | some h =>
          simp only [Option.map_some,G,some_mem_insertNone,inr_mem_disjSum,mem_markersSeen]
          exact ⟨a,by simpa [T,rightPart] using ha,b,by simpa [T,rightPart] using hb,ne,hm⟩
      rcases x with _|(a|a) <;> rcases y with _|(b|b) <;>
        first | exact none_mem_insertNone | exact cross _ _ hx hy | exact cross _ _ hy hx
              | exact inside _ _ hx hy (fun eq => xy (by rw [eq]))
  · intro hk
    rcases k with _|(⟨a,b⟩|h)
    · exact Or.inl rfl
    · obtain ⟨ha,hb⟩ : some (.inl a : Fin p ⊕ Side L e)∈U ∧ some (.inr b : Fin p ⊕ Side L e)∈U := by
        simpa only [G,some_mem_insertNone,inl_mem_disjSum,mem_product,S,T,leftPart,rightPart,
          mem_filter,mem_univ,true_and] using hk
      exact Or.inr ⟨_,ha,_,hb,by simp,rfl⟩
    · simp only [G,some_mem_insertNone,inr_mem_disjSum,mem_markersSeen,T,rightPart,
        mem_filter,mem_univ,true_and] at hk
      obtain ⟨x,hx,y,hy,xy,hm⟩ := hk
      exact Or.inr ⟨_,hx,_,hy,by simpa using xy,by simp [edge,hm]⟩

theorem side_card (L e : ℕ) : Fintype.card (Side L e)=3*L+e := by
  simp only [Side,Fintype.card_sum,Fintype.card_fin]
  omega

/-- This finite exact coloring avoids m under an entirely arithmetic exclusion test. -/
theorem triangle_pattern {p L e d m : ℕ} (odd : L%2=1) (hd : d≤L)
    (few_left : 3*L+e+d+1<m)
    (few_right : p*(L+e)+d+1<m)
    (reject : ∀ i : ℕ, 2≤i → i≤p → ¬ i ∣ m-1-d) :
    (pal (p:=p) (e:=e) hd univ=univ) ∧
      ∀ U : Finset (Vertex p L e), (pal hd U).card≠m := by
  classical
  constructor
  · rw [pal_eq]
    have hl : leftPart (univ : Finset (Vertex p L e))=univ := by simp [leftPart]
    have hr : rightPart (univ : Finset (Vertex p L e))=univ := by simp [rightPart]
    rw [hl,hr,all_markers_seen odd hd univ (by rw [card_univ,side_card]; omega)]
    ext v
    rcases v with _|(⟨a,b⟩|h) <;> simp
  · intro U hm
    rw [pal_eq] at hm
    simp only [card_insertNone,card_disjSum,card_product] at hm
    let i := (leftPart U).card
    let j := (rightPart U).card
    let k := (markersSeen hd (rightPart U)).card
    change i*j+k+1=m at hm
    have ip : i≤p := by simpa [i] using (leftPart U).card_le_univ
    have jb : j≤3*L+e := by simpa [j,side_card] using (rightPart U).card_le_univ
    have kd : k≤d := by simpa [k] using (markersSeen hd (rightPart U)).card_le_univ
    have two : 2≤i := by
      by_contra hi
      have h := Nat.mul_le_mul (show i≤1 by omega) jb
      simp only [Nat.one_mul] at h
      omega
    have many : L+e<j := by
      by_contra h
      have h' := Nat.mul_le_mul ip (show j≤L+e by omega)
      omega
    have full : k=d := by
      simp [k,all_markers_seen odd hd (rightPart U) many]
    exact reject i two ip ⟨j,by omega⟩

#print axioms triangle_pattern
end Erickson.TriangleDirections
