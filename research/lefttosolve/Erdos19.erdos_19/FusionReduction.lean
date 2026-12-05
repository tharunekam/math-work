import Mathlib

open Finset

namespace Erdos19Packing

/-- A coloring of a finite linear support family by the n clique indices. -/
def HasSupportColoring {n : ℕ} (K : Finset (Finset (Fin n))) : Prop :=
  ∃ c : Finset (Fin n) → Fin n, ∀ A ∈ K, ∀ D ∈ K, A ≠ D →
    (A ∩ D).Nonempty → c A ≠ c D

/-- Every two distinct disjoint supports have a third support meeting both. -/
def SupportDiameterTwo {n : ℕ} (K : Finset (Finset (Fin n))) : Prop :=
  ∀ A ∈ K, ∀ D ∈ K, A ≠ D → Disjoint A D →
    ∃ F ∈ K, (F ∩ A).Nonempty ∧ (F ∩ D).Nonempty

/-- If no support meets both of two disjoint supports, unite them into a single
support. This reduces the cardinality and preserves linearity. Pulling a coloring
back along the identification colors the original family. -/
theorem fuse_distant_supports {n : ℕ} (K : Finset (Finset (Fin n)))
    (ranks : ∀ F ∈ K, 2 ≤ F.card)
    (linear : ∀ F ∈ K, ∀ G ∈ K, F ≠ G → (F ∩ G).card ≤ 1)
    {A D : Finset (Fin n)} (aK : A ∈ K) (dK : D ∈ K) (ne : A ≠ D) (apart : Disjoint A D)
    (separate : ∀ F ∈ K, ¬ ((F ∩ A).Nonempty ∧ (F ∩ D).Nonempty)) :
    ∃ T : Finset (Finset (Fin n)), T.card < K.card ∧
      (∀ F ∈ T, 2 ≤ F.card) ∧
      (∀ F ∈ T, ∀ G ∈ T, F ≠ G → (F ∩ G).card ≤ 1) ∧
      (HasSupportColoring T → HasSupportColoring K) := by
  classical
  let S := (K.erase A).erase D
  let J := A ∪ D
  let T := insert J S
  have inK : S ⊆ K := (erase_subset _ _).trans (erase_subset _ _)
  have old (F) (hF : F ∈ S) : F ≠ A ∧ F ≠ D :=
    ⟨(mem_erase.mp (mem_erase.mp hF).2).1, (mem_erase.mp hF).1⟩
  have small : T.card < K.card := by
    have rmA := card_erase_add_one aK
    have rmD := card_erase_add_one (mem_erase.mpr ⟨ne.symm, dK⟩ : D ∈ K.erase A)
    have add := card_insert_le J S
    change S.card + 1 = (K.erase A).card at rmD
    change (insert J S).card < K.card
    omega
  have cross (F) (hF : F ∈ S) : (F ∩ J).card ≤ 1 := by
    have capA := linear F (inK hF) A aK (old F hF).1
    have capD := linear F (inK hF) D dK (old F hF).2
    by_cases hitsA : (F ∩ A).Nonempty
    · have miss := not_nonempty_iff_eq_empty.mp (fun h => separate F (inK hF) ⟨hitsA,h⟩)
      simpa only [J, inter_union_distrib_left, miss, union_empty] using capA
    · have miss := not_nonempty_iff_eq_empty.mp hitsA
      simpa only [J, inter_union_distrib_left, miss, empty_union] using capD
  refine ⟨T, small, ?_, ?_, ?_⟩
  · intro F hF
    rcases mem_insert.mp hF with rfl | h
    · exact (ranks A aK).trans (card_le_card (subset_union_left : A ⊆ A ∪ D))
    · exact ranks F (inK h)
  · intro F hF G hG diff
    rcases mem_insert.mp hF with rfl | hf <;> rcases mem_insert.mp hG with rfl | hg
    · exact (diff rfl).elim
    · simpa only [inter_comm J G] using cross G hg
    · exact cross F hf
    · exact linear F (inK hf) G (inK hg) diff
  · rintro ⟨c,good⟩
    let image (F : Finset (Fin n)) := if F = A ∨ F = D then J else F
    have land (F) (hF : F ∈ K) : image F ∈ T := by
      by_cases replace : F = A ∨ F = D
      · simp only [image,if_pos replace,T,mem_insert_self]
      · simp only [image,if_neg replace]
        exact mem_insert_of_mem (mem_erase.mpr
          ⟨fun h => replace (Or.inr h),mem_erase.mpr ⟨fun h => replace (Or.inl h),hF⟩⟩)
    have contains (F : Finset (Fin n)) : F ⊆ image F := by
      by_cases replace : F = A ∨ F = D
      · simp only [image,if_pos replace]
        rcases replace with rfl | rfl
        · exact subset_union_left
        · exact subset_union_right
      · simp only [image,if_neg replace,Subset.rfl]
    have notJ (F) (hF : F ∈ K) (other : ¬ (F = A ∨ F = D)) : F ≠ J := by
      intro eqn
      have lim := linear A aK F hF (fun h => other (Or.inl h.symm))
      have sub : A ⊆ F := by rw [eqn]; exact subset_union_left
      rw [inter_eq_left.mpr sub] at lim
      have lower := ranks A aK
      omega
    refine ⟨fun F => c (image F), ?_⟩
    intro F hF G hG diff hit
    apply good _ (land F hF) _ (land G hG)
    · by_cases rF : F = A ∨ F = D <;> by_cases rG : G = A ∨ G = D
      · rcases rF with rfl | rfl <;> rcases rG with rfl | rfl
        · exact (diff rfl).elim
        · exact (not_disjoint_iff_nonempty_inter.mpr hit apart).elim
        · exact (not_disjoint_iff_nonempty_inter.mpr hit apart.symm).elim
        · exact (diff rfl).elim
      · simpa only [image,if_pos rF,if_neg rG] using (notJ G hG rG).symm
      · simpa only [image,if_neg rF,if_pos rG] using notJ F hF rF
      · simpa only [image,if_neg rF,if_neg rG] using diff
    · obtain ⟨x,hx⟩ := hit
      exact ⟨x,mem_inter.mpr ⟨contains F (mem_inter.mp hx).1, contains G (mem_inter.mp hx).2⟩⟩

/-- For fixed n it suffices to color the linear support families whose
intersection graph has diameter at most two. -/
theorem support_coloring_of_diameter_two {n : ℕ}
    (solve : ∀ K : Finset (Finset (Fin n)), (∀ F ∈ K, 2 ≤ F.card) →
      (∀ F ∈ K, ∀ G ∈ K, F ≠ G → (F ∩ G).card ≤ 1) →
      SupportDiameterTwo K → HasSupportColoring K)
    (K : Finset (Finset (Fin n))) (ranks : ∀ F ∈ K, 2 ≤ F.card)
    (linear : ∀ F ∈ K, ∀ G ∈ K, F ≠ G → (F ∩ G).card ≤ 1) : HasSupportColoring K := by
  classical
  suffices all : ∀ m (S : Finset (Finset (Fin n))), S.card = m →
      (∀ F ∈ S, 2 ≤ F.card) →
      (∀ F ∈ S, ∀ G ∈ S, F ≠ G → (F ∩ G).card ≤ 1) → HasSupportColoring S by
    exact all K.card K rfl ranks linear
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro S size rank lin
    by_cases found : ∃ A ∈ S, ∃ D ∈ S, A ≠ D ∧ Disjoint A D ∧
        ∀ F ∈ S, ¬ ((F ∩ A).Nonempty ∧ (F ∩ D).Nonempty)
    · obtain ⟨A,ha,D,hd,ne,apart,none⟩ := found
      obtain ⟨T,lt,rankT,linT,lift⟩ := fuse_distant_supports S rank lin ha hd ne apart none
      exact lift (ih T.card (by omega) T rfl rankT linT)
    · apply solve S rank lin
      intro A ha D hd ne apart
      by_contra missing
      exact found ⟨A,ha,D,hd,ne,apart,fun F hf hits => missing ⟨F,hf,hits⟩⟩

end Erdos19Packing
