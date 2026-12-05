import OMAStatements.S_mo_515077

open scoped MatrixGroups

namespace CayleyGrowth.CentralSign

abbrev rotation (n : ℕ) : SL(2, ZMod n) :=
  Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod n)) ModularGroup.S

lemma rotation_inv (n : ℕ) : (rotation n)⁻¹ = -(rotation n) := by
  change (Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod n)) ModularGroup.S)⁻¹ = _
  rw [← map_inv, ModularGroup.S_inv]
  exact Matrix.SpecialLinearGroup.coe_int_neg _

/-- Replacing one rotation by its inverse negates the product of the entire word
while preserving its precise length and all of its other generator letters. -/
theorem neg_spelling_of_rotation (n : ℕ) (pre post : List (SL(2, ZMod n)))
    (r : SL(2, ZMod n)) (hr : r = rotation n ∨ r = (rotation n)⁻¹)
    (hword : ∀ x ∈ pre ++ r :: post, x ∈ OMA.S_mo_515077.generators n) :
    OMA.S_mo_515077.HasWordOfLength n (-(pre ++ r :: post).prod)
      (pre ++ r :: post).length := by
  have hneg : -r ∈ OMA.S_mo_515077.generators n := by
    rcases hr with rfl | rfl
    · rw [← rotation_inv]
      simp [OMA.S_mo_515077.generators, rotation]
    · rw [rotation_inv, neg_neg]
      simp [OMA.S_mo_515077.generators, rotation]
  refine ⟨pre ++ (-r) :: post, by simp, ?_, ?_⟩
  · intro x hx
    rcases List.mem_append.mp hx with hpre | htail
    · exact hword x (List.mem_append_left _ hpre)
    · rcases List.mem_cons.mp htail with rfl | hpost
      · exact hneg
      · exact hword x (List.mem_append_right _ (List.mem_cons_of_mem _ hpost))
  · simp [List.prod_append, List.prod_cons, mul_neg, neg_mul]

/-- A witness for the actual registered word predicate containing either rotation
letter gives a same-length witness for the negative of its endpoint. -/
theorem neg_word_of_mem_rotation (n : ℕ) (g : SL(2, ZMod n)) (d : ℕ)
    (word : List (SL(2, ZMod n))) (hlen : word.length = d)
    (hword : ∀ x ∈ word, x ∈ OMA.S_mo_515077.generators n)
    (hprod : word.prod = g)
    (hrot : rotation n ∈ word ∨ (rotation n)⁻¹ ∈ word) :
    OMA.S_mo_515077.HasWordOfLength n (-g) d := by
  obtain ⟨r, hr, hm⟩ : ∃ r ∈ word, r = rotation n ∨ r = (rotation n)⁻¹ := by
    rcases hrot with h | h
    · exact ⟨_, h, Or.inl rfl⟩
    · exact ⟨_, h, Or.inr rfl⟩
  obtain ⟨pre, post, heq⟩ := List.mem_iff_append.mp hr
  subst word
  rw [← hprod, ← hlen]
  exact neg_spelling_of_rotation n pre post r hm hword

abbrev translation (n : ℕ) : SL(2, ZMod n) :=
  Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod n)) ModularGroup.T

/-- A word ending outside the translation subgroup necessarily uses a rotation.
Consequently its negative is also reached in the same number of letters. -/
theorem neg_word_of_not_translation {n d : ℕ} {g : SL(2, ZMod n)}
    (hg : g ∉ Subgroup.zpowers (translation n))
    (hw : OMA.S_mo_515077.HasWordOfLength n g d) :
    OMA.S_mo_515077.HasWordOfLength n (-g) d := by
  classical
  obtain ⟨word, hlen, hletters, hprod⟩ := hw
  apply neg_word_of_mem_rotation n g d word hlen hletters hprod
  by_contra h
  push_neg at h
  apply hg
  rw [← hprod]
  apply Subgroup.list_prod_mem
  intro x hx
  have hx' := hletters x hx
  change x ∈ ({rotation n, (rotation n)⁻¹, translation n, (translation n)⁻¹} :
    Set (SL(2, ZMod n))) at hx'
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx'
  rcases hx' with rfl | rfl | rfl | rfl
  · exact (h.1 hx).elim
  · exact (h.2 hx).elim
  · exact Subgroup.mem_zpowers _
  · exact (Subgroup.zpowers (translation n)).inv_mem (Subgroup.mem_zpowers _)

/-- All shortest-word layers of the canonical problem are centrally symmetric
away from the union of the two translation cosets. -/
theorem shortest_layer_neg_iff {n d : ℕ} {g : SL(2, ZMod n)}
    (hg : g ∉ Subgroup.zpowers (translation n))
    (hneg : -g ∉ Subgroup.zpowers (translation n)) :
    (OMA.S_mo_515077.HasWordOfLength n g d ∧
      ∀ e < d, ¬ OMA.S_mo_515077.HasWordOfLength n g e) ↔
    (OMA.S_mo_515077.HasWordOfLength n (-g) d ∧
      ∀ e < d, ¬ OMA.S_mo_515077.HasWordOfLength n (-g) e) := by
  have same (e : ℕ) : OMA.S_mo_515077.HasWordOfLength n g e ↔
      OMA.S_mo_515077.HasWordOfLength n (-g) e := by
    constructor
    · exact neg_word_of_not_translation hg
    · intro h
      simpa only [neg_neg] using neg_word_of_not_translation hneg h
  simp_rw [← same]

end CayleyGrowth.CentralSign

#print axioms CayleyGrowth.CentralSign.rotation_inv
#print axioms CayleyGrowth.CentralSign.neg_spelling_of_rotation
#print axioms CayleyGrowth.CentralSign.neg_word_of_mem_rotation

#print axioms CayleyGrowth.CentralSign.neg_word_of_not_translation
#print axioms CayleyGrowth.CentralSign.shortest_layer_neg_iff
