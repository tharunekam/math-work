import E19PaletteTransport
import E19MappedFamily

namespace E19PhysicalPalette
open E19Certificate E19MappedFamily E19PaletteTransport

private theorem models_block {L : Family} {source : List Nat}
    (asMasks : large L = decoded source) {b : Block} (hb : b ∈ large L) :
    ∃ m ∈ source, decode m = b := by
  rw [asMasks] at hb
  simpa only [decoded,List.mem_toFinset,List.mem_map] using hb

/-- A proper coloring of the row masks supplies a proper coloring of the actual
large Finsets, even if the input list repeats a mask. -/
theorem five_on_blocks {L : Family} {source : List Nat} (asMasks : large L = decoded source)
    (five : Colorable 5 source) :
    ∃ c : (large L) → Fin 5, ∀ A B : (large L), A ≠ B →
      (A.val ∩ B.val).Nonempty → c A ≠ c B := by
  classical
  obtain ⟨c,proper⟩ := five
  let mask (a : large L) := Classical.choose (models_block asMasks a.property)
  have spec (a : large L) : mask a ∈ source ∧ decode (mask a) = a.val :=
    Classical.choose_spec (models_block asMasks a.property)
  refine ⟨fun a => c (mask a),?_⟩
  intro a b distinct meet
  apply proper (mask a) (spec a).1 (mask b) (spec b).1
  · intro eq
    apply distinct
    apply Subtype.ext
    exact (spec a).2.symm.trans ((congrArg decode eq).trans (spec b).2)
  · obtain ⟨v,hv⟩ := meet
    have both := Finset.mem_inter.mp hv
    have ha : v ∈ decode (mask a) := (spec a).2.symm ▸ both.1
    have hb : v ∈ decode (mask b) := (spec b).2.symm ▸ both.2
    have xa : (mask a).testBit v.val = true := (Finset.mem_filter.mp ha).2
    have xb : (mask b).testBit v.val = true := (Finset.mem_filter.mp hb).2
    intro disjoint
    have no : (0 : Nat).testBit v.val ≠ true := by simp
    apply no
    calc
      (0 : Nat).testBit v.val = (mask a &&& mask b).testBit v.val :=
        congrArg (fun n : Nat => n.testBit v.val) disjoint.symm
      _ = true := by simp only [Nat.testBit_and,xa,xb,Bool.and_self]

/-- A missing encoded site and the fixed hole give two distinct absent points. -/
theorem support_le_eleven {L : Family} {source : List Nat}
    (asMasks : large L = decoded source) (bounded : ∀ m ∈ source, m < 2^12)
    (small : Missing 12 source) : ((large L).biUnion id).card ≤ 11 := by
  classical
  obtain ⟨i,hi,unused⟩ := small
  let v : Point := ⟨i,by omega⟩
  have different : v ≠ (12 : Point) := by
    intro eq
    have h := congrArg Fin.val eq
    change i = 12 at h
    omega
  have never (n : Point) (hn : ∀ m ∈ source, m.testBit n.val = false)
      (a : Block) (ha : a ∈ large L) : n ∉ a := by
    obtain ⟨m,hm,rfl⟩ := models_block asMasks ha
    intro mem
    have bit : m.testBit n.val = true := (Finset.mem_filter.mp mem).2
    rw [hn m hm] at bit
    contradiction
  have missV := never v unused
  have hole : ∀ a ∈ large L, (12 : Point) ∉ a := by
    apply never
    intro m hm
    exact Nat.testBit_lt_two_pow (bounded m hm)
  have subset : (large L).biUnion id ⊆ ((Finset.univ : Finset Point).erase 12).erase v := by
    intro x hx
    obtain ⟨a,ha,hx⟩ := Finset.mem_biUnion.mp hx
    refine Finset.mem_erase.mpr ⟨?_,Finset.mem_erase.mpr ⟨?_,Finset.mem_univ _⟩⟩
    · intro eq
      subst x
      exact missV a ha hx
    · intro eq
      subst x
      exact hole a ha hx
  calc
    ((large L).biUnion id).card ≤ (((Finset.univ : Finset Point).erase 12).erase v).card :=
      Finset.card_le_card subset
    _ = 11 := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨different, Finset.mem_univ _⟩),
          Finset.card_erase_of_mem (Finset.mem_univ (12 : Point))]; decide

/-- The actual thirteen-color conclusion for a twelve-site family whose large
blocks cannot receive five colors. The remaining census input is a representative
in the specified checked catalog. -/
theorem color_critical_of_classified {L : Family} {source : List Nat}
    (asMasks : large L = decoded source) (bounded : ∀ m ∈ source, m < 2^12)
    (support : ((large L).biUnion id).card = 12)
    (critical : ¬ ∃ c : (large L) → Fin 5, ∀ A B : (large L), A ≠ B →
      (A.val ∩ B.val).Nonempty → c A ≠ c B)
    (minimum : ∀ b ∈ L, 2 ≤ b.card)
    (linear : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (classified : Classified source) :
    ∃ c : L → Fin 13, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B := by
  rcases classified with small | five | ⟨target,code,equiv,ok⟩
  · have cap := support_le_eleven asMasks bounded small
    omega
  · exact False.elim (critical (five_on_blocks asMasks five))
  · exact color_represented source (target,code) asMasks equiv 13 (by decide) ok minimum linear

theorem color_critical_from_catalog {L : Family} {source : List Nat} {catalog : List (List Nat)}
    (asMasks : large L = decoded source) (bounded : ∀ m ∈ source, m < 2^12)
    (support : ((large L).biUnion id).card = 12)
    (critical : ¬ ∃ c : (large L) → Fin 5, ∀ A B : (large L), A ≠ B →
      (A.val ∩ B.val).Nonempty → c A ≠ c B)
    (minimum : ∀ b ∈ L, 2 ≤ b.card)
    (linear : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (verified : E19PaletteJoin.CoveredList catalog)
    (represented : ∃ model ∈ catalog, E19Unordered.Equivalent 12 source model) :
    ∃ c : L → Fin 13, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B :=
  color_critical_of_classified asMasks bounded support critical minimum linear
    (classify_from_catalog verified represented)

end E19PhysicalPalette
#print axioms E19PhysicalPalette.five_on_blocks
#print axioms E19PhysicalPalette.support_le_eleven
#print axioms E19PhysicalPalette.color_critical_from_catalog
#print axioms E19PhysicalPalette.color_critical_of_classified
