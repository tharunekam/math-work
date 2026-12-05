import OMAStatements.S_mo_515077
import ScalarWords

open scoped MatrixGroups

namespace MO515077.RegisteredCentral

open OMA.S_mo_515077

abbrev rotation (n : ℕ) : SL(2, ZMod n) :=
  Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod n)) ModularGroup.S

abbrev translation (n : ℕ) : SL(2, ZMod n) :=
  Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod n)) ModularGroup.T

private theorem listed {n : ℕ} {a : SL(2, ZMod n)} :
    a ∈ generators n ↔ a = rotation n ∨ a = (rotation n)⁻¹ ∨
      a = translation n ∨ a = (translation n)⁻¹ := by
  simp only [generators, rotation, translation, Set.mem_insert_iff, Set.mem_singleton_iff]

private theorem closed_inv (n : ℕ) (x : SL(2, ZMod n)) (hx : x ∈ generators n) :
    x⁻¹ ∈ generators n := by
  rw [listed] at hx ⊢
  rcases hx with rfl | rfl | rfl | rfl <;> simp

private theorem prod_in {G : Type*} [Group G] (H : Subgroup G) (w : List G)
    (h : ∀ a ∈ w, a ∈ H) : w.prod ∈ H := by
  induction w with
  | nil => exact H.one_mem
  | cons a w ih =>
    apply H.mul_mem (h _ (by simp))
    apply ih
    intro b hb
    exact h _ (List.mem_cons_of_mem _ hb)

/-- A shortest word outside both cyclic subgroups uses each generator type. -/
private theorem both_letters {n : ℕ} {z : SL(2, ZMod n)} {w : List (SL(2, ZMod n))}
    (letters : ∀ a ∈ w, a ∈ generators n) (product : w.prod = z)
    (hs : z ∉ Subgroup.zpowers (rotation n)) (ht : z ∉ Subgroup.zpowers (translation n)) :
    (rotation n ∈ w ∨ (rotation n)⁻¹ ∈ w) ∧
      (translation n ∈ w ∨ (translation n)⁻¹ ∈ w) := by
  constructor
  · by_contra h
    apply ht
    rw [← product]
    apply prod_in
    intro a ha
    rcases listed.mp (letters a ha) with eq | eq | eq | eq
    · exact False.elim (h (Or.inl (eq ▸ ha)))
    · exact False.elim (h (Or.inr (eq ▸ ha)))
    · exact eq ▸ Subgroup.mem_zpowers _
    · exact eq ▸ (Subgroup.zpowers _).inv_mem (Subgroup.mem_zpowers _)
  · by_contra h
    apply hs
    rw [← product]
    apply prod_in
    intro a ha
    rcases listed.mp (letters a ha) with eq | eq | eq | eq
    · exact eq ▸ Subgroup.mem_zpowers _
    · exact eq ▸ (Subgroup.zpowers _).inv_mem (Subgroup.mem_zpowers _)
    · exact False.elim (h (Or.inl (eq ▸ ha)))
    · exact False.elim (h (Or.inr (eq ▸ ha)))

/-- In the exact word metric of the registered problem, every one of the four
neighbours of a central involution outside the two cyclic subgroups has
distance exactly one less. -/
theorem central_local_maximum {n D : ℕ} {z : SL(2, ZMod n)}
    (word : HasWordOfLength n z D) (shortest : ∀ d, HasWordOfLength n z d → D ≤ d)
    (central : ∀ x, z * x = x * z) (invol : z⁻¹ = z)
    (hs : z ∉ Subgroup.zpowers (rotation n)) (ht : z ∉ Subgroup.zpowers (translation n)) :
    ∀ a ∈ generators n, ∃ d, D = d+1 ∧ HasWordOfLength n (z*a) d ∧
      ∀ e, HasWordOfLength n (z*a) e → d ≤ e := by
  obtain ⟨w, hw, letters, product⟩ := word
  obtain ⟨hS, hT⟩ := both_letters letters product hs ht
  have step (b : SL(2, ZMod n)) (occ : b ∈ w ∨ b⁻¹ ∈ w) :
      ∃ d, D = d+1 ∧ HasWordOfLength n (z*b) d ∧
        ∀ e, HasWordOfLength n (z*b) e → d ≤ e := by
    have lo : ∀ d, ScalarWords.Spells (fun x => x ∈ generators n) z d → w.length ≤ d := by
      intro d h
      rw [hw]
      exact shortest _ h
    rcases occ with h | h
    · obtain ⟨d, equ, hplus, _, lplus, _⟩ :=
        ScalarWords.both_predecessors (closed_inv n) letters product central invol h lo
      exact ⟨d, hw ▸ equ, hplus, lplus⟩
    · obtain ⟨d, equ, _, hminus, _, lminus⟩ :=
        ScalarWords.both_predecessors (closed_inv n) letters product central invol h lo
      refine ⟨d, hw ▸ equ, ?_, ?_⟩
      · rw [inv_inv] at hminus
        exact hminus
      · rw [inv_inv] at lminus
        exact lminus
  intro a ha
  rcases listed.mp ha with rfl | rfl | rfl | rfl
  · exact step _ hS
  · apply step
    simpa only [inv_inv] using hS.symm
  · exact step _ hT
  · apply step
    simpa only [inv_inv] using hT.symm

#print axioms central_local_maximum

end MO515077.RegisteredCentral
