import OMAStatements.S_mo_515077
import TwistedWords

open scoped MatrixGroups

namespace CayleyGrowth.RegisteredTwisted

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

private theorem outside_of_flip {G : Type*} [Group G] {z b : G}
    (h : z*b*z⁻¹=b⁻¹) (hne : b ≠ b⁻¹) : z ∉ Subgroup.zpowers b := by
  intro hz
  obtain ⟨k,rfl⟩ := Subgroup.mem_zpowers_iff.mp hz
  have comm : b^k*b=b*b^k := (Commute.refl b).zpow_left k
  apply hne
  rw [←h,comm]
  group

/-- A marking-inverting endpoint has four strict predecessors in the exact
registered metric, provided that the two generator types are not involutions. -/
theorem marking_inverting_local_maximum {n D : ℕ} {z : SL(2,ZMod n)}
    (word : HasWordOfLength n z D) (shortest : ∀ d, HasWordOfLength n z d → D ≤ d)
    (flip : ∀ a ∈ generators n, z*a*z⁻¹=a⁻¹)
    (hs : rotation n ≠ (rotation n)⁻¹) (ht : translation n ≠ (translation n)⁻¹) :
    ∀ a ∈ generators n, ∃ d, D = d+1 ∧ HasWordOfLength n (z*a) d ∧
      ∀ e, HasWordOfLength n (z*a) e → d ≤ e := by
  obtain ⟨w, hw, letters, product⟩ := word
  have S_mem : rotation n ∈ generators n := listed.mpr (Or.inl rfl)
  have T_mem : translation n ∈ generators n := listed.mpr (Or.inr (Or.inr (Or.inl rfl)))
  obtain ⟨hS,hT⟩ := both_letters letters product
    (outside_of_flip (flip _ S_mem) hs) (outside_of_flip (flip _ T_mem) ht)
  have stable : ∀ a ∈ generators n, z*a*z⁻¹ ∈ generators n := by
    intro a ha
    rw [flip a ha]
    exact closed_inv n a ha
  have step (b : SL(2,ZMod n)) (hb : b ∈ generators n) (occ : b ∈ w ∨ b⁻¹ ∈ w) :
      ∃ d, D=d+1 ∧ HasWordOfLength n (z*b) d ∧
        ∀ e, HasWordOfLength n (z*b) e → d ≤ e := by
    obtain ⟨d,eq,reach⟩ : ∃ d, w.length=d+1 ∧ HasWordOfLength n (z*b) d := by
      rcases occ with h | h
      · obtain ⟨d,he,_,hp⟩ := TwistedWords.both_predecessors letters product stable (flip b hb) h
        exact ⟨d,he,hp⟩
      · obtain ⟨d,he,hm,_⟩ := TwistedWords.both_predecessors letters product stable
          (flip b⁻¹ (closed_inv n _ hb)) h
        exact ⟨d,he,by simpa only [inv_inv] using hm⟩
    have hD : D=d+1 := hw ▸ eq
    refine ⟨d,hD,reach,?_⟩
    intro e h
    apply TwistedWords.neighbor_lower_bound (a:=b⁻¹) (z:=z) (A:=fun x => x ∈ generators n)
      (fun i hi => hD ▸ shortest i hi) (closed_inv n _ hb)
    simpa only [inv_inv] using h
  intro a ha
  rcases listed.mp ha with rfl | rfl | rfl | rfl
  · exact step _ S_mem hS
  · apply step _ (closed_inv n _ S_mem)
    simpa only [inv_inv] using hS.symm
  · exact step _ T_mem hT
  · apply step _ (closed_inv n _ T_mem)
    simpa only [inv_inv] using hT.symm

end CayleyGrowth.RegisteredTwisted

#print axioms CayleyGrowth.RegisteredTwisted.marking_inverting_local_maximum
