import BinaryInsertions

/-! The exact degree-q family at orders q²+1 through q²+q. -/

namespace W68BinaryUpper

open SimpleGraph W68AffineHost W68BinaryInsertions

variable {F : Type*} [Field F] [CharP F 2] [DecidableEq F]

abbrev Points (S : Finset F) := (F × F) ⊕ {x // x ∈ S}

def colOf {S : Finset F} : Points S → F
  | .inl p => p.1
  | .inr c => c.1

def Adj (S : Finset F) : Points S → Points S → Prop
  | .inl p, .inl w => p ≠ w ∧ p.2 + w.2 = p.1 * w.1 ∧
    (p.1 ≠ w.1 ∨ (p.1 ∉ S ∧ w.1 ∉ S))
  | .inl p, .inr c => p.1 = c.1
  | .inr c, .inl p => p.1 = c.1
  | .inr _, .inr _ => False

def graph (S : Finset F) : SimpleGraph (Points S) where
  Adj := Adj S
  symm.symm a b h := by
    cases a with
    | inr c => cases b <;> exact h
    | inl p =>
      cases b with
      | inr c => exact h
      | inl w =>
        refine ⟨h.1.symm, ?_, ?_⟩
        · simpa only [add_comm, mul_comm] using h.2.1
        · rcases h.2.2 with h | h
          · exact Or.inl h.symm
          · exact Or.inr ⟨h.2, h.1⟩
  loopless.irrefl a h := by cases a with
    | inl p => exact h.1 rfl
    | inr c => exact h

instance (S : Finset F) : DecidableRel (graph S).Adj := by
  intro u v
  cases u <;> cases v <;> unfold graph <;> dsimp [Adj] <;> infer_instance

def embedding (S : Finset F) : Points S ↪ Vertex F where
  toFun
    | .inl p => .point p.1 p.2
    | .inr c => .center c.1
  inj' := by
    rintro (p | c) (w | b) h
    · exact congrArg Sum.inl (Prod.ext (Vertex.point.inj h).1 (Vertex.point.inj h).2)
    · cases h
    · cases h
    · exact congrArg Sum.inr (Subtype.ext (Vertex.center.inj h))

theorem embeds (S : Finset F) {u v : Points S} (h : (graph S).Adj u v) :
    (host F).Adj (embedding S u) (embedding S v) := by
  rcases u with p | c <;> rcases v with w | b
  · exact ⟨fun he => h.1 (Prod.ext (Vertex.point.inj he).1 (Vertex.point.inj he).2), h.2.1⟩
  · exact ⟨by intro he; cases he, h⟩
  · exact ⟨by intro he; cases he, h⟩
  · exact False.elim h

def neighbor (S : Finset F) (p : F × F) (x : F) : Points S :=
  if hx : x = p.1 ∧ x ∈ S then .inr ⟨x, hx.2⟩ else .inl (x, p.1 * x + p.2)

private theorem col_neighbor (S : Finset F) (p : F × F) (x : F) :
    colOf (neighbor S p x) = x := by
  unfold neighbor
  split <;> rfl

private theorem adj_neighbor (S : Finset F) (h0 : 0 ∈ S) (p : F × F) (x : F) :
    (graph S).Adj (.inl p) (neighbor S p x) := by
  unfold neighbor
  split
  next h => exact h.1.symm
  next h =>
    refine ⟨?_, ?_, ?_⟩
    · intro eq
      have he : p.1 = x := congrArg Prod.fst eq
      have hy : p.2 = p.1 * x + p.2 := congrArg Prod.snd eq
      subst x
      have hz : p.1 * p.1 = 0 := by linear_combination -hy
      have hx : p.1 = 0 := (mul_eq_zero.mp hz).elim id id
      exact h ⟨rfl, by rw [hx]; exact h0⟩
    · change p.2 + (p.1 * x + p.2) = p.1 * x
      rw [add_left_comm, CharTwo.add_self_eq_zero, add_zero]
    · by_cases he : p.1 = x
      · subst x
        have hn : p.1 ∉ S := fun hs => h ⟨rfl, hs⟩
        exact Or.inr ⟨hn, hn⟩
      · exact Or.inl he

private theorem from_neighbor (S : Finset F) (p : F × F) {v : Points S}
    (h : (graph S).Adj (.inl p) v) : neighbor S p (colOf v) = v := by
  cases v with
  | inr c =>
    have hc : c.1 = p.1 ∧ c.1 ∈ S := ⟨h.symm, c.2⟩
    simp only [colOf, neighbor, dif_pos hc]
  | inl w =>
    have hc : ¬ (w.1 = p.1 ∧ w.1 ∈ S) := by
      rintro ⟨he, hm⟩
      rcases h.2.2 with hn | hn
      · exact hn he.symm
      · exact hn.2 hm
    simp only [colOf, neighbor, dif_neg hc]
    apply congrArg Sum.inl
    apply Prod.ext rfl
    change p.1 * w.1 + p.2 = w.2
    calc
      _ = (p.2 + w.2) + p.2 := by rw [h.2.1]
      _ = w.2 + (p.2 + p.2) := by ring
      _ = _ := by rw [CharTwo.add_self_eq_zero, add_zero]

variable [Fintype F]

theorem degree_point (S : Finset F) (h0 : 0 ∈ S) (p : F × F) :
    (graph S).degree (.inl p) = Fintype.card F := by
  have hi : Function.Injective (neighbor S p) := by
    intro x y h
    simpa only [col_neighbor] using congrArg colOf h
  have key : (graph S).neighborFinset (.inl p) = Finset.univ.image (neighbor S p) := by
    ext v
    rw [mem_neighborFinset, Finset.mem_image]
    constructor
    · intro h
      exact ⟨colOf v, Finset.mem_univ _, from_neighbor S p h⟩
    · rintro ⟨x, _, rfl⟩
      exact adj_neighbor S h0 p x
  rw [← card_neighborFinset_eq_degree, key, Finset.card_image_of_injective _ hi, Finset.card_univ]

theorem degree_center (S : Finset F) (c : {x // x ∈ S}) :
    (graph S).degree (.inr c) = Fintype.card F := by
  let e : F ↪ Points S := ⟨fun y => .inl (c.1, y), fun _ _ h => congrArg Prod.snd (Sum.inl.inj h)⟩
  have key : (graph S).neighborFinset (.inr c) = Finset.univ.map e := by
    ext v
    rw [mem_neighborFinset, Finset.mem_map]
    constructor
    · intro h
      cases v with
      | inl w => exact ⟨w.2, Finset.mem_univ _, congrArg Sum.inl (Prod.ext h.symm rfl)⟩
      | inr b => exact False.elim h
    · rintro ⟨y, _, rfl⟩
      rfl
  rw [← card_neighborFinset_eq_degree, key, Finset.card_map, Finset.card_univ]

theorem upper_interval {r : ℕ} (hr : 1 ≤ r) (room : r ≤ Fintype.card F) :
    Realized ((Fintype.card F) ^ 2 + r) (Fintype.card F) := by
  classical
  have count : (Finset.univ.erase (0 : F)).card = Fintype.card F - 1 :=
    (Finset.card_erase_of_mem (Finset.mem_univ _)).trans (by rw [Finset.card_univ])
  obtain ⟨T, hT, ht⟩ := Finset.exists_subset_card_eq
    (show r - 1 ≤ (Finset.univ.erase (0 : F)).card by omega)
  let S := insert 0 T
  have hzero : 0 ∈ S := Finset.mem_insert_self _ _
  have notzero : 0 ∉ T := fun h => (Finset.mem_erase.mp (hT h)).1 rfl
  have size : S.card = r := by rw [Finset.card_insert_of_notMem notzero, ht]; omega
  have reg : ∀ v, (graph S).degree v = Fintype.card F := by
    rintro (p | c)
    · exact degree_point S hzero p
    · exact degree_center S c
  have h := repeated_insertions 0 (Fintype.card F) (graph S) (embedding S) (embeds S) reg
    (fun i => Fin.elim0 i) (fun i => Fin.elim0 i) (fun i => Fin.elim0 i)
  simpa only [Points, Fintype.card_sum, Fintype.card_prod, Fintype.card_coe,
    size, Nat.add_zero, pow_two] using h

#print axioms W68BinaryUpper.embeds
#print axioms W68BinaryUpper.degree_point
#print axioms W68BinaryUpper.degree_center
#print axioms W68BinaryUpper.upper_interval

end W68BinaryUpper
