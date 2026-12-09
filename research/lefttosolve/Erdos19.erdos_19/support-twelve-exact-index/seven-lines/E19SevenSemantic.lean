import E19SevenExisting

/-! A semantic twelve-coloring of the completed mask family for every
independently classified rank-seven geometry. -/
namespace E19SevenExisting
open E19Packed

private theorem unpack_masks (ms : List Nat) (code : Nat) :
    (unpack ms code).map Prod.fst = ms := by
  induction ms generalizing code with
  | nil => rfl
  | cons m ms ih => simp [unpack, ih]

/-- The colors of rows selected by an accepted table properly color its
distinct, intersecting point masks. -/
theorem coloring_of_checked (ms : List Nat) (code k : Nat)
    (checked : good k (ms,code) = true) :
    ∃ c : { m : Nat // m ∈ keys ms } → Fin k, ∀ a b, a ≠ b →
      (a.val &&& b.val) ≠ 0 → c a ≠ c b := by
  classical
  let rows := unpack (keys ms) code
  have valid : rows.all (fun a => decide (a.2 < k) && rows.all fun b =>
      a.1 == b.1 || a.2 != b.2 || (a.1 &&& b.1) == 0) = true := by
    simp only [good, tableOK, Bool.and_eq_true, and_assoc] at checked
    exact checked.2.2
  have existsRow (r : { m : Nat // m ∈ keys ms }) :
      ∃ t ∈ rows, t.1 = r.val := by
    apply List.mem_map.mp
    rw [show rows.map Prod.fst = keys ms from unpack_masks _ _]
    exact r.property
  let pick (r : { m : Nat // m ∈ keys ms }) := Classical.choose (existsRow r)
  have spec (r : { m : Nat // m ∈ keys ms }) := Classical.choose_spec (existsRow r)
  have fact (r : { m : Nat // m ∈ keys ms }) :=
    Bool.and_eq_true_iff.mp (List.all_eq_true.mp valid (pick r) (spec r).1)
  let paint (r : { m : Nat // m ∈ keys ms }) : Fin k :=
    ⟨(pick r).2, of_decide_eq_true (fact r).1⟩
  refine ⟨paint, ?_⟩
  intro a b unequal meet same
  have unequalRows : (pick a).1 ≠ (pick b).1 := by
    intro eq
    exact unequal (Subtype.ext (((spec a).2.symm.trans eq).trans (spec b).2))
  have eqColor : (pick a).2 = (pick b).2 := congrArg Fin.val same
  have ok := List.all_eq_true.mp (fact a).2 (pick b) (spec b).1
  have disjoint : (pick a).1 &&& (pick b).1 = 0 := by
    simpa [unequalRows,eqColor] using ok
  have ha : (pick a).1 = a.val := (spec a).2
  have hb : (pick b).1 = b.val := (spec b).2
  rw [ha, hb] at disjoint
  exact meet disjoint

theorem certified_family (masks : List Nat) (member : masks ∈ independentModels) :
    ∃ c : { m : Nat // m ∈ keys masks } → Fin 12, ∀ a b, a ≠ b →
      (a.val &&& b.val) ≠ 0 → c a ≠ c b := by
  obtain ⟨code, checked⟩ := table_for masks member
  exact coloring_of_checked masks code 12 checked

#print axioms coloring_of_checked
#print axioms certified_family
end E19SevenExisting
