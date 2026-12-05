import Std

namespace FleetHelpers.ResidualPacking

abbrev Clause := List Nat

/-- Every active clause contains at least one unselected pair. -/
def Hits (clauses : List Clause) (chosen : Nat → Bool) : Prop :=
  ∀ q ∈ clauses, ∃ i ∈ q, chosen i = false

private def disjointFrom (q r : Clause) : Bool := q.all fun i => decide (i ∉ r)

def separated : List Clause → Bool
  | [] => true
  | q :: rest => rest.all (disjointFrom q) && separated rest

/-- A packing consists of original clauses supported on available pairs, with
no pair shared between different packed clauses. -/
def verify (clauses : List Clause) (available : List Nat) (pack : List Clause) : Bool :=
  pack.all (fun q => decide (q ∈ clauses) && q.all (fun i => decide (i ∈ available))) &&
    separated pack

private theorem count_hits (pack : List Clause) (absent : List Nat)
    (sep : separated pack = true)
    (hit : ∀ q ∈ pack, ∃ i ∈ q, i ∈ absent) : pack.length ≤ absent.length := by
  induction pack generalizing absent with
  | nil => simp
  | cons q rest ih =>
    obtain ⟨outside,tail⟩ := Bool.and_eq_true_iff.mp sep
    obtain ⟨x,hx,ha⟩ := hit q (by simp)
    have next : ∀ r ∈ rest, ∃ i ∈ r, i ∈ absent.erase x := by
      intro r hr
      obtain ⟨y,hy,hm⟩ := hit r (List.mem_cons_of_mem _ hr)
      have dis := List.all_eq_true.mp outside r hr
      have notIn : x ∉ r := of_decide_eq_true (List.all_eq_true.mp dis x hx)
      have diff : y ≠ x := fun e => notIn (e ▸ hy)
      exact ⟨y,hy,(List.mem_erase_of_ne diff).mpr hm⟩
    have smaller := ih (absent.erase x) tail next
    have pos : 0 < absent.length := by
      cases absent with
      | nil => simp at ha
      | cons a l => simp
    rw [List.length_erase_of_mem ha] at smaller
    simp only [List.length_cons]
    omega

private theorem partition (l : List Nat) (chosen : Nat → Bool) :
    (l.filter chosen).length + (l.filter (fun i => !(chosen i))).length = l.length := by
  induction l with
  | nil => rfl
  | cons i rest ih =>
    cases h : chosen i <;> simp [h] <;> omega

theorem bound {clauses : List Clause} {available : List Nat} {pack : List Clause}
    (checked : verify clauses available pack = true) (chosen : Nat → Bool)
    (valid : Hits clauses chosen) :
    (available.filter chosen).length + pack.length ≤ available.length := by
  obtain ⟨supported,separate⟩ := Bool.and_eq_true_iff.mp checked
  have witness : ∀ q ∈ pack, ∃ i ∈ q, i ∈ available.filter (fun j => !(chosen j)) := by
    intro q hq
    obtain ⟨original,subset⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp supported q hq)
    obtain ⟨i,hi,no⟩ := valid q (of_decide_eq_true original)
    exact ⟨i,hi,List.mem_filter.mpr ⟨of_decide_eq_true (List.all_eq_true.mp subset i hi),
      by simp [no]⟩⟩
  have required := count_hits _ _ separate witness
  have total := partition available chosen
  omega

/-- A verified packing leaf rejects every completion requiring too many
remaining present pairs on this residual support. -/
theorem reject {clauses : List Clause} {available : List Nat} {pack : List Clause} {need : Nat}
    (checked : verify clauses available pack = true) (short : available.length < need + pack.length)
    (chosen : Nat → Bool) (valid : Hits clauses chosen)
    (demand : need ≤ (available.filter chosen).length) : False := by
  have h := bound checked chosen valid
  omega

#print axioms bound
#print axioms reject
end FleetHelpers.ResidualPacking
