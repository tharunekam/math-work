import IntegralAnchor

namespace Erdos132.IntegralAnchor

def choices {α : Type} : List α → Nat → List (List α)
  | _, 0 => [[]]
  | [], _+1 => []
  | a::as, k+1 => (choices as k).map (a::·) ++ choices as (k+1)

theorem mem_choices {α : Type} {xs ys : List α} (sub : List.Sublist ys xs) :
    ys ∈ choices xs ys.length := by
  induction sub with
  | slnil => simp [choices]
  | @cons ys xs a h ih =>
    cases ys with
    | nil => simp [choices]
    | cons y ys =>
      simp only [List.length_cons,choices]
      exact List.mem_append_right _ ih
  | @cons_cons ys xs a h ih =>
    simp only [List.length_cons,choices]
    exact List.mem_append_left _ (List.mem_map.mpr ⟨ys,ih,rfl⟩)

def Datum.group (d : Datum) (m : Nat) : List Profile :=
  d.profiles.filter fun r => r.singles.any (fun p => p.1 == m)

def Datum.baseCount (d : Datum) (j : Nat) : Nat :=
  (List.range 36).countP fun t => ((d.word >>> (3*t))%8)==j

def Datum.load (d : Datum) (rows : List Profile) (j : Nat) : Nat :=
  d.baseCount j + (rows.map (fun r => r.counts.getD j 0)).sum

def Datum.obstructed (d : Datum) (rows : List Profile) : Bool :=
  let old := List.range d.lengths.length
  (old.any fun j => 14 < d.load rows j) ||
  (d.lengths.length==6 && old.all (fun j => 4 < d.load rows j))

def Datum.terminal (d : Datum) : Bool :=
  (List.range d.missing.length).all fun m =>
    (choices (d.group m) 4).all d.obstructed

/-- Four distinct admissible rows in one singleton-length group either exceed
the global cap or already make every one of the six old lengths too frequent
to be the second rare length. -/
theorem terminal_alternative {d : Datum} (h : d.terminal=true) {m : Nat}
    (hm : m<d.missing.length) {rows : List Profile} (sub : rows.Sublist (d.group m))
    (four : rows.length=4) :
    (∃ j<d.lengths.length,14<d.load rows j) ∨
      (d.lengths.length=6 ∧ ∀ j<d.lengths.length,4<d.load rows j) := by
  have each := List.all_eq_true.mp h m (List.mem_range.mpr hm)
  have casesDone := List.all_eq_true.mp each rows (four ▸ mem_choices sub)
  rcases Bool.or_eq_true_iff.mp casesDone with large | allBig
  · obtain ⟨j,hj,excess⟩ := List.any_eq_true.mp large
    exact Or.inl ⟨j,List.mem_range.mp hj,of_decide_eq_true excess⟩
  · obtain ⟨len,lows⟩ := Bool.and_eq_true_iff.mp allBig
    exact Or.inr ⟨eq_of_beq len,fun j hj =>
      of_decide_eq_true (List.all_eq_true.mp lows j (List.mem_range.mpr hj))⟩

end Erdos132.IntegralAnchor
#print axioms Erdos132.IntegralAnchor.mem_choices
#print axioms Erdos132.IntegralAnchor.terminal_alternative
