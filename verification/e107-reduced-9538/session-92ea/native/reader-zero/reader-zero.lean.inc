
namespace OMA.E107CompactProof
open Fleet107

private theorem readClause_push_last (db : Array Clause) (c : Clause) :
    readClause (db.push c) db.size = c :=
  congrArg (fun o : Option Clause => o.getD taut)
    (Array.getElem?_push_size (xs := db) (x := c))

private theorem traceChecks_singleton (db : Array Clause) (first : Nat)
    (rest : List Nat) (weaken : Clause) :
    traceChecks db [⟨first, rest, weaken⟩] =
      decide (((withParents db (readClause db first) rest).both weaken) = empty) :=
  congrArg (fun c : Clause => decide (c = empty))
    (readClause_push_last db ((withParents db (readClause db first) rest).both weaken))

private theorem withParents_reader (db : Array Clause) (reader : Nat → Clause)
    (a : Clause) (ids : List Nat) (h : ∀ j ∈ ids, readClause db j = reader j) :
    withParents db a ids = ids.foldl (fun c j => c.resolve (reader j)) a := by
  induction ids generalizing a with
  | nil => rfl
  | cons j js ih =>
    change withParents db (a.resolve (readClause db j)) js =
      js.foldl (fun c k => c.resolve (reader k)) (a.resolve (reader j))
    rw [h j List.mem_cons_self]
    exact ih _ (fun k hk => h k (List.mem_cons_of_mem j hk))

private theorem traceChecks_singleton_reader (db : Array Clause)
    (first : Nat) (rest : List Nat) (weaken : Clause) (reader : Nat → Clause)
    (h : ∀ j ∈ first :: rest, readClause db j = reader j) :
    traceChecks db [⟨first, rest, weaken⟩] =
      decide (((rest.foldl (fun c j => c.resolve (reader j)) (reader first)).both weaken) = empty) := by
  have hp : withParents db (readClause db first) rest =
      rest.foldl (fun c j => c.resolve (reader j)) (reader first) := by
    rw [h first List.mem_cons_self]
    exact withParents_reader db reader (reader first) rest
      (fun j hj => h j (List.mem_cons_of_mem first hj))
  exact (traceChecks_singleton db first rest weaken).trans
    (congrArg (fun c : Clause => decide (c.both weaken = empty)) hp)

#print axioms readClause_push_last
#print axioms traceChecks_singleton
#print axioms withParents_reader
#print axioms traceChecks_singleton_reader

end OMA.E107CompactProof

namespace OMA.E107CompactProof
open Fleet107 OMA.E107TraceSolver

private def lookupZero : Nat → Clause
  | 9317 => ⟨0, (2^444 ||| 2^1850)⟩
  | 8475 => ⟨(2^444), (2^1707)⟩
  | 6634 => ⟨(2^526 ||| 2^1850), (2^1318)⟩
  | 5589 => ⟨(2^396 ||| 2^1707), (2^1032)⟩
  | 3363 => ⟨(2^449 ||| 2^505 ||| 2^1318), 0⟩
  | 1848 => ⟨(2^275 ||| 2^341 ||| 2^1032), 0⟩
  | 9547 => ⟨0, (2^526)⟩
  | 9546 => ⟨0, (2^505)⟩
  | 9543 => ⟨0, (2^396)⟩
  | 9542 => ⟨0, (2^341)⟩
  | 9541 => ⟨0, (2^275)⟩
  | 9536 => ⟨0, (2^449)⟩
  | _ => taut

private def zeroParents : List Nat := [8475, 6634, 5589, 3363, 1848, 9547, 9546, 9543, 9542, 9541, 9536]

private def caseZeroDB : Array Clause := caseDB selectedBase (unitsAt 0)

private def caseZeroAgreement : Prop :=
  ∀ j ∈ 9317 :: zeroParents, readClause caseZeroDB j = lookupZero j

set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private theorem cached_zero_accepts :
    decide (((zeroParents.foldl (fun c j => c.resolve (lookupZero j))
      (lookupZero 9317)).both empty) = empty) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private theorem complete_zero_of_agreement (h : caseZeroAgreement) :
    e107DispatchCase 0 := by
  change traceChecks caseZeroDB [⟨9317, zeroParents, empty⟩] = true
  exact (traceChecks_singleton_reader caseZeroDB 9317 zeroParents empty lookupZero h).trans
    cached_zero_accepts

#print axioms cached_zero_accepts
#print axioms complete_zero_of_agreement

end OMA.E107CompactProof
