
namespace OMA.E107CompactProof
open Fleet107 OMA.E107TraceSolver

private def readerOne (us : List Nat) (steps : List Step) : Bool :=
  let reader := packedReader packedClause 9538 us
  match steps with
  | [s] => decide (((s.rest.foldl (fun c j => c.resolve (reader j))
                       (reader s.first)).both s.weaken) = empty)
  | _ => false

set_option maxRecDepth 131072 in
private theorem readerOne_sound
    (h : (List.range 9538).map packedClause = selectedBase.toList)
    (us : List Nat) (steps : List Step) (ok : readerOne us steps = true) :
    traceChecks (caseDB selectedBase us) steps = true := by
  cases steps with
  | nil => change false = true at ok; cases ok
  | cons s ss =>
    cases ss with
    | nil =>
      exact (traceChecks_singleton_reader (caseDB selectedBase us) s.first s.rest
        s.weaken (packedReader packedClause 9538 us)
        (fun j _ => caseDB_packed_reader selectedBase packedClause 9538 us j h)).trans ok
    | cons t ts => change false = true at ok; cases ok

private theorem caseDB_more (base : Array Clause) (us vs : List Nat) :
    caseDB (caseDB base us) vs = caseDB base (us ++ vs) := by
  apply Array.ext'
  simp only [caseDB, Array.toList_append,
             List.map_append, List.append_assoc]

private def readerSplit (us : List Nat) (fallback : Unit → List Step)
    (hint : Option (Nat × Nat × Nat)) : Bool :=
  match hint with
  | none => readerOne us (fallback ())
  | some (p,y,n) =>
    readerOne (us ++ [code p true]) (splitProof y) &&
    readerOne (us ++ [code p false]) (splitProof n)

private theorem readerSplit_sound
    (h : (List.range 9538).map packedClause = selectedBase.toList)
    (us : List Nat) (fallback : Unit → List Step) (hint : Option (Nat × Nat × Nat))
    (ok : readerSplit us fallback hint = true) :
    splitChecks (caseDB selectedBase us) fallback hint = true := by
  cases hint with
  | none => exact readerOne_sound h us _ ok
  | some s =>
    rcases s with ⟨p,y,n⟩
    change (_ && _) = true at ok
    obtain ⟨hy,hn⟩ := Bool.and_eq_true_iff.mp ok
    change (_ && _) = true
    rw [caseDB_more, caseDB_more]
    exact Bool.and_eq_true_iff.mpr ⟨readerOne_sound h _ _ hy, readerOne_sound h _ _ hn⟩

private def readerCase (k : Nat) : Bool :=
  let i : Fin 990 := ⟨k % 990, Nat.mod_lt _ (by decide)⟩
  readerSplit (unitsAt i.val) (fun _ => hybridTrace i) (splitHints i.val)

private theorem readerCases_sound
    (h : (List.range 9538).map packedClause = selectedBase.toList)
    (ks : List Nat) (ok : ks.all readerCase = true) :
    ∀ k ∈ ks, e107DispatchCase k := by
  intro k hk
  let i : Fin 990 := ⟨k % 990, Nat.mod_lt _ (by decide)⟩
  exact readerSplit_sound h (unitsAt i.val) (fun _ => hybridTrace i) (splitHints i.val)
    (List.all_eq_true.mp ok k hk)

#print axioms readerOne_sound
#print axioms caseDB_more
#print axioms readerSplit_sound
#print axioms readerCases_sound

set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private theorem readerFirst : [0, 5].all readerCase = true := by decide +kernel

#print axioms readerFirst

private theorem original_samples_of_packed
    (h : (List.range 9538).map packedClause = selectedBase.toList) :
    ∀ k ∈ ([0, 5] : List Nat), e107DispatchCase k :=
  readerCases_sound h [0, 5] readerFirst

#print axioms original_samples_of_packed
end OMA.E107CompactProof
