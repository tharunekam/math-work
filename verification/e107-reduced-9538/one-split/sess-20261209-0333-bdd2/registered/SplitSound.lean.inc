private def splitChainUnpack : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, w => (w % 16384) :: splitChainUnpack n (w >>> 14)

private def splitProof (packed : Nat) : List Step :=
  match splitChainUnpack (packed % 256) (packed >>> 8) with
  | [] => []
  | j :: js => [⟨j, js, empty⟩]

private def traceChecks (db : Array Clause) (steps : List Step) : Bool :=
  decide (readClause (replay db steps) (db.size + steps.length - 1) = empty)

private theorem traceChecks_sound {v : Nat → Bool} (db : Array Clause) (steps : List Step)
    (h : traceChecks db steps = true) : ¬ Valid v db :=
  refute db steps (db.size + steps.length - 1) (of_decide_eq_true h)

private def splitChecks (db : Array Clause) (fallback : Unit → List Step)
    (hint : Option (Nat × Nat × Nat)) : Bool :=
  match hint with
  | none => traceChecks db (fallback ())
  | some (pivot, yes, no) =>
    traceChecks (caseDB db [code pivot true]) (splitProof yes) &&
    traceChecks (caseDB db [code pivot false]) (splitProof no)

private theorem splitChecks_sound {v : Nat → Bool} (db : Array Clause)
    (fallback : Unit → List Step) (hint : Option (Nat × Nat × Nat))
    (ok : splitChecks db fallback hint = true) : ¬ Valid v db := by
  cases hint with
  | none => exact traceChecks_sound db (fallback ()) ok
  | some s =>
    rcases s with ⟨pivot, yes, no⟩
    change (_ && _) = true at ok
    obtain ⟨ht, hf⟩ := Bool.and_eq_true_iff.mp ok
    intro hd
    have hunit : Valid v (caseDB db [code pivot (v pivot)]) := by
      apply valid_more db hd [(pivot, v pivot)]
      intro pair hp
      simp only [List.mem_singleton] at hp
      subst pair
      rfl
    cases hv : v pivot with
    | false =>
      rw [hv] at hunit
      exact traceChecks_sound _ _ hf hunit
    | true =>
      rw [hv] at hunit
      exact traceChecks_sound _ _ ht hunit
