theorem freeze_eq {α : Type} (s : State) (k : State → α) : freeze s k = k s := by
  cases s
  simp only [freeze, stage_eq]

def selected (plan : Array Nat) (s : State) (i : Nat) : Action :=
  pairStage (readRow (rowsFast s)) fun a d =>
  stage (readPoint (remaining s a d)) fun p =>
  stage (plan[i]?.getD p) fun hint =>
  actionFromRow s (a,d) (if hint < board then hint else p)

theorem selected_sound (plan : Array Nat) (s : State) (i : Nat) (c : Nat → Bool)
    (hc : Compatible s c) (hb : NoBlueRuns c) : (selected plan s i).Sound c := by
  simp only [selected, pairStage_eq, stage_eq]
  apply actionFromRow_sound
  · exact hc
  · exact hb

def visit (step : State → Nat → Action) : Nat → State → Nat → Bool
  | 0, _, _ => false
  | n+1, input, i => freeze input fun s =>
    match step s i with
    | .unknown => false
    | .conflict _ _ => true
    | .forced _ _ p => visit step n (choose s p) i
    | .splitAt p => visit step n (choose s p) (2*i+1) && visit step n (erase s p) (2*i+2)

theorem visit_eq (step : State → Nat → Action) (n : Nat) (s : State) (i : Nat) :
    visit step n s i = checkWith step n s i := by
  induction n generalizing s i with
  | zero => rfl
  | succ n ih =>
    simp only [visit, freeze_eq, checkWith]
    cases step s i <;> simp only [ih]

theorem visit_sound (plan : Array Nat) (n : Nat) (s : State) (i : Nat)
    (ok : visit (selected plan) n s i = true) : Closed s :=
  checkWith_sound (selected plan) (selected_sound plan) n s i ((visit_eq _ n s i).symm.trans ok)

#print axioms visit_sound
