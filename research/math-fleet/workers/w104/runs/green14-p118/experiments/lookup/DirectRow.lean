import CheckedLookup
namespace Green14Lookup

def upperIndex (left a d offset stepSize : Nat) : Nat :=
  let candidate := offset + stepSize
  if left >>> (stride * (a + candidate * d)) = 0 then offset else candidate

def upperPoint (left a d : Nat) : Nat :=
  stage (upperIndex left a d 0 8) fun i =>
  stage (upperIndex left a d i 4) fun j =>
  stage (upperIndex left a d j 2) fun k =>
  a + upperIndex left a d k 1 * d

def splitChoice (left a d : Nat) (plan : Array Nat) (i : Nat) : Nat :=
  match plan[i]? with
  | some hint => if hint < board then hint else upperPoint left a d
  | none => upperPoint left a d

def directRow (plan : Array Nat) (s : State) (i a d : Nat) : Action :=
  if 0 < d ∧ d ≤ 15 ∧ a+14*d < board then
    stage (remaining s a d) fun left =>
      if left = 0 then .conflict a d else
      stage (readPoint left) fun p =>
        if p < board ∧ left = point p then .forced a d p
        else .splitAt (splitChoice left a d plan i)
  else .unknown

theorem directRow_sound (plan : Array Nat) (s : State) (i a d : Nat) (c : Nat → Bool)
    (hc : Compatible s c) (hb : NoBlueRuns c) : (directRow plan s i a d).Sound c := by
  have good := raw_sound s (some (a,d)) 0 false c hc hb
  by_cases valid : 0 < d ∧ d ≤ 15 ∧ a+14*d < board
  · simp only [directRow, rawAction, if_pos valid, stage_eq] at good ⊢
    by_cases zero : remaining s a d = 0
    · simpa only [if_pos zero] using good
    · simp only [if_neg zero] at good ⊢
      by_cases onlyPoint : readPoint (remaining s a d) < board ∧ remaining s a d = point (readPoint (remaining s a d))
      · simpa only [if_pos onlyPoint] using good
      · simp only [if_neg onlyPoint, Action.Sound]
  · simp only [directRow, if_neg valid, Action.Sound]

def directStep (plan : Array Nat) (s : State) (i : Nat) : Action :=
  pairStage (readRow (rowsFast s)) fun a d => directRow plan s i a d

theorem directStep_sound (plan : Array Nat) (s : State) (i : Nat) (c : Nat → Bool)
    (hc : Compatible s c) (hb : NoBlueRuns c) : (directStep plan s i).Sound c := by
  simp only [directStep,pairStage_eq]
  apply directRow_sound <;> assumption

theorem visitDirect_sound (plan : Array Nat) (n : Nat) (s : State) (i : Nat)
    (tested : visit (directStep plan) n s i = true) : Closed s :=
  checkWith_sound (directStep plan) (directStep_sound plan) n s i ((visit_eq _ n s i).symm.trans tested)
#print axioms visitDirect_sound
end Green14Lookup
