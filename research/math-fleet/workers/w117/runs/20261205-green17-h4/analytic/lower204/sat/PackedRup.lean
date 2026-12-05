import Init

/-! A certified reverse-unit-propagation step on masks of signed literals. -/

namespace Green17PackedRup

def opposite (k : Nat) := if k%2=0 then k+1 else k-1

def remaining (row falsified : Nat) := row ^^^ (row &&& falsified)

def run (falsified : Nat) : List Nat → Bool
  | [] => false
  | row::rows =>
    let live := remaining row falsified
    if live=0 then true else
      let only := live.log2
      (live==2^only) && run (falsified ||| 2^(opposite only)) rows

def Satisfied (truth : Nat → Bool) (row : Nat) : Prop :=
  ∃ j, row.testBit j=true ∧ truth j=true

private theorem contradiction_of_run (v : Nat → Bool)
    (opp : ∀ j, v j=true → v (opposite j)=false) (rows : List Nat)
    (models : ∀ r∈rows, Satisfied v r) (masked : Nat)
    (safe : ∀ j, masked.testBit j=true → v j=false) (computed : run masked rows=true) : False := by
  induction rows generalizing masked with
  | nil => simp [run] at computed
  | cons r rs ih =>
    obtain ⟨j,member,red⟩ := models r (.head _)
    have absent : masked.testBit j=false := by
      cases h : masked.testBit j with
      | false => rfl
      | true => have bad := safe j h;rw [red] at bad;contradiction
    have stays : (remaining r masked).testBit j=true := by
      simp [remaining,member,absent]
    by_cases z : remaining r masked=0
    · simp [z] at stays
    · simp only [run,if_neg z,Bool.and_eq_true] at computed
      have numeral := beq_iff_eq.mp computed.1
      let only := (remaining r masked).log2
      have val : remaining r masked=2^only := numeral
      have same : only=j := by
        rw [val,Nat.testBit_two_pow] at stays
        exact of_decide_eq_true stays
      apply ih (fun q h => models q (.tail _ h)) _ _ computed.2
      intro k bit
      rw [Nat.testBit_or,Bool.or_eq_true] at bit
      rcases bit with old | new
      · exact safe k old
      · rw [Nat.testBit_two_pow] at new
        have eq : opposite only=k := of_decide_eq_true new
        rw [←eq,same]
        exact opp j red

theorem justified (v : Nat → Bool) (opp : ∀ j, v j=true → v (opposite j)=false)
    (target : Nat) (rows : List Nat) (hs : ∀ r∈rows, Satisfied v r)
    (check : run target rows=true) : Satisfied v target := by
  apply Classical.byContradiction
  intro none
  apply contradiction_of_run v opp rows hs target _ check
  intro j bit
  cases h : v j with
  | false => rfl
  | true => exact False.elim (none ⟨j,bit,h⟩)

#print axioms justified
end Green17PackedRup
