import PackedRup

/-! A sparse RUP certificate may supply the surviving literal for each unit-propagation hint. -/

namespace Green17PackedRup

def scheduled (falsified : Nat) : List (Nat × Nat) → Bool
  | [] => false
  | (row, unit) :: rows =>
    let live := remaining row falsified
    if live=0 then true else
      (live==2^unit) && scheduled (falsified ||| 2^(opposite unit)) rows

theorem scheduled_implies_run (q : List (Nat × Nat)) (masked : Nat) :
    scheduled masked q=true → run masked (q.map Prod.fst)=true := by
  induction q generalizing masked with
  | nil => simp [scheduled]
  | cons head tail ih =>
    obtain ⟨row,unit⟩ := head
    by_cases dead : remaining row masked=0
    · simp [scheduled,run,dead]
    · simp only [scheduled,if_neg dead,Bool.and_eq_true]
      rintro ⟨heq,rest⟩
      have single := beq_iff_eq.mp heq
      have id : (remaining row masked).log2=unit := by rw [single,Nat.log2_two_pow]
      simp only [List.map_cons,run,if_neg dead,id,Bool.and_eq_true]
      exact ⟨heq,ih _ rest⟩

#print axioms scheduled_implies_run
end Green17PackedRup
