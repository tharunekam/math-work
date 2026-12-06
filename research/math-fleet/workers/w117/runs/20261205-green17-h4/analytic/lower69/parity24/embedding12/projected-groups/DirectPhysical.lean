import Std.Sat.CNF.Basic

/-! A directly elaborated curried Boolean elimination theorem for each used original clause. -/
namespace Green17Direct
abbrev Row := List (Nat × Bool)

def Blocked (v : Nat → Bool) : Row → Prop
  | [] => False
  | (n,b)::tail => v n=(!b) → Blocked v tail

private theorem blocked_of_eval (v : Nat → Bool) (row : Row)
    (red : Std.Sat.CNF.Clause.eval v row=true) : Blocked v row := by
  induction row with
  | nil => simp [Std.Sat.CNF.Clause.eval] at red
  | cons q row ih =>
    rcases q with ⟨n,b⟩
    intro opposite
    apply ih
    cases b <;> simpa [Std.Sat.CNF.Clause.eval_cons,opposite] using red

def fits (source : Std.Sat.CNF Nat) (q : Nat × Row) : Bool :=
  if h : q.1<source.clauses.size then
    source.clauses[q.1].all fun l=>q.2.contains l
  else false

theorem physical (source : Std.Sat.CNF Nat) (v : Nat → Bool)
    (model : source.eval v=true) (q : Nat × Row) (ok : fits source q=true) : Blocked v q.2 := by
  unfold fits at ok
  split at ok
  next h =>
    have member : source.clauses[q.1]∈source.clauses :=
      Array.mem_iff_getElem.mpr ⟨q.1,h,rfl⟩
    have yes := Array.all_eq_true_iff_forall_mem.mp model _ member
    obtain ⟨⟨n,b⟩,inside,bit⟩:=List.any_eq_true.mp yes
    have valid:=List.all_eq_true.mp ok (n,b) inside
    apply blocked_of_eval
    exact List.any_eq_true.mpr ⟨(n,b),by simpa using valid,bit⟩
  next => contradiction

#print axioms physical
end Green17Direct
