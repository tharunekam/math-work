import RenamedBase
import ScheduledRup

namespace Green17Direct204
open Green17PackedRup Green17Renamed204 Std.Sat

inductive Rows (v : Nat → Bool) : List Nat → Prop
  | nil : Rows v []
  | cons {m : Nat} {ms : List Nat} : Satisfied v m → Rows v ms → Rows v (m::ms)

theorem Rows.valid {v : Nat → Bool} {ms : List Nat} (h : Rows v ms) : ∀ m∈ms,Satisfied v m := by
  induction h with
  | nil => simp
  | cons first _ rest =>
    intro m hm
    rcases List.mem_cons.mp hm with eq | tail
    · subst m;exact first
    · exact rest _ tail

theorem infer (v : Nat → Bool) (opp : ∀ j,v j=true → v (opposite j)=false)
    (m : Nat) (premises : List Nat) (given : Rows v premises)
    (check : run m premises=true) : Satisfied v m :=
  justified v opp m premises given.valid check

theorem binding (emb : Nat → Nat) (localRow globalRow : CNF.Clause Nat) (m : Nat)
    (numeric : mask localRow=m) (renameCheck : rename emb localRow=globalRow) (f : Nat → Bool) :
    Satisfied (truth (fun i => f (emb i))) m ↔ globalRow.eval f=true := by
  rw [←numeric,mask_iff,←renameCheck,eval_rename]

#print axioms infer
#print axioms binding
end Green17Direct204
