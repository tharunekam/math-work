import PackedClauses
import Formula204

namespace Green17Stage204
open Green17Prefix204 Green17PackedRup

structure Fact where
  value : Nat
  sound : ∀ f : Nat → Bool, LocalModel f → Satisfied (truth (assignment f)) value

def fromClause (c : CheckedClause) : Fact :=
  ⟨mask c.clause, fun f model => (mask_iff (assignment f) c.clause).mpr (c.sound f model)⟩

def fallback : Fact := fromClause (zeroClause 0)

def bits : List Nat → Nat
  | [] => 0
  | x::xs => (1 <<< x) ||| bits xs

end Green17Stage204
