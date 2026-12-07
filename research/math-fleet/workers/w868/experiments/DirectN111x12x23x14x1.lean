module
prelude
public import W868Draft.UnitPropagation

@[expose] public section

namespace W868.DirectN111x12x23x14x1

open Std.Sat W868.UnitPropagation

/- Case n11-1x1-2x2-3x1-4x1. DIMACS SHA-256 ba46ef720ea8ffef313e1f8210720a833acbff79294517e1cfdc14587c7b6a2a. LRAT SHA-256 a0b788d568d4ebb0e1ba91193a9141e3b4d739d31167dd779a6d44f04880472e. -/

private theorem holds_cons (a : Nat → Bool) {c : Clause} {cs : List Clause}
    (h : c.eval a = true) (hs : ∀ d ∈ cs, d.eval a = true) :
    ∀ d ∈ c :: cs, d.eval a = true := List.forall_mem_cons.mpr ⟨h, hs⟩

private theorem holds_nil (a : Nat → Bool) :
    ∀ d ∈ ([] : List Clause), d.eval a = true := by simp

def hints0 : List Clause := [
    [(12, true)],
    [(15, true)],
    [(10, false), (15, false), (23, false)],
    [(10, true), (11, true)],
    [(10, true), (27, true)],
    [(11, false), (12, false), (27, false)]]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem check0 : rup [(23, false)] hints0 = true := by rfl

def hints1 : List Clause := [
    [(15, true)],
    [(23, true), (30, true)],
    [(11, true), (23, true)],
    [(11, false), (15, false), (30, false)]]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem check1 : rup [(23, true)] hints1 = true := by rfl

def hints2 : List Clause := [
    [(23, false)],
    [(23, true)]]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem check2 : rup [] hints2 = true := by rfl

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem no_assignment (a : Nat → Bool)
    (c367 : CNF.Clause.eval a [(10, false), (15, false), (23, false)] = true)
    (c368 : CNF.Clause.eval a [(11, false), (12, false), (27, false)] = true)
    (c369 : CNF.Clause.eval a [(11, false), (15, false), (30, false)] = true)
    (c397 : CNF.Clause.eval a [(10, true), (11, true)] = true)
    (c401 : CNF.Clause.eval a [(12, true)] = true)
    (c409 : CNF.Clause.eval a [(15, true)] = true)
    (c421 : CNF.Clause.eval a [(23, true), (30, true)] = true)
    (c456 : CNF.Clause.eval a [(10, true), (27, true)] = true)
    (c460 : CNF.Clause.eval a [(11, true), (23, true)] = true)
    : False := by
    have c463 := rup_sound [(23, false)] hints0 check0 a (holds_cons a c401 (holds_cons a c409 (holds_cons a c367 (holds_cons a c397 (holds_cons a c456 (holds_cons a c368 (holds_nil a)))))))
    have c464 := rup_sound [(23, true)] hints1 check1 a (holds_cons a c409 (holds_cons a c421 (holds_cons a c460 (holds_cons a c369 (holds_nil a)))))
    have c465 := rup_sound [] hints2 check2 a (holds_cons a c463 (holds_cons a c464 (holds_nil a)))
    exact Bool.false_ne_true c465

end W868.DirectN111x12x23x14x1

#print axioms W868.DirectN111x12x23x14x1.no_assignment
