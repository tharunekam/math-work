import CircleSpokeTable

namespace Erdos132.CircleSpokeOrders

open Erdos132.CircleSpokeTable

/-- The test is entirely on Nat, and distinguishes every proper positive
exponent from the first return to 1. -/
def test (s : Row) : Bool :=
  decide (s.prime.Prime ∧ 3<s.prime ∧ 0<s.order) &&
  (s.generator^s.order % s.prime == 1) &&
  (List.range s.order).all fun j => j==0 || !(s.generator^j % s.prime == 1)

theorem reflects (s : Row) (h : test s=true) :
    s.prime.Prime ∧ 3<s.prime ∧ 0<s.order ∧
    IsPrimitiveRoot (s.generator : ZMod s.prime) s.order := by
  obtain ⟨ab,all⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨bounds,ret⟩ := Bool.and_eq_true_iff.mp ab
  obtain ⟨hp,large,ht⟩ := of_decide_eq_true bounds
  letI : Fact s.prime.Prime := ⟨hp⟩
  refine ⟨hp,large,ht,IsPrimitiveRoot.mk_of_lt _ ht ?_ ?_⟩
  · have er : s.generator^s.order % s.prime=1 := beq_iff_eq.mp ret
    have cru := congrArg (fun a : ℕ => (a : ZMod s.prime)) er
    simpa only [ZMod.natCast_mod, Nat.cast_pow, Nat.cast_one] using cru
  · intro j pos small eq
    have row := List.all_eq_true.mp all j (List.mem_range.mpr small)
    have nv : s.generator^j % s.prime = 1 := by
      calc
        s.generator^j % s.prime = ((s.generator : ZMod s.prime)^j).val := by
          rw [←Nat.cast_pow,ZMod.val_natCast]
        _ = 1 := by rw [eq,ZMod.val_one'' s.prime hp.ne_one]
    simp [pos.ne',nv] at row

def checkedRows : List Row := [
  ⟨4,5,2,3⟩,
  ⟨5,11,4,2⟩,
  ⟨6,7,3,4⟩,
  ⟨7,43,21,2⟩,
  ⟨8,17,9,4⟩,
  ⟨9,19,4,4⟩,
  ⟨10,31,27,5⟩,
  ⟨11,67,64,4⟩,
  ⟨12,13,2,6⟩,
  ⟨13,53,16,6⟩,
  ⟨14,43,8,7⟩,
  ⟨15,31,9,6⟩,
  ⟨16,97,8,8⟩,
  ⟨17,103,64,8⟩,
  ⟨18,37,4,9⟩,
  ⟨19,191,69,8⟩,
  ⟨20,41,36,10⟩,
  ⟨21,43,9,10⟩,
  ⟨22,67,8,11⟩,
  ⟨23,47,4,10⟩,
  ⟨24,73,52,12⟩,
  ⟨25,101,16,12⟩,
  ⟨26,53,4,13⟩,
  ⟨27,109,81,12⟩,
  ⟨28,113,81,14⟩,
  ⟨29,59,4,14⟩,
  ⟨30,61,4,15⟩,
  ⟨31,311,91,14⟩,
  ⟨32,97,28,16⟩,
  ⟨33,67,4,16⟩,
  ⟨34,103,27,17⟩,
  ⟨35,71,4,16⟩,
  ⟨36,73,25,18⟩,
  ⟨37,149,16,18⟩,
  ⟨38,191,38,19⟩,
  ⟨39,157,81,18⟩,
  ⟨40,241,41,20⟩,
  ⟨41,83,4,20⟩,
  ⟨42,127,27,21⟩,
  ⟨43,173,16,20⟩,
  ⟨44,89,9,22⟩,
  ⟨45,181,16,21⟩,
  ⟨46,139,8,22⟩,
  ⟨47,283,64,22⟩,
  ⟨48,97,25,23⟩,
  ⟨49,197,16,23⟩,
  ⟨50,151,27,24⟩,
  ⟨51,103,4,24⟩]

theorem all_checked : checkedRows.all test=true := by decide +kernel

theorem row_properties {s : Row} (h : s∈checkedRows) :
    s.prime.Prime ∧ 3<s.prime ∧ 0<s.order ∧
    IsPrimitiveRoot (s.generator : ZMod s.prime) s.order :=
  reflects s (List.all_eq_true.mp all_checked s h)

#print axioms Erdos132.CircleSpokeOrders.reflects
#print axioms Erdos132.CircleSpokeOrders.all_checked
#print axioms Erdos132.CircleSpokeOrders.row_properties

end Erdos132.CircleSpokeOrders
