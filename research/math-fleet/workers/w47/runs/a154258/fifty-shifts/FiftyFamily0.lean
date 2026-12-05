module
prelude
public import FiftyBase
public import Init.Data.Nat.Lemmas
public import Init.Data.List.Nat.Pairwise
public import Init.Data.List.Lemmas
@[expose] public section
namespace A154258.FiftyCore
def family0 : List Witness := [
  ⟨9,5,3⟩,
  ⟨11,3,4⟩,
  ⟨17,6,4⟩,
  ⟨27,3,5⟩,
  ⟨35,9,2⟩,
  ⟨59,9,5⟩,
  ⟨65,2,6⟩,
  ⟨69,5,6⟩,
  ⟨77,7,6⟩,
  ⟨119,10,6⟩,
  ⟨171,3,7⟩,
  ⟨177,6,7⟩,
  ⟨237,13,3⟩,
  ⟨297,13,6⟩,
  ⟨441,14,6⟩,
  ⟨585,12,8⟩,
  ⟨611,15,2⟩,
  ⟨635,15,5⟩,
  ⟨779,15,7⟩,
  ⟨1157,2,9⟩,
  ⟨1161,5,9⟩,
  ⟨1169,7,9⟩,
  ⟨1211,10,9⟩,
  ⟨1245,11,9⟩,
  ⟨1389,13,9⟩,
  ⟨1601,17,3⟩,
  ⟨1661,17,6⟩,
  ⟨2585,18,2⟩,
  ⟨2609,18,5⟩,
  ⟨3027,3,10⟩,
  ⟨3059,9,10⟩,
  ⟨3635,15,10⟩,
  ⟨4185,19,3⟩,
  ⟨4245,19,6⟩,
  ⟨5337,19,9⟩,
  ⟨5609,18,10⟩,
  ⟨7929,6,11⟩,
  ⟨7955,9,11⟩,
  ⟨8531,15,11⟩,
  ⟨10505,18,11⟩,
  ⟨10947,21,2⟩,
  ⟨10955,21,4⟩,
  ⟨10971,21,5⟩,
  ⟨11115,21,7⟩,
  ⟨11387,21,8⟩,
  ⟨13971,21,10⟩,
  ⟨17715,22,3⟩,
  ⟨17775,22,6⟩,
  ⟨18867,21,11⟩,
  ⟨20739,4,12⟩]

def excluded0 : List Nat := [0,0,0,1,0,3,0,1,0,1,0,7,0,5,0,1,0,2,0,18,0,1,0,18,0,3,0,1,0,0,0,1,0,1,0,1,0,5,0,1,0,5,0,1,0,1,0,1,0,1,0]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem checked0 : family0.length = 50 ∧ family0.all (fun e => good e 0) = true ∧
    ((family0.map Witness.shift).Pairwise (· < ·)) ∧
    (family0.map Witness.shift).getLast? = some 20739 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem moduli0 : ∀ p : Nat, 2 ≤ p → ∃ a < p, ∀ e ∈ family0, e.shift%p ≠ a :=
  all_moduli (rs := excluded0) checked0.1 (by decide)

end A154258.FiftyCore
#print axioms A154258.FiftyCore.checked0
#print axioms A154258.FiftyCore.moduli0
