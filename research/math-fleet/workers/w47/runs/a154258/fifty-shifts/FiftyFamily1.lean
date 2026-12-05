module
prelude
public import FiftyBase
public import Init.Data.Nat.Lemmas
public import Init.Data.List.Nat.Pairwise
public import Init.Data.List.Lemmas
@[expose] public section
namespace A154258.FiftyCore
def family1 : List Witness := [
  ⟨2,2,2⟩,
  ⟨6,5,2⟩,
  ⟨12,4,4⟩,
  ⟨26,2,5⟩,
  ⟨30,5,5⟩,
  ⟨38,7,5⟩,
  ⟨56,10,2⟩,
  ⟨80,10,5⟩,
  ⟨90,11,2⟩,
  ⟨98,11,4⟩,
  ⟨170,2,7⟩,
  ⟨182,7,7⟩,
  ⟨242,13,4⟩,
  ⟨258,11,7⟩,
  ⟨378,14,2⟩,
  ⟨402,13,7⟩,
  ⟨446,5,8⟩,
  ⟨462,8,8⟩,
  ⟨530,11,8⟩,
  ⟨818,14,8⟩,
  ⟨996,16,4⟩,
  ⟨1428,16,8⟩,
  ⟨1598,17,2⟩,
  ⟨1622,17,5⟩,
  ⟨1766,17,7⟩,
  ⟨3026,2,10⟩,
  ⟨3030,5,10⟩,
  ⟨3038,7,10⟩,
  ⟨3080,10,10⟩,
  ⟨3258,13,10⟩,
  ⟨3402,14,10⟩,
  ⟨4182,19,2⟩,
  ⟨4190,19,4⟩,
  ⟨4206,19,5⟩,
  ⟨4350,19,7⟩,
  ⟨4622,17,10⟩,
  ⟨7206,19,10⟩,
  ⟨7922,2,11⟩,
  ⟨7926,5,11⟩,
  ⟨7976,10,11⟩,
  ⟨8010,11,11⟩,
  ⟨8298,14,11⟩,
  ⟨9518,17,11⟩,
  ⟨12102,19,11⟩,
  ⟨17712,22,2⟩,
  ⟨17720,22,4⟩,
  ⟨17736,22,5⟩,
  ⟨17880,22,7⟩,
  ⟨20736,22,10⟩,
  ⟨25632,22,11⟩]

def excluded1 : List Nat := [0,0,1,1,1,4,1,1,1,1,1,7,1,3,1,1,1,1,1,13,1,1,1,0,1,4,1,1,1,13,1,8,1,1,1,1,1,0,1,0,1,1,1,8,1,1,0,3,1,1,1]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem checked1 : family1.length = 50 ∧ family1.all (fun e => good e 1) = true ∧
    ((family1.map Witness.shift).Pairwise (· < ·)) ∧
    (family1.map Witness.shift).getLast? = some 25632 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem moduli1 : ∀ p : Nat, 2 ≤ p → ∃ a < p, ∀ e ∈ family1, e.shift%p ≠ a :=
  all_moduli (rs := excluded1) checked1.1 (by decide)

end A154258.FiftyCore
#print axioms A154258.FiftyCore.checked1
#print axioms A154258.FiftyCore.moduli1
