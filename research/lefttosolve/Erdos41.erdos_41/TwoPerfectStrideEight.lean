module
prelude
public import SparseTripleHash
public import Init.Data.Nat.Gcd

@[expose] public section
namespace Erdos41.TwoPerfectStrideEight

def row : List Nat := [233731626814,1683887006626,7851322567576,12563699235076,7869009085176,2008069144584,839423041959,537830935239]
def first : Nat := 2513267556
def second : Nat := 2513217425

def fiber (m x : Nat) : List Nat := row.filter (fun y => decide (y % m = x % m))

set_option maxRecDepth 10000
set_option maxHeartbeats 3000000

theorem ordinary : PrefixTransplant.B3 (fun x => x∈row) :=
  SparseTripleHash.b3_of_pass row (fun x => x % 757) (by decide +kernel)

theorem coprime : Nat.gcd first second = 1 := by decide +kernel

theorem both_fibers (x : Nat) (hx : x∈row) :
    (fiber first x).length=2 ∧ (fiber second x).length=2 := by
  have h : row.all (fun v => decide ((fiber first v).length=2 ∧ (fiber second v).length=2))=true := by
    decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp h x hx)

theorem alternating_four : 233731626814+7851322567576+7869009085176+839423041959 =
    1683887006626+12563699235076+2008069144584+537830935239 := by decide +kernel

end Erdos41.TwoPerfectStrideEight
#print axioms Erdos41.TwoPerfectStrideEight.ordinary
#print axioms Erdos41.TwoPerfectStrideEight.coprime
#print axioms Erdos41.TwoPerfectStrideEight.both_fibers
#print axioms Erdos41.TwoPerfectStrideEight.alternating_four
