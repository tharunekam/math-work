module
prelude
public import FrontierTest

@[expose] public section
namespace A154258.Bits.Multiplicity.Frontier

def noLarger (n bound S T : Nat) (divisors : List Nat) : Bool :=
  (List.range S).all fun s => (List.range T).all fun t =>
    let p := n - (f s + f t ^ 2)
    decide (s ≤ 1 ∨ t ≤ 1 ∨ p ≤ bound ∨ p % 2 ≠ 1 ∨ rough divisors p = false)

abbrev maximumDivisors : List Nat := [3,5,7,11,13,17,19,23,29,31,37,41,43,53,59,61,71,79,89,157,179,227,281,307,311,479,599,619,683,701,727,937,1069,1153,2203,4457,6553,6733,11117,12281,16069,17477,48049,66821,114451,130643,168899,197117,399149,400151,468463,598369,649937,1018987,2027257,2826917,6696853]

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem sharpBox : noLarger 100000004202714 99999954912911 39 21 maximumDivisors = true := by decide +kernel

end A154258.Bits.Multiplicity.Frontier
#print axioms A154258.Bits.Multiplicity.Frontier.sharpBox
