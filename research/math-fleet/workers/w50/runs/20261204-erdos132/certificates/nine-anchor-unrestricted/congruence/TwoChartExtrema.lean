prelude
import MinimalNineCoverBank

namespace Erdos132.MinimalNineCover

def extrema : List Nat := [0,3,6,12,18,24,29,34,39,47,49,51,52,55,57,58,59,60,61,62,66,70,73,77,79,81,82,83,102,105,107,109,110,111,112,125,129,130,131,132,135,137,140,141,144,145,148,149,152,166,168,169,171,172,175,176,204,215,216,219,222,224,225,226,236,237,259,300,302]
def absent489 : List Nat := [0,3,6,102,105,110,152,204,259]
def partners : List Nat := [156,165,281,289,569]
def weightsWithout489 : List (Nat × Nat) := [(0,4),(60,3),(102,1),(112,2),(125,4),(135,2),(137,3),(152,3),(169,3),(175,1),(215,3),(224,2),(226,3),(259,5)]
def weightWithout489 (w : Nat) := (weightsWithout489.map fun e =>
  if w.testBit e.1 then e.2 else 0).sum

def extremalGood (r : Nat × Nat) : Bool :=
  (decide (r.1=489) || decide (weightWithout489 r.2≤19)) &&
  ((absent489.all r.2.testBit)==partners.contains r.1) &&
  (decide (r.1≠489) || (absent489.all fun j=> !r.2.testBit j))

theorem extremal_mass : (weightsWithout489.map Prod.snd).sum=39 := by decide +kernel
theorem missing_subset : (absent489.all fun i=>extrema.contains i)=true := by decide +kernel
theorem weighted_extrema : (weightsWithout489.all fun e=>extrema.contains e.1)=true := by decide +kernel
theorem actual_pairs : (extrema.all fun i =>
  ((0x500000000010c0003007ef80400900119bc8003336ffe001a880000fa2447ebe8184630c1000 : Nat).testBit i || (0x18400600220078a3c00038000005439680264807f0a0d60004a5640000001100a041148522924ff : Nat).testBit i))=true := by decide +kernel

end Erdos132.MinimalNineCover
#print axioms Erdos132.MinimalNineCover.extremal_mass
#print axioms Erdos132.MinimalNineCover.missing_subset
#print axioms Erdos132.MinimalNineCover.weighted_extrema
#print axioms Erdos132.MinimalNineCover.actual_pairs
