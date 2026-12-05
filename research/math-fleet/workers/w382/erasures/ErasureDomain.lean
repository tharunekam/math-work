import AdjacentAssembly

namespace Erdos142Interval90.ErasureDomain

/-- Sums of the chosen k binary place values. A recursion branch uses each place at most once. -/
def removed : List Nat → Nat → List Nat
  | _, 0 => [0]
  | [], _+1 => []
  | i::t, k+1 => removed t (k+1) ++ (removed t k).map (fun r => 2^i+r)

/-- All masks obtained by deleting exactly k occupied sites of m. -/
def faces (m k : Nat) : List Nat :=
  (removed ((List.range 45).filter m.testBit) k).map (fun r => m-r)

def bases : List Nat := [31804531573431,32608170874599]
def degrees : List Nat := [2,3]
def allFaces : List Nat := bases.flatMap (fun m => degrees.flatMap (faces m))

theorem listed {base k m : Nat} (hb : base ∈ bases) (hk : k ∈ degrees)
    (hm : m ∈ faces base k) : m ∈ allFaces :=
  List.mem_flatMap.mpr ⟨base,hb,List.mem_flatMap.mpr ⟨k,hk,hm⟩⟩

#print axioms listed
end Erdos142Interval90.ErasureDomain
