import Init

namespace Erdos132.FiveColourPacking

abbrev Four := Nat × Nat × Nat × Nat

def index (w u : Four) : Nat :=
  w.1*u.1 + w.2.1*u.2.1 + w.2.2.1*u.2.2.1 + w.2.2.2*u.2.2.2

def exponents (d : Nat) : List Four :=
  (List.range (d+1)).flatMap fun a =>
    (List.range (d-a+1)).flatMap fun b =>
      (List.range (d-a-b+1)).flatMap fun c =>
        (List.range (d-a-b-c+1)).map fun e => (a,b,c,e)

theorem mem_exponents {a b c e d : Nat} (h : a+b+c+e ≤ d) :
    (a,b,c,e) ∈ exponents d := by
  unfold exponents
  apply List.mem_flatMap.mpr
  refine ⟨a,List.mem_range.mpr (by omega),?_⟩
  apply List.mem_flatMap.mpr
  refine ⟨b,List.mem_range.mpr (by omega),?_⟩
  apply List.mem_flatMap.mpr
  refine ⟨c,List.mem_range.mpr (by omega),?_⟩
  exact List.mem_map.mpr ⟨e,List.mem_range.mpr (by omega),rfl⟩

def keys (d : Nat) (w : Four) : List (Four × Nat) :=
  (exponents d).map fun x => (x,index w x)

def injectiveTable (rows : List (Four × Nat)) : Bool :=
  rows.all fun a => rows.all fun b => a.2 != b.2 || a.1 == b.1

theorem encoded_injective {d : Nat} {w : Four} (good : injectiveTable (keys d w) = true)
    {x y : Four} (hx : x ∈ exponents d) (hy : y ∈ exponents d)
    (same : index w x = index w y) : x = y := by
  have ax : (x,index w x) ∈ keys d w := List.mem_map.mpr ⟨x,hx,rfl⟩
  have ay : (y,index w y) ∈ keys d w := List.mem_map.mpr ⟨y,hy,rfl⟩
  have both := List.all_eq_true.mp (List.all_eq_true.mp good _ ax) _ ay
  simpa [same] using both

set_option maxRecDepth 150000
set_option maxHeartbeats 0

theorem cubic : injectiveTable (keys 3 (1,15,18,23)) = true := by decide +kernel
theorem quartic : injectiveTable (keys 4 (1,24,37,41)) = true := by decide +kernel
theorem quintic : injectiveTable (keys 5 (1,16,66,72)) = true := by decide +kernel

end Erdos132.FiveColourPacking
#print axioms Erdos132.FiveColourPacking.mem_exponents
#print axioms Erdos132.FiveColourPacking.encoded_injective
#print axioms Erdos132.FiveColourPacking.cubic
#print axioms Erdos132.FiveColourPacking.quartic
#print axioms Erdos132.FiveColourPacking.quintic
