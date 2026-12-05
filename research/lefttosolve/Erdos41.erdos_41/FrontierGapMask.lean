module

prelude
public import DyadicDifferences
public import FrontierExactBitset

@[expose] public section

namespace Erdos41.FrontierGapMask

/-- Positive half-differences witnessed by the fixed seed. -/
def gaps (seed : List Nat) : List Nat :=
  seed.flatMap fun a => (seed.filter fun b => decide (b<a ∧ (a-b)%2=0)).map fun b => (a-b)/2

private theorem gap_sound {P : Nat → Prop} (seed : List Nat) (hs : PrefixTransplant.Supported P seed)
    {d : Nat} (hd : d∈gaps seed) : 0<d ∧ DyadicDifferences.Occurs P (2*d) := by
  obtain ⟨a,ha,hm⟩ := List.mem_flatMap.mp hd
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hm
  obtain ⟨hbr,hc⟩ := List.mem_filter.mp hb
  obtain ⟨hlt,hmod⟩ := of_decide_eq_true hc
  exact ⟨by omega,a,b,hs a ha,hs b hbr,by omega⟩

/-- Mark every candidate that exceeds some current entry by a seed half-difference. -/
def marks (seed row : List Nat) : Nat :=
  FrontierBitset.leftShiftUnion (FrontierBitset.leftShiftUnion 1 (gaps seed)) row

theorem marks_excludes {P : Nat → Prop} (hp : PrefixTransplant.B3 P)
    (seed : List Nat) (hs : PrefixTransplant.Supported P seed)
    (row : List Nat) (hr : PrefixTransplant.Supported P row) (x : Nat)
    (hb : (marks seed row).testBit x=true) : ¬P x := by
  obtain ⟨b,hb,d,hd,hx⟩ := FrontierBitset.left_witness _ _ _ hb
  obtain ⟨g,hg,z,hz,hgd⟩ := FrontierBitset.left_witness _ _ _ hd
  have zero := Nat.testBit_one_eq_true_iff_self_eq_zero.mp hz
  obtain ⟨positive,occurs⟩ := gap_sound seed hs hg
  exact DyadicDifferences.shift_excludes hp positive occurs (hr b hb) (by omega)

/-- The standard one-copy mask with optional sparse two-copy and fixed half-gap exclusions. -/
def block (special seed row : List Nat) : Nat :=
  FrontierExactBitset.sparseBlocked special row ||| marks seed row

theorem excludes (special seed : List Nat) {P : Nat → Prop} (hp : PrefixTransplant.B3 P)
    (hs : PrefixTransplant.Supported P seed) (row : List Nat) (hr : PrefixTransplant.Supported P row)
    (x : Nat) (hx : x∉row) (hb : (block special seed row).testBit x=true) : ¬P x := by
  change (FrontierExactBitset.sparseBlocked special row ||| marks seed row).testBit x=true at hb
  rw [Nat.testBit_or] at hb
  cases hf : (FrontierExactBitset.sparseBlocked special row).testBit x with
  | true => exact FrontierExactBitset.sparse_excludes special hp row hr x hx hf
  | false => exact marks_excludes hp seed hs row hr x (by simpa [hf] using hb)

end Erdos41.FrontierGapMask
#print axioms Erdos41.FrontierGapMask.marks_excludes
#print axioms Erdos41.FrontierGapMask.excludes
