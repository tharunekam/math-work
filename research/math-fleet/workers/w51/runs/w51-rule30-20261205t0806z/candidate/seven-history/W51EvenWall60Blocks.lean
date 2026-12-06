import W51EvenWall60Calibration

/-! A numerical leaf checks sixteen consecutive chunks.  Adjacent
intervals may be combined without re-evaluating their bit planes. -/
namespace W51.EvenWall60Blocks

open W51.EvenWallCheck W51.EvenWall60Calibration

def verified (c : Nat) : Bool :=
  decide (last113 c=target c) && (if c=1400 then check 60 115 18 c else true)

def Chunks (lo count : Nat) : Prop := ∀ c, lo≤c → c<lo+count → verified c=true

theorem block_of_fin (lo count : Nat) (h : ∀ i : Fin count, verified (lo+i.val)=true) :
    Chunks lo count := by
  intro c lower upper
  have eq : lo+(c-lo)=c := by omega
  simpa only [eq] using h ⟨c-lo,by omega⟩

theorem combine {lo a b : Nat} (first : Chunks lo a) (second : Chunks (lo+a) b) :
    Chunks lo (a+b) := by
  intro c low high
  by_cases left : c<lo+a
  · exact first c low left
  · exact second c (by omega) (by omega)

#print axioms block_of_fin
#print axioms combine
end W51.EvenWall60Blocks
