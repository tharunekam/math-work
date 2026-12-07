module
prelude
public import ExceptionalMarkCoverGroup0
public import ExceptionalMarkCoverGroup1
public import ExceptionalMarkCoverGroup2
public import ExceptionalMarkCoverGroup3
public import ExceptionalMarkCoverGroup4
public import ExceptionalMarkCoverGroup5
public import ExceptionalMarkCoverGroup6
public import ExceptionalMarkCoverGroup7
public import ExceptionalMarkCoverGroup8
public import ExceptionalMarkCoverGroup9
public import ExceptionalMarkCoverGroup10
public section
namespace Erdos132.ExceptionalMarkCover
set_option maxHeartbeats 0
set_option maxRecDepth 10000

private theorem all_indices : ∀ i : Fin 62, i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 ∨ i=8 ∨ i=9 ∨ i=10 ∨ i=11 ∨ i=12 ∨ i=13 ∨ i=14 ∨ i=15 ∨ i=16 ∨ i=17 ∨ i=18 ∨ i=19 ∨ i=20 ∨ i=21 ∨ i=22 ∨ i=23 ∨ i=24 ∨ i=25 ∨ i=26 ∨ i=27 ∨ i=28 ∨ i=29 ∨ i=30 ∨ i=31 ∨ i=32 ∨ i=33 ∨ i=34 ∨ i=35 ∨ i=36 ∨ i=37 ∨ i=38 ∨ i=39 ∨ i=40 ∨ i=41 ∨ i=42 ∨ i=43 ∨ i=44 ∨ i=45 ∨ i=46 ∨ i=47 ∨ i=48 ∨ i=49 ∨ i=50 ∨ i=51 ∨ i=52 ∨ i=53 ∨ i=54 ∨ i=55 ∨ i=56 ∨ i=57 ∨ i=58 ∨ i=59 ∨ i=60 ∨ i=61 := by decide +kernel

/-- Every use of both exceptional colours admits a relabelling followed by
deleting two sites. The seven survivors have exactly the standard triangle and
matching pattern, or exactly three disjoint marked edges. -/
theorem seven_site_cover (bits : Nat) (nonempty : 0<bits) (both : bits<63) :
    ∃ q, Covers bits q := by
  let i : Fin 62 := ⟨bits-1,by omega⟩
  have exactCode : i.val+1=bits := by dsimp [i]; omega
  rw [←exactCode]
  rcases all_indices i with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
  · rw [h]; exact ⟨_,covers1⟩
  · rw [h]; exact ⟨_,covers2⟩
  · rw [h]; exact ⟨_,covers3⟩
  · rw [h]; exact ⟨_,covers4⟩
  · rw [h]; exact ⟨_,covers5⟩
  · rw [h]; exact ⟨_,covers6⟩
  · rw [h]; exact ⟨_,covers7⟩
  · rw [h]; exact ⟨_,covers8⟩
  · rw [h]; exact ⟨_,covers9⟩
  · rw [h]; exact ⟨_,covers10⟩
  · rw [h]; exact ⟨_,covers11⟩
  · rw [h]; exact ⟨_,covers12⟩
  · rw [h]; exact ⟨_,covers13⟩
  · rw [h]; exact ⟨_,covers14⟩
  · rw [h]; exact ⟨_,covers15⟩
  · rw [h]; exact ⟨_,covers16⟩
  · rw [h]; exact ⟨_,covers17⟩
  · rw [h]; exact ⟨_,covers18⟩
  · rw [h]; exact ⟨_,covers19⟩
  · rw [h]; exact ⟨_,covers20⟩
  · rw [h]; exact ⟨_,covers21⟩
  · rw [h]; exact ⟨_,covers22⟩
  · rw [h]; exact ⟨_,covers23⟩
  · rw [h]; exact ⟨_,covers24⟩
  · rw [h]; exact ⟨_,covers25⟩
  · rw [h]; exact ⟨_,covers26⟩
  · rw [h]; exact ⟨_,covers27⟩
  · rw [h]; exact ⟨_,covers28⟩
  · rw [h]; exact ⟨_,covers29⟩
  · rw [h]; exact ⟨_,covers30⟩
  · rw [h]; exact ⟨_,covers31⟩
  · rw [h]; exact ⟨_,covers32⟩
  · rw [h]; exact ⟨_,covers33⟩
  · rw [h]; exact ⟨_,covers34⟩
  · rw [h]; exact ⟨_,covers35⟩
  · rw [h]; exact ⟨_,covers36⟩
  · rw [h]; exact ⟨_,covers37⟩
  · rw [h]; exact ⟨_,covers38⟩
  · rw [h]; exact ⟨_,covers39⟩
  · rw [h]; exact ⟨_,covers40⟩
  · rw [h]; exact ⟨_,covers41⟩
  · rw [h]; exact ⟨_,covers42⟩
  · rw [h]; exact ⟨_,covers43⟩
  · rw [h]; exact ⟨_,covers44⟩
  · rw [h]; exact ⟨_,covers45⟩
  · rw [h]; exact ⟨_,covers46⟩
  · rw [h]; exact ⟨_,covers47⟩
  · rw [h]; exact ⟨_,covers48⟩
  · rw [h]; exact ⟨_,covers49⟩
  · rw [h]; exact ⟨_,covers50⟩
  · rw [h]; exact ⟨_,covers51⟩
  · rw [h]; exact ⟨_,covers52⟩
  · rw [h]; exact ⟨_,covers53⟩
  · rw [h]; exact ⟨_,covers54⟩
  · rw [h]; exact ⟨_,covers55⟩
  · rw [h]; exact ⟨_,covers56⟩
  · rw [h]; exact ⟨_,covers57⟩
  · rw [h]; exact ⟨_,covers58⟩
  · rw [h]; exact ⟨_,covers59⟩
  · rw [h]; exact ⟨_,covers60⟩
  · rw [h]; exact ⟨_,covers61⟩
  · rw [h]; exact ⟨_,covers62⟩
end Erdos132.ExceptionalMarkCover
#print axioms Erdos132.ExceptionalMarkCover.seven_site_cover
