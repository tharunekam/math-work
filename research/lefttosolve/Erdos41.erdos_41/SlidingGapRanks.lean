module
prelude
public import SlidingRankMultiplicity
public import SlidingRankList
public import RareRankExponents

@[expose] public section
namespace Erdos41.SlidingGapRanks
open CrossingHorizon SlidingRankList RareRankExponents
open CubicDeletionBox (pick_mem)

noncomputable def exceptions (f : Nat → Nat) (K p a n : Nat) :=
  slice (fun v => ∃b,(ranks f K (2^v) b).length≤p) a n

theorem exceptions_mem {f : Nat → Nat} {K p a n v : Nat} :
    v∈exceptions f K p a n ↔ a≤v ∧ v<a+n ∧ ∃b,(ranks f K (2^v) b).length≤p := by
  rw [exceptions,slice,pick_mem,List.mem_range]
  exact ⟨fun ⟨hi,lo,b,h⟩ => ⟨lo,hi,b,h⟩,fun ⟨lo,hi,b,h⟩ => ⟨hi,lo,b,h⟩⟩

/-- Independently of where an interval of exponents begins, at most
C(k+2) of its first 2^k exponents permit even one sliding rank window
with at most p distinct large gaps. -/
theorem bound (f : Nat → Nat) (inc : Increasing f) (valid : ListTripleBridge.Unique (fun x => ∃i,f i=x))
    {d : Nat} (dp : 0<d) (cap : ∀i,f i≤(d*(i+1))^3) (K p k a n : Nat) (size : n≤2^k) :
    (exceptions f K p a n).length≤2097152*d*(p+1)*(K+1)*(k+2) := by
  have eq : (fun v => ∃b,(ranks f K (2^v) b).length≤p)=
      (fun v => ∃b,SlidingStretchLocal.count f K (2^v) b≤p) := by
    funext v; apply propext
    constructor
    · rintro ⟨b,test⟩
      refine ⟨b,?_⟩
      have len := (complete f K (2^v) b).2.1
      rw [len] at test; exact test
    · rintro ⟨b,test⟩
      refine ⟨b,?_⟩
      rw [(complete f K (2^v) b).2.1]; exact test
  rw [exceptions,eq]
  apply moving _ (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) dp) (Nat.succ_pos _)) (Nat.succ_pos _)) _ k a n size
  intro J
  exact SlidingRankMultiplicity.count f inc valid dp cap K J p

theorem every_origin (f : Nat → Nat) (K p a n v : Nat) (lo : a≤v) (hi : v<a+n)
    (good : v∉exceptions f K p a n) (b : Nat) :
    p<(ranks f K (2^v) b).length ∧ (ranks f K (2^v) b).Nodup ∧
    ∀j,j∈ranks f K (2^v) b ↔ b≤j ∧ j<b+2^v ∧ K*(2^v)^2<f (j+1)-f j := by
  have raw := complete f K (2^v) b
  refine ⟨?_,raw.1,raw.2.2⟩
  apply Classical.byContradiction
  intro fail
  exact good (exceptions_mem.mpr ⟨lo,hi,b,by omega⟩)

end Erdos41.SlidingGapRanks
#print axioms Erdos41.SlidingGapRanks.bound
#print axioms Erdos41.SlidingGapRanks.every_origin
