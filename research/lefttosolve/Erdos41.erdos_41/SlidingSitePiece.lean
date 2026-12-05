module
prelude
public import SlidingGlobalLocations
public import SlidingRankMultiplicity

@[expose] public section
namespace Erdos41.SlidingSitePiece
open CrossingHorizon StretchFamilies StretchDyadic SlidingStretchLocal SlidingStretchSize
open SlidingLocationPacking SlidingRankList

abbrev Pair := Nat × Nat

def separateOrigins (ss : List Pair) := ∀s∈ss,∀w∈ss,s≠w → s.1=w.1 →
  s.2+2^s.1≤w.2 ∨ w.2+2^w.1≤s.2

def site (u : Nat) (s : Pair) : Site := ((2^s.1,4^(u-s.1)),s.2)

private theorem separateAnchors (d P a b : Nat) (lt : a<b) :
    2*anchor d P (2^a)≤anchor d P (2^b) := by
  have pow := Nat.pow_le_pow_right (by decide : 0<2) (show a+1≤b by omega)
  rw [Nat.pow_succ,Nat.mul_comm (2^a) 2] at pow
  exact Nat.le_trans (double_anchor d P (2^a)) (Nat.div_le_div_right pow)

/-- Bound the total number of poor windows, including many at each
dyadic length. Only windows selected at the same length need be disjoint. -/
theorem bound (f : Nat → Nat) (inc : Increasing f) (valid : ListTripleBridge.Unique (fun x => ∃i,f i=x))
    {d : Nat} (dp : 0<d) (cap : ∀i,f i≤(d*(i+1))^3) (K p u b : Nat) (bu : b≤u)
    (large : 4096*d*(p+1)≤2^(u-b)) (offset : 256*(p+1)*4^b≤2^(u-b))
    (ss : List Pair) (nd : ss.Nodup) (separate : separateOrigins ss)
    (pos : ∀s∈ss,u-b≤s.1 ∧ s.1≤u) (bad : ∀s∈ss,(ranks f K (2^s.1) s.2).length≤p) :
    ss.length≤524288*d*(p+1)*(K+1) := by
  let P := p+1
  let out := ss.map (site u)
  have ndout : out.Nodup := by
    apply List.pairwise_map.mpr; apply List.Pairwise.imp _ nd
    intro s t ne eq
    have exp := congrArg (fun z : Site => z.1.1) eq
    change 2^s.1=2^t.1 at exp
    exact ne (Prod.ext ((Nat.pow_right_inj (by decide : 1<2)).mp exp) (congrArg (fun z : Site => z.2) eq))
  have apart : separatedSites d P out := by
    intro a ha z hz ne i j al ah aj ak zl zh zj zk
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp ha; obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hz
    have diff : s≠t := fun eq => ne (eq ▸ rfl)
    change anchor d P (2^s.1)≤i at al; change i<2*anchor d P (2^s.1) at ah
    change anchor d P (2^t.1)≤i at zl; change i<2*anchor d P (2^t.1) at zh
    change s.2≤j at aj; change j<s.2+2^s.1 at ak; change t.2≤j at zj; change j<t.2+2^t.1 at zk
    by_cases eq : s.1=t.1
    · have dis := separate s hs t ht diff eq; omega
    · by_cases ord : s.1<t.1
      · have gap := separateAnchors d P s.1 t.1 ord; omega
      · have gap := separateAnchors d P t.1 s.1 (by omega); omega
  let X := right u
  have sized (w : Site) (hw : w∈out) :
      4096*d*P≤w.1.1 ∧ 256*P*w.1.2≤w.1.1 ∧ w.1.1*w.1.1*w.1.2=X := by
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hw
    obtain ⟨left_,right_⟩ := pos s hs
    have power := Nat.pow_le_pow_right (by decide : 0<2) left_
    have small := Nat.mul_le_mul_left (256*P) (Nat.pow_le_pow_right (by decide : 0<4) (show u-s.1≤b by omega))
    have volume := (StretchBlockAverages.geometry u (u-s.1) (by omega)).1
    rw [show u-(u-s.1)=s.1 by omega] at volume
    exact ⟨Nat.le_trans large power,Nat.le_trans small (Nat.le_trans offset power),volume⟩
  have scarce (w : Site) (hw : w∈out) : SlidingStretchLocal.count f K w.1.1 w.2<P := by
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hw
    have h := bad s hs
    rw [(complete f K (2^s.1) s.2).2.1] at h
    exact Nat.lt_succ_of_le h
  have res := budget (K:=K) f inc valid dp (Nat.succ_pos p)
    (Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))) cap out ndout apart sized scarce
  simpa only [out,List.length_map] using res

end Erdos41.SlidingSitePiece
#print axioms Erdos41.SlidingSitePiece.bound
