module
prelude
public import StretchDyadic

@[expose] public section
namespace Erdos41.ManyExceptionalGaps
open CrossingHorizon StretchFamilies StretchPartition StretchMultiscale StretchDyadic
open CubicDeletionBox (pick pick_mem pick_nodup)

def blockCount (f : Nat → Nat) (K v : Nat) := badCount (bad f K) (2^v) (2^v)
noncomputable def exceptional (f : Nat → Nat) (K J p : Nat) :=
  pick (fun v => J≤v ∧ blockCount f K v≤p) (List.range (2*J+1))

theorem exceptional_mem {f : Nat → Nat} {K J p v : Nat} :
    v∈exceptional f K J p ↔ J≤v ∧ v≤2*J ∧ blockCount f K v≤p := by
  rw [exceptional,pick_mem,List.mem_range]
  constructor
  · rintro ⟨top,low,count⟩; exact ⟨low,by omega,count⟩
  · rintro ⟨low,top,count⟩; exact ⟨by omega,low,count⟩

/-- Among the dyadic rank exponents J≤v≤2J, at most
2^18 d(K+1)(p+1) have at most p individual gaps above K(i+1)^2.
The constant is independent of J, with repeated gaps counted at their
distinct actual rank indices. -/
theorem count (f : Nat → Nat) (inc : Increasing f) (valid : ListTripleBridge.Unique (fun x => ∃i,f i=x))
    {d : Nat} (dp : 0<d) (cap : ∀i,f i≤(d*(i+1))^3) (K J p : Nat) :
    (exceptional f K J p).length≤262144*d*(K+1)*(p+1) := by
  let a := J/2
  let u := J+a
  let v := 2*J
  let b := v-(u+1)
  let first := pick (fun w => number f K w≤p) (windows u a)
  let last := pick (fun w => number f K w≤p) (windows v b)
  let code := fun t : Nat => (2^t,if t≤u then 4^(u-t) else 4^(v-t))
  have div := Nat.mod_add_div J 2
  change J%2+2*a=J at div
  have rem := Nat.mod_lt J (by decide : 0<2)
  have short1 : 3*a≤u := by dsimp only [u]; omega
  have short2 : 3*b≤v := by dsimp only [b,v,u]; omega
  have included (t : Nat) (ht : t∈exceptional f K J p) : code t∈first++last := by
    obtain ⟨low,top,small⟩ := exceptional_mem.mp ht
    by_cases le : t≤u
    · apply List.mem_append.mpr; left
      apply pick_mem.mpr
      have inside : u-t≤a := by dsimp [u]; omega
      refine ⟨mem.mpr ⟨u-t,inside,?_⟩,small⟩
      change (2^(u-(u-t)),4^(u-t))=(2^t,if t≤u then 4^(u-t) else 4^(v-t))
      rw [if_pos le,show u-(u-t)=t by omega]
    · apply List.mem_append.mpr; right
      apply pick_mem.mpr
      have tv : t≤v := top
      have inside : v-t≤b := by dsimp only [b]; omega
      refine ⟨mem.mpr ⟨v-t,inside,?_⟩,small⟩
      change (2^(v-(v-t)),4^(v-t))=(2^t,if t≤u then 4^(u-t) else 4^(v-t))
      rw [if_neg le,show v-(v-t)=t by omega]
  have inject := CubicDeletionCode.injection (exceptional f K J p) (first++last) code
    (pick_nodup _ List.nodup_range) included (fun x y _ _ eq =>
      (Nat.pow_right_inj (by decide : 1<2)).mp (congrArg Prod.fst eq))
  rw [List.length_append] at inject
  have one := few_window (K:=K) f inc valid dp cap u a short1 p
  have two := few_window (K:=K) f inc valid dp cap v b short2 p
  change first.length≤131072*d*(K+1)*(p+1) at one
  change last.length≤131072*d*(K+1)*(p+1) at two
  have bound := Nat.le_trans inject (Nat.add_le_add one two)
  have e : 131072*d*(K+1)*(p+1)+131072*d*(K+1)*(p+1)=262144*d*(K+1)*(p+1) := by grind only
  rwa [e] at bound

end Erdos41.ManyExceptionalGaps
#print axioms Erdos41.ManyExceptionalGaps.count
