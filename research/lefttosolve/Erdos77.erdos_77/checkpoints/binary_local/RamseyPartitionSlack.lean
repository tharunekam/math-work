prelude
import RamseyCriticalJoin

namespace Erdos77Pivot

open Erdos77ExtensionRows (Table Mask Monochrome Has size size_congr Avoid)

/-- One nonempty graph with upper red and blue clique-size bounds. -/
structure Piece (l : Nat) where
  last : Nat
  redCap : Nat
  table : Table
  red : Cap (last+1) table true redCap
  blue : Cap (last+1) table false l

def Piece.join {l : Nat} (two : 2≤l) (p q : Piece l) : Piece l :=
  ⟨(p.last+1)+(q.last+1),p.redCap+q.redCap,pivotSplice p.last q.last p.table q.table,
   splice_red_cap _ _ _ _ _ _ p.red q.red,splice_blue_cap _ _ _ _ _ two p.blue q.blue⟩

def glueBlocks {l : Nat} (two : 2≤l) (p : Piece l) (rest : List (Piece l)) : Piece l :=
  rest.foldl (Piece.join two) p

def blockOrders {l : Nat} : List (Piece l) → Nat
  | [] => 0
  | p::rest => p.last+1+blockOrders rest

def blockCaps {l : Nat} : List (Piece l) → Nat
  | [] => 0
  | p::rest => p.redCap+blockCaps rest

theorem glueBlocks_counts {l : Nat} (two : 2≤l) (p : Piece l) (rest : List (Piece l)) :
    (glueBlocks two p rest).last+1=(p.last+1)+blockOrders rest+rest.length ∧
    (glueBlocks two p rest).redCap=p.redCap+blockCaps rest := by
  induction rest generalizing p with
  | nil => simp [glueBlocks,blockOrders,blockCaps]
  | cons q qs ih =>
    change (glueBlocks two (p.join two q) qs).last+1=_ ∧ (glueBlocks two (p.join two q) qs).redCap=_
    obtain ⟨order,cap⟩:=ih (p.join two q)
    rw [order,cap]
    simp only [Piece.join,blockOrders,blockCaps,List.length_cons]
    omega

/-- Replacing all interfaces by pivot splices gains one vertex at
each junction. If the sum of red clique caps fits the target, the
original sum of block orders is at least this far below criticality. -/
theorem partition_slack {k l R : Nat} (two : 2≤l) (threshold : ExactThreshold (k+1) (l+1) R)
    (p : Piece l) (rest : List (Piece l)) (fit : p.redCap+blockCaps rest≤k) :
    (p.last+1)+blockOrders rest+rest.length<R := by
  let final:=glueBlocks two p rest
  obtain ⟨order,cap⟩:=glueBlocks_counts two p rest
  have red : Cap (final.last+1) final.table true k := fun s m =>
    Nat.le_trans (final.red s m) (cap ▸ fit)
  have bound:=(threshold _).mp ⟨final.table,(cap_iff _ _ _ _).mp red,(cap_iff _ _ _ _).mp final.blue⟩
  exact order ▸ bound

def rightTable (p : Nat) (G : Table) (i j : Nat) := G (p+i) (p+j)

private theorem empty_size (n : Nat) : size n (fun _ => false)=0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [size,ih]

theorem cap_on_split (p q a : Nat) (G : Table) (c : Bool) (bound : Cap (p+q) G c a) :
    Cap p G c a ∧ Cap q (rightTable p G) c a := by
  let z:Mask:=fun _ => false
  constructor
  · intro s ms
    have whole : Monochrome (p+q) G c (joinMask p s z) := by
      intro i hi j hj si sj
      by_cases il:i<p
      · have jl:j<p := by omega
        exact ms i il j hj (by simpa [joinMask,il] using si) (by simpa [joinMask,jl] using sj)
      · simp [joinMask,il,z] at si
    simpa only [size_joinMask,z,empty_size,Nat.add_zero] using bound _ whole
  · intro t mt
    have whole : Monochrome (p+q) G c (joinMask p z t) := by
      intro i hi j hj si sj
      by_cases jl:j<p
      · simp [joinMask,jl,z] at sj
      · have il:¬i<p := by omega
        have u:=mt (i-p) (by omega) (j-p) (by omega) (by simpa [joinMask,il] using si) (by simpa [joinMask,jl] using sj)
        simpa only [rightTable,show p+(i-p)=i by omega,show p+(j-p)=j by omega] using u
    simpa only [size_joinMask,z,empty_size,Nat.zero_add] using bound _ whole

/-- For a maximum-order two-color avoider and an arbitrary nonempty
bipartition (enumerated with the first class first), the underlying
red graph is vertex-Ramsey for every prescribed pair of clique sizes
whose predecessor sizes sum to the red cap. -/
theorem critical_vertex_ramsey (n m a b l R : Nat) (G : Table) (two : 2≤l)
    (threshold : ExactThreshold (a+b+1) (l+1) R) (maximal : R=(n+1)+(m+1)+1)
    (old : Avoid ((n+1)+(m+1)) G (a+b+1) (l+1)) :
    Has (n+1) G true (a+1) ∨ Has (m+1) (rightTable (n+1) G) true (b+1) := by
  apply Classical.byContradiction
  intro neither
  have left : Cap (n+1) G true a := (cap_iff _ _ _ _).mpr (fun h => neither (Or.inl h))
  have right : Cap (m+1) (rightTable (n+1) G) true b := (cap_iff _ _ _ _).mpr (fun h => neither (Or.inr h))
  obtain ⟨bl,br⟩:=cap_on_split (n+1) (m+1) l G false ((cap_iff _ _ _ _).mpr old.2)
  let P:Piece l:=⟨n,a,G,left,bl⟩
  let Q:Piece l:=⟨m,b,rightTable (n+1) G,right,br⟩
  have h:=partition_slack two threshold P [Q] (by simp [P,Q,blockCaps])
  simp only [P,Q,blockOrders,Nat.add_zero,List.length_cons,List.length_nil] at h
  omega

end Erdos77Pivot

#print axioms Erdos77Pivot.glueBlocks_counts
#print axioms Erdos77Pivot.partition_slack
#print axioms Erdos77Pivot.cap_on_split
#print axioms Erdos77Pivot.critical_vertex_ramsey
