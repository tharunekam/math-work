prelude
import RamseySpliceTools

namespace Erdos77Pivot

open Erdos77ExtensionRows (Table Mask size Monochrome extend)

def cutTable (n m : Nat) (g h : Table) (i j : Nat) : Bool :=
  if i<n+1 then g i j else if j<n+1 then !(decide (i=n+1+m) && decide (j=n))
  else h (i-(n+1)) (j-(n+1))

def pivotRow (n m : Nat) (g h : Table) (j : Nat) : Bool :=
  if j<n+1 then closedRed n g j else closedRed m h (j-(n+1))

/-- Join the old blocks by red edges, change the distinguished pivot
pair to blue, and attach a vertex with the two closed red pivot rows. -/
def pivotSplice (n m : Nat) (g h : Table) : Table :=
  extend (cutTable n m g h) ((n+1)+(m+1)) (pivotRow n m g h)

private theorem left_edge (n m : Nat) (g h : Table) (i j : Nat) (il : i<n+1) :
    pivotSplice n m g h i j=g i j := by
  simp [pivotSplice,extend,cutTable,il,show i≠(n+1)+(m+1) by omega]

private theorem right_edge (n m : Nat) (g h : Table) (i j : Nat) (il : i<m+1) :
    pivotSplice n m g h (n+1+i) (n+1+j)=h i j := by
  simp [pivotSplice,extend,cutTable,show n+1+i≠(n+1)+(m+1) by omega,show ¬n+1+i<n+1 by omega,
    show ¬n+1+j<n+1 by omega]

private theorem between (n m : Nat) (g h : Table) (i j : Nat) (il : i<n+1) (jl : j<m+1) :
    pivotSplice n m g h (n+1+j) i= !(decide (j=m) && decide (i=n)) := by
  simp [pivotSplice,extend,cutTable,il,show n+1+j≠(n+1)+(m+1) by omega,show ¬n+1+j<n+1 by omega,
    show (n+1+j=n+1+m) ↔ j=m by omega]

private theorem row_left (n m : Nat) (g h : Table) (i : Nat) (hi : i<n+1) :
    pivotSplice n m g h ((n+1)+(m+1)) i=closedRed n g i := by
  simp [pivotSplice,extend,pivotRow,hi]

private theorem row_right (n m : Nat) (g h : Table) (i : Nat) :
    pivotSplice n m g h ((n+1)+(m+1)) (n+1+i)=closedRed m h i := by
  simp [pivotSplice,extend,pivotRow,show ¬n+1+i<n+1 by omega]

/-- Restrictions of an actual monochromatic clique, including every
cross edge and every edge to the added vertex. -/
structure CliqueParts (n m : Nat) (g h : Table) (c : Bool) (s : Mask) : Prop where
  left : Monochrome (n+1) g c s
  right : Monochrome (m+1) h c (offset (n+1) s)
  cross : ∀i,i<n+1 → ∀j,j<m+1 → s i=true → offset (n+1) s j=true → (!(decide (j=m) && decide (i=n)))=c
  left_row : s ((n+1)+(m+1))=true → ∀i,i<n+1 → s i=true → closedRed n g i=c
  right_row : s ((n+1)+(m+1))=true → ∀j,j<m+1 → offset (n+1) s j=true → closedRed m h j=c

theorem clique_parts (n m : Nat) (g h : Table) (c : Bool) (s : Mask)
    (mono : Monochrome ((n+1)+(m+1)+1) (pivotSplice n m g h) c s) : CliqueParts n m g h c s := by
  constructor
  · intro i hi j hj si sj
    have h:=mono i (by omega) j hj si sj
    rwa [left_edge n m g _ i j hi] at h
  · intro i hi j hj si sj
    have h:=mono (n+1+i) (by omega) (n+1+j) (by omega) si sj
    rwa [right_edge n m g _ i j hi] at h
  · intro i hi j hj si sj
    have h:=mono (n+1+j) (by omega) i (by omega) sj si
    rwa [between n m g _ i j hi hj] at h
  · intro top i hi si
    have h:=mono ((n+1)+(m+1)) (by omega) i (by omega) top si
    rwa [row_left n m g _ i hi] at h
  · intro top j hj sj
    have h:=mono ((n+1)+(m+1)) (by omega) (n+1+j) (by omega) top sj
    rwa [row_right n m g _ j] at h

theorem splice_red_cap (n m a b : Nat) (g h : Table) (lg : Cap (n+1) g true a)
    (rh : Cap (m+1) h true b) : Cap ((n+1)+(m+1)+1) (pivotSplice n m g h) true (a+b) := by
  intro s mono
  let t:=offset (n+1) s
  let N:=(n+1)+(m+1)
  have p:=clique_parts n m g h true s mono
  have l:=lg s p.left
  have r:=rh t p.right
  have sz : size (N+1) s=size (n+1) s+size (m+1) t+(if s N then 1 else 0) := by
    rw [size,split_size (n+1) (m+1)]
  rw [sz]
  cases top:s N with
  | false => simp; omega
  | true =>
    change size (n+1) s+size (m+1) t+1≤a+b
    cases lp:s n with
    | false =>
      have u:=add_pivot n a g true s lg p.left lp (p.left_row top)
      omega
    | true =>
      have miss:t m=false := by
        cases rp:t m with
        | false => rfl
        | true =>
          have bad:=p.cross n (by omega) m (by omega) lp rp
          simp at bad
      have u:=add_pivot m b h true t rh p.right miss (p.right_row top)
      omega

theorem splice_blue_cap (n m l : Nat) (g h : Table) (two : 2≤l) (lg : Cap (n+1) g false l)
    (rh : Cap (m+1) h false l) : Cap ((n+1)+(m+1)+1) (pivotSplice n m g h) false l := by
  intro s mono
  let t:=offset (n+1) s
  let N:=(n+1)+(m+1)
  have p:=clique_parts n m g h false s mono
  have left:=lg s p.left
  have right:=rh t p.right
  have sz : size (N+1) s=size (n+1) s+size (m+1) t+(if s N then 1 else 0) := by
    rw [size,split_size (n+1) (m+1)]
  rw [sz]
  have pivots (i : Nat) (hi : i<n+1) (j : Nat) (hj : j<m+1) (si : s i=true) (tj : t j=true) :
      i=n ∧ j=m := by
    have e:=p.cross i hi j hj si tj
    by_cases a:i=n <;> by_cases b:j=m <;> simp_all
  by_cases L:0<size (n+1) s
  · by_cases R:0<size (m+1) t
    · obtain ⟨i,hi,si⟩:=has_member (n+1) s L
      obtain ⟨j,hj,tj⟩:=has_member (m+1) t R
      have ls:=only_pivot_size n s (fun v hv sv => (pivots v hv j hj sv tj).1)
      have rs:=only_pivot_size m t (fun v hv tv => (pivots i hi v hv si tv).2)
      have lp:s n=true := (pivots i hi j hj si tj).1 ▸ si
      cases top:s N with
      | false => simp; omega
      | true => have impossible:=p.left_row top n (by omega) lp
                simp [closedRed] at impossible
    · cases top:s N with
      | false => simp; omega
      | true =>
        have miss:s n=false := by
          cases h:s n with
          | false => rfl
          | true => have impossible:=p.left_row top n (by omega) h
                    simp [closedRed] at impossible
        have u:=add_pivot n l g false s lg p.left miss (p.left_row top)
        simp; omega
  · cases top:s N with
    | false => simp; omega
    | true =>
      have miss:t m=false := by
        cases h:t m with
        | false => rfl
        | true => have impossible:=p.right_row top m (by omega) h
                  simp [closedRed] at impossible
      have u:=add_pivot m l h false t rh p.right miss (p.right_row top)
      simp; omega

end Erdos77Pivot

#print axioms Erdos77Pivot.clique_parts
#print axioms Erdos77Pivot.splice_red_cap
#print axioms Erdos77Pivot.splice_blue_cap
