import SixRootMasks

namespace Erdos132.LowerRootMasks
open Erdos132.SixRootMasks (Root Lift names maskAllows)
open Erdos132.ReflectedPattern (digit)
open Erdos132.PackedSubword (accepts)

structure Stage where
  n : Nat
  k : Nat
  total : Nat
  header : Nat → Nat
  target : Nat → Nat × Nat
  orders : List (List Nat)

def packed (k : Nat) : List Nat → Nat
  | [] => 0
  | a::as => a+k*packed k as

def triangle (n : Nat) (edge : Nat → Nat → Nat) : List Nat :=
  (List.range n).flatMap fun i => ((List.range n).filter fun j => decide (i<j)).map (edge i)

def decoded (k code n : Nat) : List Nat :=
  (List.range n).map fun i => (code/k^i)%k

def signature (s : Stage) (edges : List Nat) : Nat × Nat :=
  let c := names [] edges
  let cut := (s.n-1)*(s.n-2)/2
  (packed s.k (c.take cut),packed s.k (c.drop cut))

def baseEdges (s : Stage) (word : Nat) (v : List Nat) : List Nat :=
  triangle (s.n-1) (fun i j => digit s.n word (v[i]?.getD 0) (v[j]?.getD 0))

def permWord (s : Stage) (word : Nat) (v : List Nat) : Nat × Nat :=
  signature s (baseEdges s word v ++ (List.range (s.n-1)).map fun i =>
    digit s.n word (v[i]?.getD 0) (v[s.n-1]?.getD 0))

def subWord (s : Stage) (word skip star : Nat) : Nat × Nat :=
  let old := (List.range s.n).filter fun i => decide (i≠skip)
  signature s (baseEdges s word old ++ decoded s.k star (s.n-1))

def allowed (s : Stage) (code : Nat × Nat) : Bool := maskAllows (s.header code.1) code.2

def projection (k star skip : Nat) : Nat :=
  let block := k^skip
  star%block+block*(star/(block*k))

def possible (s : Stage) (r : Root) (star : Nat) : Bool :=
  (List.range s.n).all fun i => maskAllows (r.masks[i]?.getD 0) (projection s.k star i)

def cover (s : Stage) (r : Root) : Bool :=
  (List.range (s.k^s.n)).all fun star => !(possible s r star) || r.explained star

def agrees (s : Stage) (r : Root) : Bool :=
  (List.range s.n).all fun i => (List.range (s.k^(s.n-1))).all fun t =>
    decide (maskAllows (r.masks[i]?.getD 0) t=allowed s (subWord s r.word i t))

def orbit (s : Stage) (r : Root) : Bool :=
  s.orders.all fun v => allowed s (permWord s r.word v)

def extended (s : Stage) (word star : Nat) : Nat :=
  packed 8 (triangle (s.n+1) (fun i j => if j=s.n then (star/s.k^i)%s.k else digit s.n word i j))

def mapped (s : Stage) (r : Root) (t : Lift) : Bool :=
  let b := s.target t.target
  decide (t.target<s.total) && accepts (s.n+1) s.k (s.n+1) b.1 (extended s r.word t.star) b.2 t.sites t.colors

def lifts (s : Stage) (r : Root) : Bool := r.lifts.all (mapped s r)

def projectionBounds (s : Stage) : Bool :=
  (List.range (s.k^s.n)).all fun t => (List.range s.n).all fun i =>
    decide (projection s.k t i<s.k^(s.n-1))

/-- Every enlarged chart whose erasures occur in the lower bank has an explicit
target and a verified embedding into the observed chart. -/
theorem from_erasures (s : Stage) (bank : List Root) (range : projectionBounds s=true)
    (allOrbits : bank.all (orbit s)=true) (r : Root) (mask : agrees s r=true)
    (cases : cover s r=true) (maps : lifts s r=true) {star : Nat} (under : star<s.k^s.n)
    (erasures : ∀ i<s.n,∃ b∈bank,∃ p∈s.orders,
      subWord s r.word i (projection s.k star i)=permWord s b.word p) :
    ∃ t∈r.lifts,t.star=star ∧ t.target<s.total ∧
      accepts (s.n+1) s.k (s.n+1) (s.target t.target).1 (extended s r.word star)
        (s.target t.target).2 t.sites t.colors=true := by
  have prob : possible s r star=true := by
    apply List.all_eq_true.mpr
    intro i hi
    obtain ⟨b,hb,p,hp,eq⟩ := erasures i (List.mem_range.mp hi)
    have known := List.all_eq_true.mp (List.all_eq_true.mp allOrbits b hb) p hp
    have small := of_decide_eq_true (List.all_eq_true.mp
      (List.all_eq_true.mp range star (List.mem_range.mpr under)) i hi)
    have eq2 := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp mask i hi)
      (projection s.k star i) (List.mem_range.mpr small))
    rw [eq2,eq]
    exact known
  have passed := List.all_eq_true.mp cases star (List.mem_range.mpr under)
  have existsLift : ∃ t∈r.lifts,t.star=star := by
    simpa [prob,Erdos132.SixRootMasks.Root.explained,List.any_eq_true] using passed
  obtain ⟨t,ht,eq⟩ := existsLift
  have good := Bool.and_eq_true_iff.mp (List.all_eq_true.mp maps t ht)
  refine ⟨t,ht,eq,of_decide_eq_true good.1,?_⟩
  rw [←eq]
  exact good.2

end Erdos132.LowerRootMasks
#print axioms Erdos132.LowerRootMasks.from_erasures
