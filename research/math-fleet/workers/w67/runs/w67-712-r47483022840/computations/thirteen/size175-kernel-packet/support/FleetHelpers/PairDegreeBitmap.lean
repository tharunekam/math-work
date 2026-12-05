import FleetHelpers.PairDegreeFrontier
import FleetHelpers.DegreeBitmap

namespace FleetHelpers.PairDegreeBitmap

open FleetHelpers.DegreeBitmap FleetHelpers.DegreeStarTable FleetHelpers.DegreeCertificate
open FleetHelpers.CoreDegreeFrontier FleetHelpers.PairDegreeFrontier

theorem bits_append (a b : List Nat) : bits (a ++ b) = bits a ||| bits b := by
  induction a with
  | nil => simp [bits]
  | cons x xs ih =>
    simp only [List.cons_append,bits,ih,Nat.or_assoc]

def atVertex (rows : List (List Nat × Nat)) (i : Nat) : List Nat × Nat :=
  rows[i]?.getD ([],0)

private theorem atVertex_spec {n : Nat} (rows : List (List Nat × Nat))
    (h : pack (table n) = rows) (i : Nat) (hi : i < n) :
    atVertex rows i = (star (pairs n) i, bits (star (triples n) i)) := by
  rw [← h]
  simp [atVertex,pack,table,entry,hi]

private theorem flat_agree {α β : Type} (l : List α) (f g : α → List β)
    (same : ∀ x ∈ l, f x = g x) : l.flatMap f = l.flatMap g := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    have head := same x (by simp)
    have tail := ih (fun i hi => same i (List.mem_cons_of_mem _ hi))
    simp only [List.flatMap_cons,head,tail]

/-- The two-star incidence bitmap is the bitwise union of the two reusable
vertex bitmaps. Pair position lists preserve the source concatenation. -/
def cachedCuts (n size : Nat) (rows : List (List Nat × Nat)) (mask total cap : Nat) :
    List DegreeCut :=
  (List.range n).flatMap fun i =>
    ((List.range n).filter (fun j => decide (i < j))).map fun j =>
      let x := atVertex rows i
      let y := atVertex rows j
      ⟨x.1 ++ y.1,total - cap - countBits size ((x.2 ||| y.2) &&& mask)⟩

theorem pairCuts_eq {n size : Nat} (rows : List (List Nat × Nat))
    (table_ok : pack (table n) = rows) (length_ok : (triples n).length = size)
    (mask total cap : Nat) :
    pairCuts n mask total cap = cachedCuts n size rows mask total cap := by
  subst size
  unfold pairCuts cachedCuts
  apply flat_agree
  intro i hi
  apply List.map_congr_left
  intro j hj
  have ib := List.mem_range.mp hi
  have jb := List.mem_range.mp (List.mem_filter.mp hj).1
  rw [atVertex_spec rows table_ok i ib,atVertex_spec rows table_ok j jb]
  unfold starUnion
  rw [degree_eq,bits_append]

end FleetHelpers.PairDegreeBitmap
