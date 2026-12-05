module
public import ProjectionCell
public import ProfileProjection
public section
namespace Erdos132.Coverage.ProjectionCoordinates
open Erdos132.Coverage Erdos132.Coverage.ProfileOrbit Erdos132.Coverage.ProfileProjection
open Erdos132.Coverage.ProjectionCell

@[expose] def inherited (k base : Nat) (a b : Fin k) : Fin 4 :=
  digit base (edgePos k (min a.val b.val) (max a.val b.val))

@[expose] def row (c : Cell) (v : Fin (extra c)) : Nat := if v.val=0 then c.first else c.second

theorem old_edge (c : Cell) (a b : Fin c.k) :
    graph c (old a) (old b) = inherited c.k c.base a b := by
  have hi : max a.val b.val < c.k := by omega
  simp [graph,old,inherited,hi]

theorem incoming_edge (c : Cell) (a : Fin c.k) (v : Fin (extra c)) :
    graph c (old a) (fresh v) = digit (row c v) a.val := by
  have ord : a.val ≤ c.k+v.val := by omega
  have outer : ¬ c.k+v.val < c.k := by omega
  simp [graph,old,fresh,row,Nat.min_eq_left ord,Nat.max_eq_right ord,outer,a.isLt]

theorem high_edge (c : Cell) (i j : Fin (size c)) (hi : c.k≤i.val) (hj : c.k≤j.val) :
    graph c i j = c.shade := by
  have hb : ¬ max i.val j.val < c.k := by omega
  have ha : ¬ min i.val j.val < c.k := by omega
  unfold graph
  dsimp only
  rw [if_neg hb, if_neg ha]

theorem mutual_edge (c : Cell) (u v : Fin (extra c)) :
    graph c (fresh u) (fresh v) = c.shade :=
  high_edge c (fresh u) (fresh v) (Nat.le_add_right c.k u.val) (Nat.le_add_right c.k v.val)

theorem projected_digit (c : Cell) (v : Fin (extra c)) (a : Fin c.k) :
    digit (projected (graph c) v) a.val = digit (row c v) a.val :=
  (decoded_projected (k:=c.k) (t:=extra c) (graph c) v a).trans (incoming_edge c a v)

end Erdos132.Coverage.ProjectionCoordinates
#print axioms Erdos132.Coverage.ProjectionCoordinates.old_edge
#print axioms Erdos132.Coverage.ProjectionCoordinates.incoming_edge
#print axioms Erdos132.Coverage.ProjectionCoordinates.mutual_edge
