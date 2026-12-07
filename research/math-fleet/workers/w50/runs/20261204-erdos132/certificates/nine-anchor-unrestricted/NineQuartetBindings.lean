import NineQuartetCensus
import IntegralAnchor

namespace Erdos132.NineQuartetCensus

open Erdos132.IntegralAnchor (Datum Coeff Point Profile distance)

def allSites (c : Datum) := c.sites ++ c.profiles.map Profile.point

def Table.oldRow (d : Table) : List Nat :=
  (List.range 9).flatMap fun j => (List.range j).map fun i => d.pair i j

def Table.spokeRow (d : Table) (i : Nat) : List Nat :=
  (List.range 9).map fun j => d.pair j (9+i)

def Table.lastEdges (d : Table) (i j k l : Nat) : List Nat :=
  [d.newPair i j,d.newPair i k,d.newPair i l,d.newPair j k,d.newPair j l,d.newPair k l]

def Table.edgeList (d : Table) (i j k l : Nat) : List Nat :=
  d.oldRow ++ d.spokeRow i ++ d.spokeRow j ++ d.spokeRow k ++ d.spokeRow l ++ d.lastEdges i j k l

def Table.countsChecked (d : Table) : Bool :=
  ((List.range 16).all fun v => d.base.getD v 0==d.oldRow.count v) &&
  ((List.range d.newSites).all fun i => (List.range 16).all fun v => d.spokes i v==(d.spokeRow i).count v)

def Table.geometryChecked (d : Table) (c : Datum) (L : List Coeff) : Bool :=
  c.sites.length==9 && d.oldLabels==c.lengths.length && d.newSites==c.profiles.length &&
    (d.oldLabels==5 || d.oldLabels==6) && (L.take d.oldLabels==c.lengths) &&
    decide L.Nodup && (List.range d.oldLabels).all (fun i => decide (0<d.base.getD i 0)) &&
    (List.range (9+d.newSites)).all fun j => (List.range j).all fun i =>
      L[d.pair i j]? == some (distance c ((allSites c).getD i default) ((allSites c).getD j default))

theorem Table.edge_frequency (d : Table) (checked : d.countsChecked=true)
    {i j k l v : Nat} (hi : i<d.newSites) (hj : j<d.newSites)
    (hk : k<d.newSites) (hl : l<d.newSites) (hv : v<16) :
    (d.edgeList i j k l).count v=d.frequency i j k l v := by
  obtain ⟨base,spokes⟩ := Bool.and_eq_true_iff.mp checked
  have first : d.base.getD v 0=d.oldRow.count v := eq_of_beq
    (List.all_eq_true.mp base v (List.mem_range.mpr hv))
  have row (a : Nat) (ha : a<d.newSites) : d.spokes a v=(d.spokeRow a).count v :=
    eq_of_beq (List.all_eq_true.mp (List.all_eq_true.mp spokes a (List.mem_range.mpr ha)) v
      (List.mem_range.mpr hv))
  simp only [Table.edgeList,List.count_append,Table.frequency,first,row i hi,row j hj,
    row k hk,row l hl,Table.lastEdges]

theorem Table.pair_value {d : Table} {c : Datum} {L : List Coeff}
    (checked : d.geometryChecked c L=true) {i j : Nat} (lt : i<j) (hi : j<9+d.newSites) :
    L[d.pair i j]?=some (distance c ((allSites c).getD i default) ((allSites c).getD j default)) := by
  have rows := (Bool.and_eq_true_iff.mp checked).2
  exact eq_of_beq (List.all_eq_true.mp (List.all_eq_true.mp rows j (List.mem_range.mpr hi)) i
    (List.mem_range.mpr lt))

theorem Table.base_positive {d : Table} {c : Datum} {L : List Coeff}
    (checked : d.geometryChecked c L=true) {i : Nat} (hi : i<d.oldLabels) : 0<d.base.getD i 0 := by
  have prefix := (Bool.and_eq_true_iff.mp checked).1
  exact of_decide_eq_true (List.all_eq_true.mp (Bool.and_eq_true_iff.mp prefix).2 i (List.mem_range.mpr hi))

end Erdos132.NineQuartetCensus
#print axioms Erdos132.NineQuartetCensus.Table.edge_frequency
#print axioms Erdos132.NineQuartetCensus.Table.pair_value
#print axioms Erdos132.NineQuartetCensus.Table.base_positive
