import NineQuartetCensusSound
import NineQuartetBindings
import Mathlib.Data.Finset.Card

namespace Erdos132.NineQuartetCensus

open Finset
open scoped Classical

def Table.activeLabels (d : Table) (i j k l : Nat) : Finset Nat :=
  (d.edgeList i j k l).toFinset

def Table.rareLabels (d : Table) (i j k l : Nat) : Finset Nat :=
  (d.activeLabels i j k l).filter fun v => (d.edgeList i j k l).count v≤13

/-- The numerical witness proves the exact three-rare conclusion for the
78 entries, whenever those entries take at most seven distinct values. -/
theorem three_in_edge_list (d : Table) {c : Erdos132.IntegralAnchor.Datum}
    {L : List Erdos132.IntegralAnchor.Coeff} (geo : d.geometryChecked c L=true)
    (counts : d.countsChecked=true) (valid : d.checked=true)
    {i j k l : Nat} (ij : i<j) (jk : j<k) (kl : k<l) (last : l<d.newSites)
    (small : (d.activeLabels i j k l).card≤7) :
    3≤(d.rareLabels i j k l).card := by
  have dimension : d.oldLabels=5 ∨ d.oldLabels=6 := by
    have a := (Bool.and_eq_true_iff.mp geo).1
    have b := (Bool.and_eq_true_iff.mp a).1
    have g := (Bool.and_eq_true_iff.mp b).1
    have h := (Bool.and_eq_true_iff.mp g).1
    simpa using (Bool.and_eq_true_iff.mp h).2
  let A := d.activeLabels i j k l
  have same (v : Nat) (hv : v<16) :
      (d.edgeList i j k l).count v=d.frequency i j k l v :=
    d.edge_frequency counts (by omega) (by omega) (by omega) last hv
  have active (v : Nat) (hv : v<16) (pos : 0<d.frequency i j k l v) : v∈A := by
    apply List.mem_toFinset.mpr
    apply List.count_pos_iff.mp
    rwa [same v hv]
  have includes : range d.oldLabels⊆A := by
    intro v hv
    have less := mem_range.mp hv
    have pos := Table.base_positive geo less
    apply active v (by omega)
    unfold Table.frequency
    omega
  have partition := card_sdiff_add_card_eq_card includes
  rw [card_range] at partition
  have absent (v : Nat) (bound : d.oldLabels≤v) (hv : v∈A) : v∈A \ range d.oldLabels :=
    mem_sdiff.mpr ⟨hv,fun h => (Nat.not_lt_of_ge bound) (mem_range.mp h)⟩
  rcases alternatives d valid ij jk kl last with bad | ok
  · obtain ⟨a,b,ha,hb,oa,ob,ab,pa,pb,more⟩ := bad
    have ma := absent a oa (active a ha pa)
    have mb := absent b ob (active b hb pb)
    rcases more with six | ⟨v,hv,ov,va,vb,pv⟩
    · have large := Finset.one_lt_card.mpr ⟨a,ma,b,mb,ab⟩
      change A.card≤7 at small
      omega
    · have mc := absent v ov (active v hv pv)
      have large := Finset.two_lt_card_iff.mpr ⟨a,b,v,ma,mb,mc,ab,va.symm,vb.symm⟩
      change A.card≤7 at small
      omega
  · obtain ⟨a,b,c,ha,hb,hc,ab,ac,bc,pa,qa,pb,qb,pc,qc⟩ := ok
    have member (v : Nat) (hv : v<16) (pv : 0<d.frequency i j k l v)
        (qv : d.frequency i j k l v≤13) : v∈d.rareLabels i j k l :=
      mem_filter.mpr ⟨active v hv,(same v hv).symm ▸ qv⟩
    exact Finset.two_lt_card_iff.mpr ⟨a,b,c,member _ ha pa qa,member _ hb pb qb,member _ hc pc qc,ab,ac,bc⟩

end Erdos132.NineQuartetCensus
#print axioms Erdos132.NineQuartetCensus.three_in_edge_list
