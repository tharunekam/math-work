module
prelude
public import DeletionTransversal
public import SortedTripleMask

@[expose] public section
namespace Erdos41.SevenProtectedDeletions
open DeletionTransversal
set_option maxRecDepth 65536
set_option maxHeartbeats 6000000

def seed : List Nat := [0,6,14,23,47,68,120,252,324,540,941,1556,2027,2723,3128,3746,4860,5586,6582,7826]

def witnesses84 : List Obstruction := [
  ⟨[252],[84,84,84],[0,0,252],84⟩,
  ⟨[68,120],[68,68,68],[0,84,120],68⟩,
  ⟨[120,324],[84,120,120],[0,0,324],84⟩,
  ⟨[14,23,47],[14,23,47],[0,0,84],14⟩,
  ⟨[6,14,68],[14,14,68],[6,6,84],14⟩,
  ⟨[68,1556,3128],[84,1556,1556],[0,68,3128],84⟩,
  ⟨[540,5586,6582],[540,540,5586],[0,84,6582],540⟩,
  ⟨[23,47,324,540],[47,84,540],[23,324,324],47⟩,
  ⟨[324,540,2027,2723],[324,540,2027],[84,84,2723],324⟩,
  ⟨[68,324,2027,3746],[84,2027,2027],[68,324,3746],84⟩,
  ⟨[6,540,3128,3746],[84,540,3128],[0,6,3746],84⟩,
  ⟨[6,3128,4860,7826],[84,84,7826],[6,3128,4860],84⟩,
  ⟨[14,540,941,1556,2027],[84,941,1556],[14,540,2027],84⟩,
  ⟨[14,324,941,1556,2723],[324,941,1556],[14,84,2723],324⟩,
  ⟨[6,2027,2723,3128,3746],[84,2027,3746],[6,2723,3128],84⟩,
  ⟨[6,23,941,5586,6582],[84,941,5586],[6,23,6582],84⟩,
  ⟨[324,540,3746,4860,7826],[324,540,7826],[84,3746,4860],324⟩,
  ⟨[2027,2723,3746,4860,7826],[2027,3746,4860],[84,2723,7826],2027⟩]
def remove84 : List Nat := [6,23,68,252,324,540,2027]
def attainable84 : List Nat := [0,14,47,84,120,941,1556,2723,3128,3746,4860,5586,6582,7826]

def witnesses108 : List Obstruction := [
  ⟨[324],[108,108,108],[0,0,324],108⟩,
  ⟨[14,47],[14,47,47],[0,0,108],14⟩,
  ⟨[14,68],[14,14,108],[0,68,68],14⟩,
  ⟨[6,120],[6,6,108],[0,0,120],6⟩,
  ⟨[120,252],[120,120,120],[0,108,252],120⟩,
  ⟨[252,540],[252,252,252],[108,108,540],252⟩,
  ⟨[6,23,68],[23,23,68],[0,6,108],23⟩,
  ⟨[23,47,120],[47,108,108],[23,120,120],47⟩,
  ⟨[2723,6582,7826],[2723,2723,7826],[108,6582,6582],2723⟩,
  ⟨[252,941,1556,2027],[252,941,2027],[108,1556,1556],252⟩,
  ⟨[252,1556,2723,3746],[252,1556,3746],[108,2723,2723],252⟩,
  ⟨[3128,3746,4860,5586],[108,3746,4860],[0,3128,5586],108⟩,
  ⟨[23,540,1556,2027,3128],[108,1556,2027],[23,540,3128],108⟩,
  ⟨[252,941,1556,2723,4860],[941,1556,2723],[108,252,4860],941⟩,
  ⟨[68,252,3128,3746,6582],[108,252,6582],[68,3128,3746],108⟩,
  ⟨[6,47,941,5586,6582],[108,941,5586],[6,47,6582],108⟩]
def remove108 : List Nat := [6,47,68,252,324,2723,3128]
def attainable108 : List Nat := [0,14,23,108,120,540,941,1556,2027,3746,4860,5586,6582,7826]

private theorem lower (P : Nat → Prop) (hP : ListTripleBridge.Unique P)
    (x : Nat) (bad : List Obstruction) (has0 : P 0) (hasx : P x)
    (audited : bad.all (fun o => decide (Ready x o))=true)
    (old : bad.all (fun o => o.edge.all (fun n => decide (n∈seed)))=true)
    (lowerBound : tree 6 (bad.map Obstruction.edge)=true) :
    ∃ys : List Nat,ys.length=7 ∧ ys.Nodup ∧ ∀a∈ys,a∈seed ∧ ¬P a := by
  have hit e (he : e∈bad.map Obstruction.edge) : ∃a∈e,¬P a := by
    obtain ⟨o,ho,rfl⟩ := List.mem_map.mp he
    exact obstructs hP x o has0 hasx (of_decide_eq_true (List.all_eq_true.mp audited o ho))
  obtain ⟨ys,sz,nd,supp⟩ := extract (fun a => ¬P a) 6 _ hit lowerBound
  refine ⟨ys,sz,nd,?_⟩
  intro a ha
  obtain ⟨no,e,he,hv⟩ := supp a ha
  obtain ⟨o,ho,rfl⟩ := List.mem_map.mp he
  have row := List.all_eq_true.mp old o ho
  exact ⟨of_decide_eq_true (List.all_eq_true.mp row a hv),no⟩

theorem forced84 (P : Nat → Prop) (unique : ListTripleBridge.Unique P) (h0 : P 0) (hx : P 84) :
    ∃ys : List Nat,ys.length=7 ∧ ys.Nodup ∧ ∀a∈ys,a∈seed ∧ ¬P a :=
  lower P unique 84 witnesses84 h0 hx (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem exact84 : PrefixTransplant.B3 (fun n => n∈attainable84) ∧
    0∈attainable84 ∧ 84∈attainable84 ∧ remove84.length=7 ∧ remove84.Nodup ∧
    seed.filter (fun a => decide (a∉attainable84))=remove84 :=
  ⟨SortedTripleMask.b3_of_pass _ (by decide +kernel),by decide +kernel⟩

theorem forced108 (P : Nat → Prop) (unique : ListTripleBridge.Unique P) (h0 : P 0) (hx : P 108) :
    ∃ys : List Nat,ys.length=7 ∧ ys.Nodup ∧ ∀a∈ys,a∈seed ∧ ¬P a :=
  lower P unique 108 witnesses108 h0 hx (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem exact108 : PrefixTransplant.B3 (fun n => n∈attainable108) ∧
    0∈attainable108 ∧ 108∈attainable108 ∧ remove108.length=7 ∧ remove108.Nodup ∧
    seed.filter (fun a => decide (a∉attainable108))=remove108 :=
  ⟨SortedTripleMask.b3_of_pass _ (by decide +kernel),by decide +kernel⟩

end Erdos41.SevenProtectedDeletions
#print axioms Erdos41.SevenProtectedDeletions.forced84
#print axioms Erdos41.SevenProtectedDeletions.exact84
#print axioms Erdos41.SevenProtectedDeletions.forced108
#print axioms Erdos41.SevenProtectedDeletions.exact108
