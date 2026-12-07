module
prelude
public import EndpointBundles

@[expose] public section
namespace Erdos41.EndpointFreshRecords
open CubicWindowPacking PairWindowBudget EndpointUnorderedPairs EndpointRecordFamilies EndpointBundles

structure Data (P : Nat → Prop) (H z : Nat) (old : List Nat) (r : Row) : Prop where
  valid : Valid P r
  low : 0≤r.signedValue
  high : r.signedValue≤(H:Int)
  fresh : Hit r z
  support : ∀a,Hit r a → a=z ∨ a∈old

structure Batch (P : Nat → Prop) (H z : Nat) (old : List Nat) (count : Nat) where
  rows : List Row
  size : rows.length=count
  distinct : rows.Nodup
  data : ∀r∈rows,Data P H z old r

private theorem pairData {P : Nat → Prop} {H z : Nat} {old : List Nat} {r : Row} {p : Nat×Nat}
    (carrier : Carrier z p r) (inside : p.1∈old ∧ p.2∈old)
    (valid : Valid P r) (lo : 0≤r.signedValue) (hi : r.signedValue≤(H:Int)) :
    Data P H z old r := by
  refine ⟨valid,lo,hi,(carrier z).mpr (Or.inl rfl),?_⟩
  intro a ha
  rcases (carrier a).mp ha with h|h|h
  · exact Or.inl h
  · exact Or.inr (h.symm ▸ inside.1)
  · exact Or.inr (h.symm ▸ inside.2)

theorem exists_batch (P : Nat → Prop) (H z : Nat) (s l r same : List Nat)
    (ns : s.Nodup) (nl : l.Nodup) (nr : r.Nodup) (nt : same.Nodup)
    (fresh : z∉s) (hz : P z) (ztop : z≤H)
    (source : ∀a∈s,P a ∧ a≤H)
    (low : ∀a∈l,a∈s ∧ a<z ∧ a≤H-z)
    (high : ∀a∈r,a∈s ∧ z<a ∧ H-a≤z)
    (matches : ∀a∈same,a∈s ∧ ((a≤z ∧ 2*z≤H) ∨ (z≤a ∧ H≤2*z))) :
    Nonempty (Batch P H z s
      ((choices s).length+(choices l).length+(choices r).length+same.length)) := by
  let middleRows := (choices s).map (middle z)
  let sides := choices l++choices r
  let outerRows := sides.map (companion z)
  let doubleRows := same.map (repeated z)
  have mids p (hp : p∈choices s) := proper_pairs ns fresh p hp
  have middleInfo p (hp : p∈choices s) :
      Data P H z s (middle z p) ∧ (middle z p).x<(middle z p).z ∧ (middle z p).z<(middle z p).y := by
    obtain ⟨a,b⟩ := inside hp
    obtain ⟨ord,np,nq⟩ := mids p hp
    obtain ⟨v,one,two,lo,hi⟩ := middle_properties (source _ a).1 (source _ b).1 hz ord
      (Ne.symm np) (Ne.symm nq) (source _ b).2 ztop
    exact ⟨pairData (middle_support z p) ⟨a,b⟩ v lo hi,one,two⟩
  have sideInfo p (hp : p∈sides) :
      Data P H z s (companion z p) ∧ (companion z p).x<(companion z p).y ∧
        ((companion z p).z<(companion z p).x ∨ (companion z p).y<(companion z p).z) := by
    rcases List.mem_append.mp hp with left|right
    · obtain ⟨a,b⟩ := inside left
      have f := low _ a
      have g := low _ b
      obtain ⟨v,one,two,lo,hi⟩ := companion_left (source _ f.1).1 (source _ g.1).1 hz
        (ordered nl left) g.2.1 g.2.2 ztop
      exact ⟨pairData (companion_support z p) ⟨f.1,g.1⟩ v lo hi,one,two⟩
    · obtain ⟨a,b⟩ := inside right
      have f := high _ a
      have g := high _ b
      obtain ⟨v,one,two,lo,hi⟩ := companion_right (source _ f.1).1 (source _ g.1).1 hz
        (ordered nr right) f.2.1 f.2.2 (source _ g.1).2
      exact ⟨pairData (companion_support z p) ⟨f.1,g.1⟩ v lo hi,one,two⟩
  have repInfo a (ha : a∈same) : Data P H z s (repeated z a) := by
    have inc := matches a ha
    have na : a≠z := by
      intro e
      exact fresh (e ▸ inc.1)
    obtain ⟨v,lo,hi⟩ := repeated_properties hz (source a inc.1).1 na (source a inc.1).2 inc.2
    refine ⟨v,lo,hi,Or.inl rfl,?_⟩
    intro u hu
    change u=z ∨ u=z ∨ u=a at hu
    rcases hu with e|e|e
    · exact Or.inl e
    · exact Or.inl e
    · exact Or.inr (e.symm ▸ inc.1)
  have sideND : sides.Nodup := side_pairs nl nr (by
    intro a ha hb
    have x := (low a ha).2.1
    have y := (high a hb).2.1
    omega)
  have sideProper : ∀p∈sides,p.1<p.2 ∧ p.1≠z ∧ p.2≠z := by
    intro p hp
    rcases List.mem_append.mp hp with h|h
    · have x := (low _ (inside h).1).2.1
      have y := (low _ (inside h).2).2.1
      exact ⟨ordered nl h,by omega,by omega⟩
    · have x := (high _ (inside h).1).2.1
      have y := (high _ (inside h).2).2.1
      exact ⟨ordered nr h,by omega,by omega⟩
  have mn : middleRows.Nodup := mapped_pairs (distinct ns) mids (fun p _ => middle_support z p)
  have cn : outerRows.Nodup := mapped_pairs sideND sideProper (fun p _ => companion_support z p)
  have dn : doubleRows.Nodup := mapped_repeats nt
  have all : ((middleRows++outerRows++doubleRows)++[]).Nodup := by
    apply separate (z:=z) mn cn dn (by simp)
    · intro t ht
      obtain ⟨p,hp,rfl⟩ := List.mem_map.mp ht
      have x := middleInfo p hp
      exact ⟨x.2.1,x.2.2,x.1.fresh⟩
    · intro t ht
      obtain ⟨p,hp,rfl⟩ := List.mem_map.mp ht
      have x := sideInfo p hp
      exact ⟨x.2.1,x.2.2,x.1.fresh⟩
    · intro t ht
      obtain ⟨a,ha,rfl⟩ := List.mem_map.mp ht
      exact ⟨rfl,(repInfo a ha).fresh⟩
    · simp
  refine ⟨⟨middleRows++outerRows++doubleRows,?_,by simpa only [List.append_nil] using all,?_⟩⟩
  · simp only [middleRows,outerRows,doubleRows,sides,List.length_append,List.length_map]
    omega
  · intro t ht
    rcases List.mem_append.mp ht with first|hd
    · rcases List.mem_append.mp first with hm|hc
      · obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hm
        exact (middleInfo p hp).1
      · obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hc
        exact (sideInfo p hp).1
    · obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hd
      exact repInfo a ha

end Erdos41.EndpointFreshRecords
#print axioms Erdos41.EndpointFreshRecords.exists_batch
