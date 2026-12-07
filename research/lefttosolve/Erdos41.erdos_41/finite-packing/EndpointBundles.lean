module
prelude
public import EndpointRecordFamilies

@[expose] public section
namespace Erdos41.EndpointBundles
open CubicWindowPacking EndpointUnorderedPairs EndpointRecordFamilies

theorem mapped_pairs {z : Nat} {xs : List (Nat×Nat)} {build : Nat×Nat → Row}
    (nd : xs.Nodup) (proper : ∀p∈xs,p.1<p.2 ∧ p.1≠z ∧ p.2≠z)
    (covers : ∀p∈xs,Carrier z p (build p)) : (xs.map build).Nodup := by
  apply List.pairwise_map.mpr
  apply List.Pairwise.imp_of_mem _ nd
  intro p q hp hq ne eq
  obtain ⟨po,pa,pb⟩ := proper p hp
  obtain ⟨qo,qa,qb⟩ := proper q hq
  exact ne (recover (covers p hp) (covers q hq) po qo pa pb qa qb eq)

theorem mapped_repeats {z : Nat} {s : List Nat} (nd : s.Nodup) :
    (s.map (repeated z)).Nodup := by
  apply List.pairwise_map.mpr
  exact nd.imp (fun h eq => h (congrArg Row.z eq))

theorem side_pairs {left right : List Nat} (nl : left.Nodup) (nr : right.Nodup)
    (apart : ∀x∈left,x∉right) : (choices left++choices right).Nodup := by
  apply List.nodup_append.mpr
  refine ⟨distinct nl,distinct nr,?_⟩
  intro p hp q hq eq
  subst q
  exact apart p.1 (inside hp).1 (inside hq).1

theorem proper_pairs {sites : List Nat} {z : Nat} (nd : sites.Nodup)
    (fresh : z∉sites) : ∀p∈choices sites,p.1<p.2 ∧ p.1≠z ∧ p.2≠z := by
  intro p hp
  have k := inside hp
  exact ⟨ordered nd hp,fun e => fresh (e ▸ k.1),fun e => fresh (e ▸ k.2)⟩

/-- The median, outer, and doublepositive records have mutually exclusive
ordering patterns. Every new record contains z and is disjoint from all old ones. -/
theorem separate {m c d o : List Row} {z : Nat}
    (mn : m.Nodup) (cn : c.Nodup) (dn : d.Nodup) (on : o.Nodup)
    (mk : ∀r∈m,r.x<r.z ∧ r.z<r.y ∧ Hit r z)
    (ck : ∀r∈c,r.x<r.y ∧ (r.z<r.x ∨ r.y<r.z) ∧ Hit r z)
    (dk : ∀r∈d,r.x=r.y ∧ Hit r z)
    (ok : ∀r∈o,¬Hit r z) : ((m++c++d)++o).Nodup := by
  have mc : (m++c).Nodup := by
    apply List.nodup_append.mpr
    refine ⟨mn,cn,?_⟩
    intro r hr s hs eq
    subst s
    have x := mk r hr
    have y := ck r hs
    omega
  have mcd : (m++c++d).Nodup := by
    apply List.nodup_append.mpr
    refine ⟨mc,dn,?_⟩
    intro r hr s hs eq
    subst s
    have x := dk r hs
    rcases List.mem_append.mp hr with hm|hc
    · have y := mk r hm
      omega
    · have y := ck r hc
      omega
  apply List.nodup_append.mpr
  refine ⟨mcd,on,?_⟩
  intro r hr s hs eq
  subst s
  apply ok r hs
  rcases List.mem_append.mp hr with hmc|hd
  · rcases List.mem_append.mp hmc with hm|hc
    · exact (mk r hm).2.2
    · exact (ck r hc).2.2
  · exact (dk r hd).2

end Erdos41.EndpointBundles
#print axioms Erdos41.EndpointBundles.mapped_pairs
#print axioms Erdos41.EndpointBundles.side_pairs
#print axioms Erdos41.EndpointBundles.separate
