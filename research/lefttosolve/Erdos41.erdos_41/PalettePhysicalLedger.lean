module
prelude
public import PaletteCollisionBins
public import QuadrupleEnumeration

@[expose] public section
namespace Erdos41.PalettePhysicalLedger
open PaletteCollisionBins IntegerHistogram PrimitiveQuadFibres
open QuadrupleEnumeration

def offset (r : Quad) : Int := (r.a:Int)+r.b-r.c-r.e

private theorem sum_bound (xs : List Nat) (f : Nat → Nat) (B : Nat)
    (each : ∀x∈xs,f x≤B) : (xs.map f).sum≤xs.length*B := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have first := each x (.head _)
    have more := ih (fun y hy => each y (.tail _ hy))
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul]
    omega

/-- Every primitive exact-displacement fibre has at most twice the vertex
count, even for lists that omit some of its rows. -/
theorem primitive (sites : List Nat) (unique : ListTripleBridge.Unique (fun x => x∈sites))
    (rs : List Quad) (distinct : rs.Nodup)
    (members : ∀r∈rs,r.a∈sites ∧ r.b∈sites ∧ r.c∈sites ∧ r.e∈sites)
    (clean : ∀r∈rs,shared r=false) (d : Int) (fixed : ∀r∈rs,offset r=d) :
    rs.length≤2*sites.length := by
  have ok : ∀r∈rs,Admissible (fun x => x∈sites) r := by
    intro r hr
    obtain ⟨a,b,c,e⟩ := members r hr
    have h := clean r hr
    have ne : ¬(r.a=r.c ∨ r.a=r.e ∨ r.b=r.c ∨ r.b=r.e) := by
      simpa only [shared,decide_eq_false_iff_not] using h
    exact ⟨a,b,c,e,fun ha => ne (Or.inl ha),fun ha => ne (Or.inr (Or.inl ha)),
      fun hb => ne (Or.inr (Or.inr (Or.inl hb))),fun hb => ne (Or.inr (Or.inr (Or.inr hb)))⟩
  have bound := PrimitiveQuadFibres.weighted (fun x => x∈sites) unique rs sites distinct
    ok members d fixed (fun _ => 1)
  simp only [Int.one_pow, WindowOverlapCapacity.const_total, Int.mul_one] at bound
  omega

/-- Signed comparisons inject into a primitive ledger over K exact defects,
plus the unconditional shared-coordinate codebook. -/
theorem covers (sites : List Nat) (unique : ListTripleBridge.Unique (fun x => x∈sites))
    (rs : List Quad) (distinct : rs.Nodup)
    (members : ∀r∈rs,r.a∈sites ∧ r.b∈sites ∧ r.c∈sites ∧ r.e∈sites)
    (K : Nat) (key : Quad → Nat) (decode : Nat → Int)
    (inside : ∀r∈rs,key r<K) (fiber : ∀r∈rs,offset r=decode (key r)) :
    rs.length ≤ K*(2*sites.length)+4*sites.length^3 := by
  let pr := rs.filter (fun r => !(shared r))
  let sh := rs.filter shared
  have prSub : ∀r∈pr,r∈rs := by intro r h; exact (List.mem_filter.mp h).1
  have shSub : ∀r∈sh,r∈rs := by intro r h; exact (List.mem_filter.mp h).1
  have npr : pr.Nodup := List.Nodup.sublist List.filter_sublist distinct
  have nsh : sh.Nodup := List.Nodup.sublist List.filter_sublist distinct
  have cap (j : Nat) : occupancy key pr j ≤ 2*sites.length := by
    let one := pr.filter (fun r => decide (key r=j))
    have inPart {r : Quad} (h : r∈one) : r∈pr := (List.mem_filter.mp h).1
    apply primitive sites unique one (List.Nodup.sublist List.filter_sublist npr)
        (fun r h => members r (prSub r (inPart h)))
        (fun r h => by
          have yes := (List.mem_filter.mp (inPart h)).2
          change (!shared r)=true at yes
          cases eq : shared r <;> simp_all)
        (decode j)
    intro r h
    have eq : key r=j := of_decide_eq_true (List.mem_filter.mp h).2
    exact (fiber r (prSub r (inPart h))).trans (congrArg decode eq)
  have cutoff := grouped key pr K (fun _ => 1) (fun r h => inside r (prSub r h))
  simp only [Nat.mul_one,List.map_const',List.sum_replicate_nat] at cutoff
  have bound := sum_bound (List.range K) (occupancy key pr) (2*sites.length)
    (fun j _ => cap j)
  rw [List.length_range,cutoff] at bound
  have rest := exceptional_count sh sites nsh (fun r h => members r (shSub r h))
    (fun r h => (List.mem_filter.mp h).2)
  have eq := (List.filter_append_perm shared rs).length_eq
  change (sh++pr).length=rs.length at eq
  rw [List.length_append] at eq
  omega

end Erdos41.PalettePhysicalLedger
#print axioms Erdos41.PalettePhysicalLedger.primitive
#print axioms Erdos41.PalettePhysicalLedger.covers
