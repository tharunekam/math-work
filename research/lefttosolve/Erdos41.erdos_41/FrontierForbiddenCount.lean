module
prelude
public import FrontierInsertionIff
public import Init.Data.List.Perm
public import Init.Data.List.Nat.Range

@[expose] public section
namespace Erdos41.FrontierForbiddenCount

/-- Values of a binary operation on two finite lists, including repetitions. -/
def combine (f : Nat → Nat → Nat) (u v : List Nat) : List Nat :=
  u.flatMap (fun a => v.map (f a))

private theorem len (f : Nat → Nat → Nat) (u v : List Nat) :
    (combine f u v).length=u.length*v.length := by
  induction u with
  | nil => simp [combine]
  | cons a u ih =>
    change ((v.map (f a))++combine f u v).length=(u.length+1)*v.length
    simp [ih,Nat.succ_mul,Nat.add_comm]

private theorem hit (f : Nat → Nat → Nat) {u v : List Nat} {a b : Nat}
    (ha : a∈u) (hb : b∈v) : f a b∈combine f u v :=
  List.mem_flatMap.mpr ⟨a,ha,List.mem_map.mpr ⟨b,hb,rfl⟩⟩

def pairs (r : List Nat) := combine (·+·) r r

def triples (r : List Nat) := combine (·+·) (pairs r) r

/-- Every value unavailable for insertion belongs to this explicit list.
Integer division can add harmless extra exclusions when its numerator
fails the required divisibility. -/
def forbidden (r : List Nat) : List Nat :=
  ((r ++ combine (·-·) (triples r) (pairs r)) ++
    combine (fun t a => (t-a)/2) (triples r) r) ++ (triples r).map (·/3)

def polynomial (n : Nat) := n+n^5+n^4+n^3

theorem count (r : List Nat) : (forbidden r).length=polynomial r.length := by
  simp only [forbidden,polynomial,pairs,triples,List.length_append,List.length_map,len,Nat.pow_succ,Nat.pow_zero,Nat.one_mul]
  ac_rfl

private theorem triple_entry {r : List Nat} {a b c : Nat} (ha : a∈r) (hb : b∈r) (hc : c∈r) :
    a+b+c∈triples r := hit (·+·) (hit (·+·) ha hb) hc

/-- A value omitted from the finite list is a fresh valid insertion. -/
theorem omitted {r : List Nat} {s x : Nat} (hs : s∈r)
    (valid : PrefixTransplant.B3 (fun a => a∈r)) (skip : x∉forbidden r) :
    x∉r ∧ PrefixTransplant.B3 (fun a => a∈x::r) := by
  simp only [forbidden,List.mem_append] at skip
  have fresh : x∉r := fun h => skip (Or.inl (Or.inl (Or.inl h)))
  refine ⟨fresh,(FrontierInsertionIff.insert_any_iff r x s hs valid fresh).mpr ⟨?_,?_,?_⟩⟩
  · cases b : (FrontierBitset.blocked r).testBit x with
    | false => rfl
    | true =>
      obtain ⟨a,ha,b,hb,c,hc,d,hd,e,he,eq⟩ := FrontierBitset.blocked_witness r x b
      have m := hit (·-·) (triple_entry hc hd he) (hit (·+·) ha hb)
      have v : c+d+e-(a+b)=x := by omega
      change c+d+e-(a+b)∈combine (·-·) (triples r) (pairs r) at m
      rw [v] at m
      exact False.elim (skip (Or.inl (Or.inl (Or.inr m))))
  · cases b : (FrontierExactBitset.twiceMask r).testBit (2*x) with
    | false => rfl
    | true =>
      obtain ⟨a,ha,old⟩ := FrontierBitset.right_witness _ r (2*x) b
      obtain ⟨c,hc,d,hd,e,he,eq⟩ := FrontierBitset.old3_witness r (a+2*x) old
      have m := hit (fun t y => (t-y)/2) (triple_entry hc hd he) ha
      have v : (c+d+e-a)/2=x := by omega
      rw [v] at m
      exact False.elim (skip (Or.inl (Or.inr m)))
  · cases b : (FrontierBitset.old3 r).testBit (3*x) with
    | false => rfl
    | true =>
      obtain ⟨c,hc,d,hd,e,he,eq⟩ := FrontierBitset.old3_witness r (3*x) b
      have m : x∈(triples r).map (·/3) :=
        List.mem_map.mpr ⟨c+d+e,triple_entry hc hd he,by omega⟩
      exact False.elim (skip (Or.inr m))

/-- An arbitrary nonempty B₃ row of n old points can be extended by
a fresh point no greater than n⁵+n⁴+n³+n, without ordering constraints. -/
theorem fresh_le {r : List Nat} {s : Nat} (hs : s∈r)
    (valid : PrefixTransplant.B3 (fun a => a∈r)) :
    ∃x, x≤polynomial r.length ∧ x∉r ∧ PrefixTransplant.B3 (fun a => a∈x::r) := by
  have existsOmitted : ∃x, x≤(forbidden r).length ∧ x∉forbidden r := by
    apply Classical.byContradiction
    intro none
    have sub : List.range ((forbidden r).length+1) ⊆ forbidden r := by
      intro x hx
      exact Classical.byContradiction (fun absent => none ⟨x,Nat.le_of_lt_succ (List.mem_range.mp hx),absent⟩)
    have h := List.nodup_range.length_le_of_subset sub
    simp only [List.length_range] at h
    omega
  obtain ⟨x,bound,skip⟩ := existsOmitted
  exact ⟨x,(count r) ▸ bound,omitted hs valid skip⟩

end Erdos41.FrontierForbiddenCount
#print axioms Erdos41.FrontierForbiddenCount.count
#print axioms Erdos41.FrontierForbiddenCount.omitted
#print axioms Erdos41.FrontierForbiddenCount.fresh_le
