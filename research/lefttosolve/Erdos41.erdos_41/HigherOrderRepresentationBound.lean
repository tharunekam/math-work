module
prelude
public import ListTripleBridge
public import Init.Data.List.Nat.Sum
public import Init.Data.List.Pairwise
public import Init.Data.List.Impl

@[expose] public section
namespace Erdos41.HigherOrderRepresentationBound

/-- All ordered k-tuples from a finite list of sites, with repetition. -/
def words (sites : List Nat) : Nat → List (List Nat)
  | 0 => [[]]
  | k+1 => sites.flatMap (fun x => (words sites k).map (x :: ·))

theorem word_count (sites : List Nat) (k : Nat) :
    (words sites k).length=sites.length^k := by
  induction k with
  | zero => simp [words]
  | succ k ih =>
    simp only [words,List.length_flatMap,List.length_map,ih,List.map_const',
      List.sum_replicate_nat,Nat.pow_succ]
    exact Nat.mul_comm _ _

private theorem word_mem {sites xs : List Nat} (all : ∀x,x∈xs → x∈sites) :
    xs∈words sites xs.length := by
  induction xs with
  | nil => simp [words]
  | cons x xs ih =>
    apply List.mem_flatMap.mpr
    exact ⟨x,all x (by simp),List.mem_map.mpr
      ⟨xs,ih (fun a h => all a (by simp [h])),rfl⟩⟩

/-- The prefix is ordered. The final triple is listed in any fixed
antisymmetric order on sites. This includes numeric order, and lexicographic
order on (role, site) for distinct prescribed roles. -/
def Valid (sites : List Nat) (order : Nat → Nat → Prop) (k m : Nat)
    (rep : List Nat × List Nat) : Prop :=
  rep.1.length=k ∧ rep.2.length=3 ∧
  (∀x,x∈rep.1 → x∈sites) ∧ (∀x,x∈rep.2 → x∈sites) ∧
  rep.2.Pairwise order ∧ rep.1.sum+rep.2.sum=m

theorem determined {sites : List Nat} {order : Nat → Nat → Prop}
    (antisym : ∀x y,order x y → order y x → x=y)
    (unique : ListTripleBridge.Unique (fun x => x∈sites))
    {k m : Nat} {p q : List Nat × List Nat}
    (hp : Valid sites order k m p) (hq : Valid sites order k m q)
    (same : p.1=q.1) : p=q := by
  obtain ⟨_,n₁,_,s₁,o₁,v₁⟩ := hp
  obtain ⟨_,n₂,_,s₂,o₂,v₂⟩ := hq
  rw [same] at v₁
  have perm := unique p.2 q.2 s₁ s₂ n₁ n₂ (by omega)
  exact Prod.ext same (perm.eq_of_pairwise (fun x y _ _ => antisym x y) o₁ o₂)

/-- An actual finite ordinary B₃ family has at most n^k distinct
(k+3)-representations of a target with its last three sites canonically
ordered. There is no role-distribution or sampling assumption. -/
theorem capacity (sites : List Nat) (order : Nat → Nat → Prop)
    (antisym : ∀x y,order x y → order y x → x=y)
    (unique : ListTripleBridge.Unique (fun x => x∈sites))
    (k m : Nat) (family : List (List Nat × List Nat)) (distinct : family.Nodup)
    (valid : ∀r,r∈family → Valid sites order k m r) :
    family.length≤sites.length^k := by
  have nonrepeat : (family.map Prod.fst).Nodup := by
    apply List.pairwise_map.mpr
    apply List.Pairwise.imp_of_mem _ distinct
    intro p q hp hq ne eq
    exact ne (determined antisym unique (valid p hp) (valid q hq) eq)
  have contained : family.map Prod.fst ⊆ words sites k := by
    intro xs hx
    obtain ⟨p,mem,rfl⟩ := List.mem_map.mp hx
    have good := valid p mem
    have inc := word_mem good.2.2.1
    rwa [good.1] at inc
  simpa only [List.length_map,word_count] using nonrepeat.length_le_of_subset contained

end Erdos41.HigherOrderRepresentationBound
#print axioms Erdos41.HigherOrderRepresentationBound.determined
#print axioms Erdos41.HigherOrderRepresentationBound.capacity
