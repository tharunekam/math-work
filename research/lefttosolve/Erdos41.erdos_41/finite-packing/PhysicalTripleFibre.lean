module
prelude
public import TripleOrbitB3
public import Init.Data.List.Pairwise

@[expose] public section
namespace Erdos41.PhysicalTripleFibre
open TripleOrbitCounts

/-- All distinct orderings of one three-site multiset, with repeated sites allowed. -/
def fibre (a b c : Nat) : List (Nat × Nat × Nat) :=
  if a=b then
    if b=c then [(a,a,a)] else [(a,a,c),(a,c,a),(c,a,a)]
  else if a=c then [(a,b,a),(b,a,a),(a,a,b)]
  else if b=c then [(a,b,b),(b,a,b),(b,b,a)]
  else [(a,b,c),(b,c,a),(c,a,b),(a,c,b),(c,b,a),(b,a,c)]

theorem nodup (a b c : Nat) : (fibre a b c).Nodup := by
  by_cases ab : a=b <;> by_cases ac : a=c <;> by_cases bc : b=c <;>
    simp_all [fibre, List.nodup_cons, Prod.mk.injEq, ne_comm]
  simp [Ne.symm bc, List.nodup_cons, Prod.mk.injEq, bc]

theorem mem (a b c x y z : Nat) :
    (x,y,z) ∈ fibre a b c ↔ images a b c x y z := by
  by_cases ab : a=b <;> by_cases ac : a=c <;> by_cases bc : b=c <;>
    simp_all [fibre, images, slot, Prod.mk.injEq, or_left_comm, or_comm]

/-- The list enumerates exactly the whole physical fibre under the B₃ hypothesis. -/
theorem physical {P : Nat → Prop} (unique : ListTripleBridge.Unique P)
    {a b c x y z : Nat} (ha : P a) (hb : P b) (hc : P c)
    (hx : P x) (hy : P y) (hz : P z) :
    a+b+c=x+y+z ↔ (x,y,z) ∈ fibre a b c :=
  (sum_iff unique ha hb hc hx hy hz).trans (mem a b c x y z).symm

/-- The unweighted local quadratic loss is exactly five or nine at a repeated
site triple, and vanishes at three distinct sites. -/
theorem deficit (a b c : Nat) :
    6*(fibre a b c).length = (fibre a b c).length * (fibre a b c).length +
      (if a=b ∧ b=c then 5 else if a=b ∨ b=c ∨ a=c then 9 else 0) := by
  by_cases ab : a=b <;> by_cases ac : a=c <;> by_cases bc : b=c <;>
    simp_all [fibre]

/-- Three disjoint roles have at most one ordered representation in each physical cell. -/
theorem disjoint {F G H : Nat → Prop}
    (unique : ListTripleBridge.Unique (fun t => F t ∨ G t ∨ H t))
    (fg : ∀t, F t → G t → False) (fh : ∀t, F t → H t → False)
    (gh : ∀t, G t → H t → False) {a b c x y z : Nat}
    (ha : F a) (hb : G b) (hc : H c) (hx : F x) (hy : G y) (hz : H z)
    (eq : a+b+c=x+y+z) : x=a ∧ y=b ∧ z=c := by
  have perm := (sum_iff unique (Or.inl ha) (Or.inr (Or.inl hb)) (Or.inr (Or.inr hc))
    (Or.inl hx) (Or.inr (Or.inl hy)) (Or.inr (Or.inr hz))).mp eq
  rcases perm with e | e | e | e | e | e <;>
    rcases e with ⟨rfl,rfl,rfl⟩ <;> first
    | exact ⟨rfl,rfl,rfl⟩
    | exact False.elim (fg _ hx hb)
    | exact False.elim (fg _ ha hy)
    | exact False.elim (fh _ hx hc)
    | exact False.elim (gh _ hy hc)

end Erdos41.PhysicalTripleFibre
#print axioms Erdos41.PhysicalTripleFibre.nodup
#print axioms Erdos41.PhysicalTripleFibre.physical
#print axioms Erdos41.PhysicalTripleFibre.deficit
#print axioms Erdos41.PhysicalTripleFibre.disjoint
