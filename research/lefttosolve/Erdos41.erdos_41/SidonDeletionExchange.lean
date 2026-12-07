module
prelude
public import ListTripleBridge
public import Init.ByCases

@[expose] public section
namespace Erdos41.SidonDeletionExchange
open ListTripleBridge

private theorem support {P : Nat → Prop} {a b c : Nat}
    (ha : P a) (hb : P b) (hc : P c) : ∀t,t∈[a,b,c] → P t := by
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl <;> assumption

/-- An affine relation q-2c=constant has at most one old short site c. -/
theorem double_injective {P : Nat → Prop} (B : Unique P)
    {q s c d : Nat} (hq : P q) (hs : P s) (hc : P c) (hd : P d)
    (eq : q+2*d=s+2*c) : c=d := by
  have perm := B [d,d,q] [c,c,s] (support hd hd hq) (support hc hc hs)
    rfl rfl (by simp only [List.sum_cons,List.sum_nil,Nat.add_zero]; omega)
  by_cases cd : c=d
  · exact cd
  · let w (i : Nat) : Nat := if i=d then 1 else 0
    have cnt := (perm.map w).sum_nat
    by_cases qd : q=d <;> by_cases sd : s=d <;>
      simp [w,cd,qd,sd] at cnt

/-- At a fixed anchor b the midpoint-blocking pairs are disjoint. -/
theorem matching {P : Nat → Prop} (B : Unique P) {p q s a b c d : Nat}
    (hq : P q) (hs : P s) (hc : P c) (hd : P d) (le : a≤b)
    (first : p+q=2*(b+c-a)) (second : p+s=2*(b+d-a)) : c=d :=
  double_injective B hq hs hc hd (by omega)

/-- Removing a destroys the old ordinary obstruction to adding b+c-a. -/
theorem unique_negative {P : Nat → Prop} (B : Unique P)
    {a b c x u v z : Nat} (ha : P a) (hb : P b) (hc : P c)
    (hu : P u) (hv : P v) (hz : P z) (ab : a≠b) (ac : a≠c)
    (candidate : b+c=a+x) (obstruction : u+v=z+x) : z=a := by
  have perm := B [z,b,c] [a,u,v] (support hz hb hc) (support ha hu hv)
    rfl rfl (by simp only [List.sum_cons,List.sum_nil,Nat.add_zero]; omega)
  have hit := perm.mem_iff.mpr (show a∈[a,u,v] from .head _)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hit
  omega

end Erdos41.SidonDeletionExchange
#print axioms Erdos41.SidonDeletionExchange.double_injective
#print axioms Erdos41.SidonDeletionExchange.matching
#print axioms Erdos41.SidonDeletionExchange.unique_negative
