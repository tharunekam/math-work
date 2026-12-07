module

prelude
public import PrefixTransplant
public import Init.Data.List.Count

@[expose] public section

namespace Erdos41.DilateForbiddenWord

open PrefixTransplant

/-- Fixed-order uniqueness for lists of nonnegative integers. -/
def Unique (h : Nat) (A : Nat → Prop) : Prop :=
  ∀ u v : List Nat, Supported A u → Supported A v →
    u.length=h → v.length=h → u.sum=v.sum → u.Perm v

private theorem supported_add {A : Nat → Prop} {u v : List Nat}
    (hu : Supported A u) (hv : Supported A v) : Supported A (u++v) := by
  intro z hz
  rcases List.mem_append.mp hz with h|h
  · exact hu z h
  · exact hv z h

private theorem supported_copies {A : Nat → Prop} {z : Nat} (hz : A z) (q : Nat) :
    Supported A (List.replicate q z) := by
  intro a ha
  simpa [List.eq_of_mem_replicate ha] using hz

/-- If the endpoint differs from the source sites, q copies of it cannot
fit among fewer than q remaining slots. This is the cardinal obstruction
for every telescoping word, in arbitrary order h. -/
theorem insufficient_slots {A : Nat → Prop} {h q z : Nat} (unique : Unique h A)
    (pos left right : List Nat) (hz : A z) (hp : Supported A pos)
    (hl : Supported A left) (hr : Supported A right) (outside : z ∉ pos)
    (lshape : pos.length+left.length=h) (rshape : q+right.length=h)
    (short : left.length<q) :
    pos.sum+left.sum ≠ q*z+right.sum := by
  intro eq
  have perm := unique (pos++left) (List.replicate q z++right)
    (supported_add hp hl) (supported_add (supported_copies hz q) hr)
    (by simpa only [List.length_append] using lshape)
    (by simpa only [List.length_append,List.length_replicate] using rshape)
    (by simpa only [List.sum_append,List.sum_replicate_nat] using eq)
  have c := perm.count_eq z
  have no := List.count_eq_zero_of_not_mem outside
  have cap : left.count z ≤ left.length := List.count_le_length
  simp only [List.count_append,List.count_replicate_self,no,Nat.zero_add] at c
  omega

/-- Applying all the spare pairs to a positive prefix keeps the order h. -/
theorem member_no_edge {A : Nat → Prop} {h p q x y : Nat} (unique : Unique h A)
    (hx : A x) (hy : A y) (diff : x≠y) (big : h<p+q)
    (left right : List Nat) (hl : Supported A left) (hr : Supported A right)
    (ls : p+left.length=h) (rs : q+right.length=h) :
    p*x+left.sum ≠ q*y+right.sum := by
  apply fun eq => insufficient_slots unique (List.replicate p x) left right hy
    (supported_copies hx p) hl hr (fun hm => diff (List.eq_of_mem_replicate hm).symm)
    (by simpa only [List.length_replicate] using ls) rs (by omega)
    (by simpa only [List.sum_replicate_nat] using eq)

end Erdos41.DilateForbiddenWord

#print axioms Erdos41.DilateForbiddenWord.insufficient_slots
#print axioms Erdos41.DilateForbiddenWord.member_no_edge
