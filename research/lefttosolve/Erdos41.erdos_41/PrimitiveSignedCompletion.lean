module

prelude
public import Init.Data.List.Perm
public import Init.Data.List.Count
public import Init.Data.List.Nat.Sum
public import Init.Omega

@[expose] public section
namespace Erdos41.PrimitiveSignedCompletion

def On (S : Nat → Prop) (xs : List Nat) : Prop := ∀ x ∈ xs, S x

def Proper (p n : List Nat) : Prop := ∀ x ∈ p, x ∉ n

def BH (h : Nat) (S : Nat → Prop) : Prop :=
  ∀ p q : List Nat, p.length = h → q.length = h →
    On S p → On S q → p.sum = q.sum → p.Perm q

private theorem on_append {S : Nat → Prop} {p q : List Nat}
    (hp : On S p) (hq : On S q) : On S (p ++ q) := by
  intro x hx
  rcases List.mem_append.mp hx with h | h
  · exact hp x h
  · exact hq x h

private theorem zero_either (p n : List Nat) (hp : Proper p n) (x : Nat) :
    p.count x = 0 ∨ n.count x = 0 := by
  rcases Decidable.em (x ∈ p) with h | h
  · exact Or.inr (List.count_eq_zero_of_not_mem (hp x h))
  · exact Or.inl (List.count_eq_zero_of_not_mem h)

theorem split (p n u v : List Nat) (hp : Proper p n) (hu : Proper u v)
    (cross : (p ++ v).Perm (u ++ n)) : p.Perm u ∧ n.Perm v := by
  have counts (x : Nat) : p.count x = u.count x ∧ n.count x = v.count x := by
    have eq := List.perm_iff_count.mp cross x
    simp only [List.count_append] at eq
    have hp' := zero_either p n hp x
    have hu' := zero_either u v hu x
    omega
  exact ⟨List.perm_iff_count.mpr fun x => (counts x).1,
    List.perm_iff_count.mpr fun x => (counts x).2⟩

theorem unique {h : Nat} {S : Nat → Prop} (bh : BH h S)
    (p n u v : List Nat) (hp : Proper p n) (hu : Proper u v)
    (sp : On S p) (sn : On S n) (su : On S u) (sv : On S v)
    (arity : p.length + n.length = h) (pos : p.length = u.length)
    (neg : n.length = v.length)
    (eq : (p.sum : Int) - n.sum = (u.sum : Int) - v.sum) :
    p.Perm u ∧ n.Perm v := by
  apply split p n u v hp hu
  apply bh (p ++ v) (u ++ n)
  · simp only [List.length_append]
    omega
  · simp only [List.length_append]
    omega
  · exact on_append sp sv
  · exact on_append su sn
  · simp only [List.sum_append]
    omega

theorem after_fixing {h : Nat} {S : Nat → Prop} (bh : BH h S)
    (fixedPos fixedNeg p n u v : List Nat)
    (hp : Proper p n) (hu : Proper u v)
    (sp : On S p) (sn : On S n) (su : On S u) (sv : On S v)
    (arity : p.length + n.length = h) (pos : p.length = u.length)
    (neg : n.length = v.length)
    (eq : ((fixedPos ++ p).sum : Int) - (fixedNeg ++ n).sum =
          ((fixedPos ++ u).sum : Int) - (fixedNeg ++ v).sum) :
    p.Perm u ∧ n.Perm v := by
  apply unique bh p n u v hp hu sp sn su sv arity pos neg
  simp only [List.sum_append, Int.natCast_add] at eq
  omega

theorem canonical {h : Nat} {S : Nat → Prop} (bh : BH h S)
    (fixedPos fixedNeg p n u v : List Nat)
    (hp : Proper p n) (hu : Proper u v)
    (sp : On S p) (sn : On S n) (su : On S u) (sv : On S v)
    (arity : p.length + n.length = h) (pos : p.length = u.length)
    (neg : n.length = v.length)
    (eq : ((fixedPos ++ p).sum : Int) - (fixedNeg ++ n).sum =
          ((fixedPos ++ u).sum : Int) - (fixedNeg ++ v).sum)
    (op : p.Pairwise (· ≤ ·)) (onu : n.Pairwise (· ≤ ·))
    (ou : u.Pairwise (· ≤ ·)) (ov : v.Pairwise (· ≤ ·)) :
    p = u ∧ n = v := by
  obtain ⟨pp, nn⟩ := after_fixing bh fixedPos fixedNeg p n u v hp hu sp sn su sv arity pos neg eq
  exact ⟨List.Perm.eq_of_pairwise (fun _ _ _ _ => Nat.le_antisymm) op ou pp,
    List.Perm.eq_of_pairwise (fun _ _ _ _ => Nat.le_antisymm) onu ov nn⟩

#print axioms canonical
#print axioms split
#print axioms unique
#print axioms after_fixing

end Erdos41.PrimitiveSignedCompletion
