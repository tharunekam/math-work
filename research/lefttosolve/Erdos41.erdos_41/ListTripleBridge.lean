module
prelude
public import Init.Data.List.Perm
public import Init.Data.List.Nat.Sum
public import Init.Omega
public import Init.RCases
@[expose] public section

namespace Erdos41.ListTripleBridge

/-- This predicate unfolds to the worker's list-based B₃ condition. -/
def Unique (P : Nat → Prop) : Prop :=
  ∀ u v : List Nat, (∀ x, x ∈ u → P x) → (∀ x, x ∈ v → P x) →
    u.length = 3 → v.length = 3 → u.sum = v.sum → u.Perm v

private theorem support_three {P : Nat → Prop} {a b c : Nat} (ha : P a) (hb : P b) (hc : P c) :
    ∀ x, x ∈ [a,b,c] → P x := by
  intro x h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> assumption

theorem rectangle {P : Nat → Prop} (hP : Unique P) (s t u v : Nat)
    (h₁ : P (s+u)) (h₂ : P (s+v)) (h₃ : P (t+u)) (h₄ : P (t+v)) : s = t ∨ u = v := by
  let a := s+u
  let b := s+v
  let c := t+u
  let d := t+v
  have perm : ([a,a,d] : List Nat).Perm [a,b,c] :=
    hP _ _ (support_three h₁ h₁ h₄) (support_three h₁ h₂ h₃) rfl rfl
      (by simp only [List.sum_cons, List.sum_nil, Nat.add_zero, a,b,c,d]; omega)
  have pair : ([a,d] : List Nat).Perm [b,c] := perm.cons_inv
  have hm := pair.mem_iff.mp (show a ∈ [a,d] from .head _)
  simp only [List.mem_cons, List.not_mem_nil, or_false, a,b,c] at hm
  omega

/-- List uniqueness depends only on the underlying unordered representation.
The projection may use any bag type with the ordinary quotient, membership,
cardinality and sum equations on list representatives. -/
theorem quotient_iff {β : Type} (P : Nat → Prop)
    (mk : List Nat → β) (member : Nat → β → Prop) (count value : β → Nat)
    (covers : ∀ m, ∃ l, mk l = m)
    (equal : ∀ l r, mk l = mk r ↔ l.Perm r)
    (member_mk : ∀ (x : Nat) l, member x (mk l) ↔ x ∈ l)
    (count_mk : ∀ l, count (mk l) = l.length)
    (value_mk : ∀ l, value (mk l) = l.sum) :
    Unique P ↔ ∀ a b, (∀ x, member x a → P x) → (∀ x, member x b → P x) →
      count a = 3 → count b = 3 → value a = value b → a = b := by
  constructor
  · intro h a b ha hb hca hcb hs
    obtain ⟨l,rfl⟩ := covers a
    obtain ⟨r,rfl⟩ := covers b
    apply (equal l r).mpr
    exact h l r (fun x hx => ha x ((member_mk x l).mpr hx))
      (fun x hx => hb x ((member_mk x r).mpr hx))
      ((count_mk l).symm.trans hca) ((count_mk r).symm.trans hcb)
      ((value_mk l).symm.trans (hs.trans (value_mk r)))
  · intro h l r hl hr hcl hcr hs
    apply (equal l r).mp
    exact h _ _ (fun x hx => hl x ((member_mk x l).mp hx))
      (fun x hx => hr x ((member_mk x r).mp hx))
      ((count_mk l).trans hcl) ((count_mk r).trans hcr)
      ((value_mk l).trans (hs.trans (value_mk r).symm))

/-- Mathlib's multiset carrier is definitionally this canonical quotient. The
actual membership, cardinality and sum need only their equations on representatives. -/
theorem permutation_quotient_iff (P : Nat → Prop)
    (member : Nat → Quotient (List.isSetoid Nat) → Prop)
    (count value : Quotient (List.isSetoid Nat) → Nat)
    (member_mk : ∀ (x : Nat) (l : List Nat), member x (Quotient.mk (List.isSetoid Nat) l) ↔ x ∈ l)
    (count_mk : ∀ l : List Nat, count (Quotient.mk (List.isSetoid Nat) l) = l.length)
    (value_mk : ∀ l : List Nat, value (Quotient.mk (List.isSetoid Nat) l) = l.sum) :
    Unique P ↔ ∀ a b, (∀ x, member x a → P x) → (∀ x, member x b → P x) →
      count a = 3 → count b = 3 → value a = value b → a = b :=
  quotient_iff P (fun l : List Nat => (Quotient.mk (List.isSetoid Nat) l)) member count value
    (fun m => Quot.inductionOn m (fun l => ⟨l,rfl⟩))
    (fun _ _ => ⟨Quotient.exact (s := List.isSetoid Nat), Quotient.sound (s := List.isSetoid Nat)⟩) member_mk count_mk value_mk

/-- Quotient realization of natural multiset membership, size and sum. The
pointwise definitions unfold to the same lifts used in Mathlib. -/
def quotient_member (x : Nat) (a : Quotient (List.isSetoid Nat)) : Prop :=
  Quot.liftOn a (fun l : List Nat => x ∈ l) (fun _ _ (h : List.Perm _ _) => propext h.mem_iff)

def quotient_count : Quotient (List.isSetoid Nat) → Nat :=
  Quot.lift List.length (fun _ _ (h : List.Perm _ _) => h.length_eq)

def quotient_sum (a : Quotient (List.isSetoid Nat)) : Nat :=
  Quot.liftOn a (fun l : List Nat => l.sum) (fun _ _ (h : List.Perm _ _) => h.sum_nat)

/-- Up to definitional equality this is the natural-number multiset B₃
condition. It takes no extra assumptions about the quotient representation. -/
theorem list_iff_multiset_quotient (P : Nat → Prop) :
    Unique P ↔ ∀ a b : Quotient (List.isSetoid Nat),
      (∀ x, quotient_member x a → P x) → (∀ x, quotient_member x b → P x) →
      quotient_count a = 3 → quotient_count b = 3 → quotient_sum a = quotient_sum b → a = b :=
  permutation_quotient_iff P quotient_member quotient_count quotient_sum
    (fun _ _ => Iff.rfl) (fun _ => rfl) (fun _ => rfl)

end Erdos41.ListTripleBridge
#print axioms Erdos41.ListTripleBridge.rectangle
#print axioms Erdos41.ListTripleBridge.quotient_iff
#print axioms Erdos41.ListTripleBridge.permutation_quotient_iff
#print axioms Erdos41.ListTripleBridge.list_iff_multiset_quotient
