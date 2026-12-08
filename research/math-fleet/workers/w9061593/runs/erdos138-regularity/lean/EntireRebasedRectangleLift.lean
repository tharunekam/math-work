import Mathlib

namespace E138Regularity.Higher

/-- A small-drift cyclic interval with one genuine interior marked site
lifts in its entirety into the inherited ordinary parent. The returned
nonnegative intercept works for *all* child sites. -/
theorem lift_entire_child_from_interior {p L K q R : ℕ} [NeZero p]
    (a : ZMod p) (j₀ : Fin L) (parent : K ≤ p) (drift : ∀ j : Fin L, j.val*q ≤ R)
    (left : R ≤ (a+(q : ZMod p)*(j₀.val : ZMod p)).val)
    (right : (a+(q : ZMod p)*(j₀.val : ZMod p)).val+R < K) :
    ∃ s : ℕ, (s : ZMod p)=a ∧ ∀ j : Fin L,
      s+j.val*q<K ∧ (a+(q : ZMod p)*(j.val : ZMod p)).val=s+j.val*q := by
  let r := (a+(q : ZMod p)*(j₀.val : ZMod p)).val
  let s := r-j₀.val*q
  have lower : j₀.val*q ≤ r := (drift j₀).trans left
  have base : s+j₀.val*q=r := Nat.sub_add_cancel lower
  have cyclic : (r : ZMod p)=a+(q : ZMod p)*(j₀.val : ZMod p) := ZMod.natCast_zmod_val _
  have eq : (s : ZMod p)=a := by
    have cancelled : (s : ZMod p)+(q : ZMod p)*(j₀.val : ZMod p)=a+(q : ZMod p)*(j₀.val : ZMod p) := calc
      (s : ZMod p)+(q : ZMod p)*(j₀.val : ZMod p) = ((s+j₀.val*q : ℕ) : ZMod p) := by
        push_cast
        ring
      _ = (r : ZMod p) := congrArg (fun n : ℕ => (n : ZMod p)) base
      _ = _ := cyclic
    exact add_right_cancel cancelled
  refine ⟨s,eq,?_⟩
  intro j
  have rbound : r+R<K := right
  have below : s+j.val*q<K := by
    have sBelow : s ≤ r := Nat.sub_le _ _
    have control := drift j
    omega
  refine ⟨below, ?_⟩
  have rep : a+(q : ZMod p)*(j.val : ZMod p) = ((s+j.val*q : ℕ) : ZMod p) := by
    rw [← eq]
    push_cast
    ring
  rw [rep, ZMod.val_natCast_of_lt (below.trans_le parent)]

/-- One surviving interior tuple suffices to lift every coordinate and
every site of the new rectangle simultaneously. Its original marked
support may be sparse and need not be a Cartesian product. -/
theorem lift_entire_rebased_rectangle {I : Type*} {p q R : ℕ} [NeZero p]
    (child parent : I → ℕ) (a : I → ZMod p) (seed : (i : I) → Fin (child i))
    (fits : ∀ i, parent i ≤ p) (drift : ∀ i (j : Fin (child i)), j.val*q ≤ R)
    (left : ∀ i, R ≤ (a i+(q : ZMod p)*((seed i).val : ZMod p)).val)
    (right : ∀ i, (a i+(q : ZMod p)*((seed i).val : ZMod p)).val+R < parent i) :
    ∃ s : I → ℕ, (∀ i, (s i : ZMod p)=a i) ∧
      ∀ j : (i : I) → Fin (child i), ∀ i,
        s i+(j i).val*q < parent i ∧
        (a i+(q : ZMod p)*((j i).val : ZMod p)).val = s i+(j i).val*q := by
  choose s original valid using fun i =>
    lift_entire_child_from_interior (a i) (seed i) (fits i) (drift i) (left i) (right i)
  exact ⟨s, original, fun j i => valid i (j i)⟩

end E138Regularity.Higher
