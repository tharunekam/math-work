import ExtensionClosure

namespace Erdos142Interval90.ExtensionClosure
open FourTermInterval FourTermInterval.Extrema Erdos142Interval90.CatalogueCNF

structure Entry where
  base : Nat
  upper : Nat
  packed : Nat

abbrev Shape (u : Nat) : Prop :=
  count u.testBit 0 45 ≤ 23 ∨ (count u.testBit 0 45 = 24 ∧
    (mask u.testBit 0 45 = 31804531573431 ∨ mask u.testBit 0 45 = 32608170874599))

def approved (e : Entry) : Bool := verifies e.base e.upper e.packed && decide (Shape e.upper)

def Family (words : List Nat) : Prop :=
  ∀ {s : Nat → Bool}, Free s 45 → ∀ {m}, m ∈ words → Contains s 45 m → maximal24 s

theorem check_family {rows : List Entry} (ok : rows.all approved = true) :
    Family (rows.map Entry.base) := by
  intro s free m member contains
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp member
  have checked := List.all_eq_true.mp ok e he
  change (verifies e.base e.upper e.packed && decide (Shape e.upper)) = true at checked
  obtain ⟨cert,which⟩ := Bool.and_eq_true_iff.mp checked
  exact class_of_upper free contains cert (of_decide_eq_true which)

theorem combine {a b : List Nat} (left : Family a) (right : Family b) : Family (a++b) := by
  intro s f m h inside
  rcases List.mem_append.mp h with ha | hb
  · exact left f ha inside
  · exact right f hb inside

theorem classify {words : List Nat} (family : Family words)
    (cover : ∀ {s : Nat → Bool}, Free s 45 → 23 ≤ count s 0 45 → ∃ m ∈ words, Contains s 45 m)
    {s : Nat → Bool} (free : Free s 45) : maximal24 s := by
  by_cases low : count s 0 45 ≤ 23
  · exact Or.inl low
  · obtain ⟨m,hm,inside⟩ := cover free (by omega)
    exact family free hm inside

#print axioms check_family
#print axioms classify
end Erdos142Interval90.ExtensionClosure
