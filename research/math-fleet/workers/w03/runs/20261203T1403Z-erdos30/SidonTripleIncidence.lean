import FormalConjecturesForMathlib.Combinatorics.Basic

/-!
Exact incidence identities for a Sidon set of natural numbers.

This is a research component for Erdős problem 30. It does not assert the
conjecture or an asymptotic improvement. The Sidon predicate is imported from
the pinned Formal Conjectures source without modification.
-/

namespace MathFleet.SidonTripleIncidence

def Triple (A : Set ℕ) (u v : ℕ) : Prop :=
  ∃ a : ℕ, a ∈ A ∧ a + u ∈ A ∧ a + u + v ∈ A

def Quadruple (A : Set ℕ) (u v w : ℕ) : Prop :=
  ∃ a : ℕ, a ∈ A ∧ a + u ∈ A ∧ a + u + v ∈ A ∧
    a + u + v + w ∈ A

theorem equal_start_of_equal_positive_difference {A : Set ℕ}
    (hA : IsSidon A) {x y d : ℕ} (hd : 0 < d)
    (hx : x ∈ A) (hxd : x + d ∈ A)
    (hy : y ∈ A) (hyd : y + d ∈ A) : x = y := by
  rcases hA x hx y hy (y + d) hyd (x + d) hxd
    (by simp only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]) with h | h
  · exact h.1
  · exact (ne_of_lt (Nat.lt_add_of_pos_right hd) h.1).elim

theorem left_gluing {A : Set ℕ} (hA : IsSidon A)
    {u v w : ℕ} (huv : 0 < u + v) :
    (Triple A u v ∧ Triple A (u + v) w) ↔ Quadruple A u v w := by
  constructor
  · rintro ⟨⟨a, ha, hau, hauv⟩, ⟨b, hb, hbuv, hbuvw⟩⟩
    have hab : a = b := equal_start_of_equal_positive_difference hA huv
      ha (by simpa [Nat.add_assoc] using hauv) hb hbuv
    subst b
    exact ⟨a, ha, hau, hauv, by simpa [Nat.add_assoc] using hbuvw⟩
  · rintro ⟨a, ha, hau, hauv, hauvw⟩
    exact ⟨⟨a, ha, hau, hauv⟩,
      ⟨a, ha, by simpa [Nat.add_assoc] using hauv,
        by simpa [Nat.add_assoc] using hauvw⟩⟩

theorem right_gluing {A : Set ℕ} (hA : IsSidon A)
    {u v w : ℕ} (hvw : 0 < v + w) :
    (Triple A u (v + w) ∧ Triple A v w) ↔ Quadruple A u v w := by
  constructor
  · rintro ⟨⟨a, ha, hau, hauvw⟩, ⟨b, hb, hbv, hbvw⟩⟩
    have hab : a + u = b := equal_start_of_equal_positive_difference hA hvw
      hau hauvw hb (by simpa [Nat.add_assoc] using hbvw)
    subst b
    exact ⟨a, ha, hau, hbv, hbvw⟩
  · rintro ⟨a, ha, hau, hauv, hauvw⟩
    exact ⟨⟨a, ha, hau, by simpa [Nat.add_assoc] using hauvw⟩,
      ⟨a + u, hau, hauv, hauvw⟩⟩

theorem triple_associativity {A : Set ℕ} (hA : IsSidon A)
    {u v w : ℕ} (huv : 0 < u + v) (hvw : 0 < v + w) :
    (Triple A u v ∧ Triple A (u + v) w) ↔
      (Triple A u (v + w) ∧ Triple A v w) :=
  (left_gluing hA huv).trans (right_gluing hA hvw).symm

theorem triple_start_unique {A : Set ℕ} (hA : IsSidon A)
    {u v a b : ℕ} (huv : 0 < u + v)
    (ha : a ∈ A) (hauv : a + u + v ∈ A)
    (hb : b ∈ A) (hbuv : b + u + v ∈ A) : a = b :=
  equal_start_of_equal_positive_difference hA huv ha
    (by simpa [Nat.add_assoc] using hauv) hb
    (by simpa [Nat.add_assoc] using hbuv)

end MathFleet.SidonTripleIncidence
