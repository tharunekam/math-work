prelude
import Init.Data.List.Pairwise
import Init.RCases
import Init.Data.List.Lemmas

/-! Repair an interval after deleting any collection of original rows, using a
single reserve assignment that works for every subsequent coloring of deleted
rows. Lists make the finite cardinality step independent of choice of ordering. -/
namespace WheelErasedRows

def Hit (a : Nat → Nat) (P : Nat → Prop) (n : Nat) : Prop :=
  ∃ p, P p ∧ n % p = a p % p

/-- An ordered stock of distinct fresh keys can record every listed loss. -/
theorem reserve_assignment (a : Nat → Nat) (xs ps : List Nat) (distinct : ps.Nodup)
    (budget : xs.length ≤ ps.length) :
    ∃ b : Nat → Nat, (∀ p, p ∉ ps → b p = a p) ∧
      ∀ x ∈ xs, ∃ p ∈ ps, b p = x := by
  induction xs generalizing ps with
  | nil => exact ⟨a, fun _ _ => rfl, by simp⟩
  | cons x xs ih =>
    cases ps with
    | nil => simp at budget
    | cons p ps =>
      obtain ⟨absent, nodup⟩ := List.nodup_cons.mp distinct
      have enough : xs.length ≤ ps.length := Nat.le_of_succ_le_succ budget
      obtain ⟨b, keep, recorded⟩ := ih ps nodup enough
      refine ⟨fun q => if q = p then x else b q, ?_, ?_⟩
      · intro q outside
        have ne : q ≠ p := fun eq => outside (List.mem_cons.mpr (Or.inl eq))
        have tail : q ∉ ps := fun h => outside (List.mem_cons.mpr (Or.inr h))
        simpa only [if_neg ne] using keep q tail
      · intro y member
        rcases List.mem_cons.mp member with eq | tail
        · exact ⟨p, List.mem_cons.mpr (Or.inl rfl), by simpa using eq.symm⟩
        · obtain ⟨q, hq, val⟩ := recorded y tail
          have ne : q ≠ p := fun e => absent (e ▸ hq)
          exact ⟨q, List.mem_cons.mpr (Or.inr hq), by simpa only [if_neg ne] using val⟩

/-- All lost sites are repairable by the same reserve assignment, independently
of every later choice outside the kept rows and the repair reservoir. -/
theorem uniform_repair (a : Nat → Nat) (I K : Nat → Prop) (losses reserve : List Nat)
    (distinct : reserve.Nodup) (budget : losses.length ≤ reserve.length)
    (fresh : ∀ p ∈ reserve, ¬K p) (covers : ∀ n, I n → Hit a K n ∨ n ∈ losses) :
    ∃ b : Nat → Nat, (∀ p, K p → b p = a p) ∧
      ∀ c : Nat → Nat, (∀ p, K p ∨ p ∈ reserve → c p = b p) →
        ∀ n, I n → Hit c (fun p => K p ∨ p ∈ reserve) n := by
  obtain ⟨b, outside, recorded⟩ := reserve_assignment a losses reserve distinct budget
  have kept : ∀ p, K p → b p = a p := fun p h => outside p (fun hp => fresh p hp h)
  refine ⟨b, kept, ?_⟩
  intro c same n inside
  rcases covers n inside with ⟨p, hp, hit⟩ | lost
  · exact ⟨p, Or.inl hp, by rw [same p (Or.inl hp), kept p hp]; exact hit⟩
  · obtain ⟨p, hp, val⟩ := recorded n lost
    exact ⟨p, Or.inr hp, by rw [same p (Or.inr hp), val]⟩

#print axioms reserve_assignment
#print axioms uniform_repair
end WheelErasedRows
