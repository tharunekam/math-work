prelude
import CoverPeriodicity

namespace A154258.SparseOrbit

/-- Both circular distances between two residues in an everywhere-hit
window are bounded by its length. This includes coincident residues. -/
theorem pair_spacings {d a b G : Nat} (ha : a < d) (hb : b < d) (hab : a ≤ b)
    (hit : ∀ s, ∃ i < G, (s+i)%d = a ∨ (s+i)%d = b) :
    b ≤ a+G ∧ d+a ≤ b+G := by
  constructor
  · apply Classical.byContradiction
    intro bad
    obtain ⟨i, hi, hh⟩ := hit (a+1)
    have short : a+1+i < d := by omega
    rw [Nat.mod_eq_of_lt short] at hh
    omega
  · apply Classical.byContradiction
    intro bad
    obtain ⟨i, hi, hh⟩ := hit (b+1)
    by_cases short : b+1+i < d
    · rw [Nat.mod_eq_of_lt short] at hh
      omega
    · have wrap : b+1+i = (b+1+i-d)+d := by omega
      have rem : b+1+i-d < d := by omega
      have reduce : (b+1+i)%d = b+1+i-d := by
        calc
          (b+1+i)%d = ((b+1+i-d)+d)%d := congrArg (fun x => x%d) wrap
          _ = (b+1+i-d)%d := Nat.add_mod_right _ _
          _ = b+1+i-d := Nat.mod_eq_of_lt rem
      rw [reduce] at hh
      omega

theorem pair_period_le_twice (p : ClassPair) (G : Nat)
    (hit : ∀ s, ∃ i < G, p.hits (s+i)) : p.period ≤ 2*G := by
  let a := p.first % p.period
  let b := p.second % p.period
  have ha : a < p.period := Nat.mod_lt _ p.positive
  have hb : b < p.period := Nat.mod_lt _ p.positive
  by_cases hab : a ≤ b
  · have ⟨_, _⟩ := pair_spacings ha hb hab hit
    omega
  · have rev (s : Nat) : ∃ i < G, (s+i)%p.period = b ∨ (s+i)%p.period = a := by
      obtain ⟨i, hi, hh⟩ := hit s
      exact ⟨i, hi, Or.symm hh⟩
    have ⟨_, _⟩ := pair_spacings hb ha (by omega) rev
    omega

/-- A private index for a distinguished representative survives the removal
of that representative. If its peers satisfy the finite window test, the
distinguished period has the sharp bound 2*3^k, where k counts its peers. -/
theorem private_period_bound (p : ClassPair) (peers : List ClassPair)
    (privateIndex : Nat) (privateHere : ¬hitsAny peers privateIndex)
    (covers : ∀ n, p.hits n ∨ hitsAny peers n)
    (window : ∀ start, (∀ i < 3^peers.length, hitsAny peers (start+i)) →
      ∀ n, hitsAny peers n) : p.period ≤ 2 * 3^peers.length := by
  apply pair_period_le_twice
  intro start
  apply Classical.byContradiction
  intro without
  apply privateHere
  apply window start
  intro i hi
  exact (covers (start+i)).resolve_left (fun h => without ⟨i, hi, h⟩)

#print axioms pair_spacings
#print axioms private_period_bound

end A154258.SparseOrbit
