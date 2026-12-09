import Mathlib.Data.Nat.Fib.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.Group.Even
import Mathlib.Tactic.ByContra

namespace A154258.ExactOffset

abbrev cost (s t : Nat) := Nat.fib s + Nat.fib t ^ 2

def Budget (n cap : Nat) : Prop :=
  ∃ p s t : Nat, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧
    (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ cost s t ≤ cap ∧ p + cost s t = n

private theorem coordinates {s t S T b : Nat} (small : cost s t ≤ b)
    (ordinary : b < Nat.fib S) (square : b < Nat.fib T ^ 2) : s < S ∧ t < T := by
  unfold cost at small
  constructor
  · by_contra! h
    have seen := Nat.fib_mono h
    omega
  · by_contra! h
    have seen := Nat.pow_le_pow_left (Nat.fib_mono h) 2
    omega

def checksRow (n b T i j : Nat) (table : Array Nat) (s t : Nat) : Prop :=
  1 < s → 1 < t →
    ((cost s t < b → (Nat.fib s % 2 = 1 ∨ Nat.fib t % 2 = 1) →
        let d := table[s*T+t]?.getD 0
        let q := n-cost s t
        1 < d ∧ d < q ∧ q % d = 0) ∧
      (cost s t = b → s=i ∧ t=j))

instance (n b T i j : Nat) (table : Array Nat) (s t : Nat) :
    Decidable (checksRow n b T i j table s t) := by
  unfold checksRow
  infer_instance

theorem lower_bound {n b S T i j p s t : Nat} {table : Array Nat}
    (ordinary : b < Nat.fib S) (square : b < Nat.fib T ^ 2)
    (rows : ∀ u : Fin S, ∀ v : Fin T, checksRow n b T i j table u.val v.val)
    (prime : p.Prime) (hs : 1<s) (ht : 1<t) (eligible : Odd (Nat.fib s) ∨ Odd (Nat.fib t))
    (sum : p+cost s t=n) : b ≤ cost s t := by
  by_contra! less
  obtain ⟨ds,dt⟩ := coordinates (Nat.le_of_lt less) ordinary square
  have par : Nat.fib s % 2 = 1 ∨ Nat.fib t % 2 = 1 := by
    rcases eligible with ⟨k,h⟩ | ⟨k,h⟩ <;> omega
  have factors := (rows ⟨s,ds⟩ ⟨t,dt⟩ hs ht).1 less par
  let d := table[s*T+t]?.getD 0
  change 1 < d ∧ d < n-cost s t ∧ (n-cost s t) % d = 0 at factors
  rw [show n-cost s t=p by omega] at factors
  exact Nat.not_prime_of_dvd_of_lt (Nat.dvd_of_mod_eq_zero factors.2.2) factors.1 factors.2.1 prime

theorem unique_indices {n b S T i j s t : Nat} {table : Array Nat}
    (ordinary : b < Nat.fib S) (square : b < Nat.fib T ^ 2)
    (rows : ∀ u : Fin S, ∀ v : Fin T, checksRow n b T i j table u.val v.val)
    (hs : 1<s) (ht : 1<t) (exactCost : cost s t=b) : s=i ∧ t=j := by
  obtain ⟨ds,dt⟩ := coordinates (le_of_eq exactCost) ordinary square
  exact (rows ⟨s,ds⟩ ⟨t,dt⟩ hs ht).2 exactCost

theorem prime_from_square_grid {p side : Nat} (large : 2 ≤ p) (pos : 0 < side)
    (extent : Nat.sqrt p < side*side)
    (grid : ∀ i j : Fin side, 2 ≤ side*i.val+j.val → p % (side*i.val+j.val) ≠ 0) :
    p.Prime := by
  apply Nat.prime_def_le_sqrt.mpr
  refine ⟨large, ?_⟩
  intro d low high divides
  have hi : d / side < side := (Nat.div_lt_iff_lt_mul pos).mpr (by omega)
  have hj : d % side < side := Nat.mod_lt _ pos
  have back : side*(d/side)+d%side = d := Nat.div_add_mod d side
  have out := grid ⟨d/side,hi⟩ ⟨d%side,hj⟩
  change 2 ≤ side*(d/side)+d%side → p % (side*(d/side)+d%side) ≠ 0 at out
  rw [back] at out
  exact out low (Nat.mod_eq_zero_of_dvd divides)

#print axioms lower_bound
#print axioms unique_indices
#print axioms prime_from_square_grid
end A154258.ExactOffset
