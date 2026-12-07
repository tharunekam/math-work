import MathFleet.W406.FastEndpoint

/-! Conservation laws for the arithmetic transitions in TheBarLab's finite
prime-43 recurrence. A prime above three enters the support once when it is
produced. A following recipe consumes it precisely when it divides the new
prime plus one. These laws do not select prices or cutoffs. -/
open Finset
namespace MathFleet.W406.RegisteredEndpoint
open MathFleet.W406.PredecessorSupport

def token (X : Finset ℕ) (q : ℕ) : ℕ := if q ∈ X then 1 else 0

def produced (q : ℕ) : List ℕ → ℕ
  | [] => 0
  | p :: ps => (if q = p then 1 else 0) + produced q ps

def consumed (q : ℕ) : List ℕ → ℕ
  | [] => 0
  | p :: ps => (if q ∣ p+1 then 1 else 0) + consumed q ps

def twoCharges : List ℕ → ℕ
  | [] => 0
  | p :: ps => twos (p+1) + twoCharges ps

def threeCharges : List ℕ → ℕ
  | [] => 0
  | p :: ps => threes p + threeCharges ps

private theorem token_step {X U : Finset ℕ} {q p : ℕ} (sub : U ⊆ X) (fresh : p ∉ X) :
    token (insert p (X \ U)) q + token U q = token X q + (if q = p then 1 else 0) := by
  by_cases same : q = p
  · subst q
    have unused : p ∉ U := fun h => fresh (sub h)
    simp [token, fresh, unused]
  · by_cases used : q ∈ U
    · have member := sub used
      simp [token, same, used, member]
    · simp [token, same, used]

/-- All resource use in the word is accounted for by the starting support,
the generated primes, and the remaining endpoint support. -/
theorem Run.token_balance {s : Position} {ps : List ℕ} (h : Run s ps)
    {q : ℕ} (prime : q.Prime) (large : 3 < q) :
    token s.support q + consumed q ps = token start.support q + produced q ps := by
  induction h with
  | root => simp [consumed, produced]
  | @step s ps p k j U prefix pPrime above fuel available sub factor ih =>
    have removedSet := removed_eq (fun r hr => prefix.support_factors r (sub hr)) factor
    have consumes : q ∈ U ↔ q ∣ p+1 := by
      rw [← removedSet]
      simp [removed, Nat.mem_primeFactors_of_ne_zero (by omega : p+1 ≠ 0), prime, large]
    have amount : token U q = (if q ∣ p+1 then 1 else 0) := by simp only [token, consumes]
    have fresh : p ∉ s.support := fun member =>
      (Nat.not_lt_of_ge (prefix.support_bound p member)) above
    have transfer := token_step (q := q) sub fresh
    rw [amount] at transfer
    change token (insert p (s.support \ U)) q +
      ((if q ∣ p+1 then 1 else 0) + consumed q ps) =
        token start.support q + ((if q = p then 1 else 0) + produced q ps)
    omega

theorem Run.exponent_budget {s : Position} {ps : List ℕ} (h : Run s ps) :
    s.threes + threeCharges ps = 2 ∧ s.scale = 2^(24 + twoCharges ps) ∧
      s.remaining + ps.length = 46 := by
  induction h with
  | root => exact ⟨rfl, rfl, rfl⟩
  | @step s ps p k j U prefix prime above fuel available sub factor ih =>
    obtain ⟨two, three, _⟩ := scalar_decode (available.trans prefix.threes_le_two)
      (fun r hr => prefix.support_factors r (sub hr)) factor
    obtain ⟨budget, scale, length⟩ := ih
    constructor
    · change s.threes-j + (threes p + threeCharges ps) = 2
      rw [three]
      omega
    constructor
    · change s.scale * 2^k = 2^(24 + (twos (p+1) + twoCharges ps))
      rw [scale, ← pow_add, two]
      congr 1
      omega
    · change s.remaining-1 + (ps.length+1) = 46
      omega

#print axioms Run.token_balance
#print axioms Run.exponent_budget
end MathFleet.W406.RegisteredEndpoint
