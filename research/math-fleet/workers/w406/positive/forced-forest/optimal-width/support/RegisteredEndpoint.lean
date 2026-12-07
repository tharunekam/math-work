import MathFleet.W406.PredecessorCoordinates
import MathFleet.W406.RegisteredTrace
import MathFleet.W406.OddEulerProduct

/-! Endpoint reconstruction for TheBarLab's finite prime-43 recurrence.
The original search and certificates are due to W43, W36 and W114. A
run records the arithmetic part of their transitions. Price and horizon
conditions only restrict which of these transitions can be taken. -/
open Finset
namespace MathFleet.W406.RegisteredEndpoint
open MathFleet.W406.PredecessorSupport
open MathFleet.W406.TraceRatio

structure Position where
  remaining : ℕ
  floor : ℕ
  threes : ℕ
  scale : ℕ
  support : Finset ℕ

def start : Position := ⟨46, 43, 2, 2^24, {13,19,31,43}⟩

def next (s : Position) (p k j : ℕ) (U : Finset ℕ) : Position :=
  ⟨s.remaining-1, p, s.threes-j, s.scale*2^k, insert p (s.support \ U)⟩

/-- Histories are written newest prime first, as in the original trace. -/
def evaluate : List ℕ → Position
  | [] => start
  | p :: ps => next (evaluate ps) p ((p+1).factorization 2)
      ((p+1).factorization 3) (removed p)

inductive Run : Position → List ℕ → Prop
  | root : Run start []
  | step {s : Position} {ps : List ℕ} {p k j : ℕ} {U : Finset ℕ}
      (prefix : Run s ps) (prime : p.Prime) (above : s.floor < p)
      (fuel : 0 < s.remaining) (available : j ≤ s.threes) (sub : U ⊆ s.support)
      (factor : 2^k * 3^j * (∏ r ∈ U, r) = p+1) :
      Run (next s p k j U) (p :: ps)

private structure Good (s : Position) (ps : List ℕ) : Prop where
  floor_bound : 43 ≤ s.floor
  factors : ∀ r ∈ s.support, r.Prime ∧ 3 < r
  bounded : ∀ r ∈ s.support, r ≤ s.floor
  past_bound : ∀ r ∈ ps, r ≤ s.floor
  word : OddPrimes ps

private theorem Run.good {s : Position} {ps : List ℕ} (h : Run s ps) : Good s ps := by
  induction h with
  | root =>
    constructor
    · decide
    · intro r hr
      change r ∈ ({13,19,31,43} : Finset ℕ) at hr
      simp only [Finset.mem_insert, Finset.mem_singleton] at hr
      rcases hr with rfl | rfl | rfl | rfl <;> decide
    · intro r hr
      change r ∈ ({13,19,31,43} : Finset ℕ) at hr
      simp only [Finset.mem_insert, Finset.mem_singleton] at hr
      rcases hr with rfl | rfl | rfl | rfl <;> decide
    · simp
    · exact .nil
  | @step s ps p k j U prefix prime above fuel available sub factor ih =>
    have large : 43 < p := lt_of_le_of_lt ih.floor_bound above
    have odd : p % 2 = 1 := by
      by_contra neq
      have dv : 2 ∣ p := Nat.dvd_of_mod_eq_zero (by omega)
      have eq := (Nat.prime_dvd_prime_iff_eq Nat.prime_two prime).mp dv
      omega
    constructor
    · exact large.le
    · intro r hr
      rcases Finset.mem_insert.mp hr with rfl | previous
      · exact ⟨prime, by omega⟩
      · exact ih.factors r (Finset.mem_sdiff.mp previous).1
    · intro r hr
      rcases Finset.mem_insert.mp hr with rfl | previous
      · exact le_rfl
      · exact (ih.bounded r (Finset.mem_sdiff.mp previous).1).trans above.le
    · intro r hr
      rcases List.mem_cons.mp hr with rfl | previous
      · exact le_rfl
      · exact (ih.past_bound r previous).trans above.le
    · exact .cons prime odd (fun r hr => lt_of_le_of_lt (ih.past_bound r hr) above) ih.word

theorem Run.evaluates {s : Position} {ps : List ℕ} (h : Run s ps) : evaluate ps = s := by
  induction h with
  | root => rfl
  | @step s ps p k j U prefix prime above fuel available sub factor ih =>
    have large : ∀ r ∈ U, r.Prime ∧ 3 < r := fun r hr => prefix.good.factors r (sub hr)
    obtain ⟨two, three⟩ := recover_powers large factor
    have rem := removed_eq large factor
    simp only [evaluate, ih, two, three, rem]

theorem Run.registered {s : Position} {ps : List ℕ} (h : Run s ps) :
    Registered s.threes s.scale s.support ps := by
  induction h with
  | root => exact registered_root
  | @step s ps p k j U prefix prime above fuel available sub factor ih =>
    apply registered_step ih prime.pos available sub _ factor
    intro member
    have lower := prefix.good.bounded p (Finset.mem_sdiff.mp member).1
    omega

private theorem Run.weight_pos {s : Position} {ps : List ℕ} (h : Run s ps) :
    0 < twiceK s.threes s.support := by
  have nz : (∏ r ∈ s.support, r) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun r hr => (h.good.factors r hr).1.ne_zero)
  exact Nat.mul_pos (by decide : 0 < 2)
    (Nat.mul_pos (Nat.pos_of_ne_zero (pow_ne_zero _ (by decide : (3 : ℕ) ≠ 0)))
      (Nat.pos_of_ne_zero nz))

/-- Equal endpoint ratios force identical remaining levels, floors,
powers of three, scales and full supports, independent of pricing. -/
theorem equal_ratio_iff {s t : Position} {ps qs : List ℕ}
    (left : Run s ps) (right : Run t qs) :
    s.scale * twiceK t.threes t.support = t.scale * twiceK s.threes s.support ↔
      ps = qs ∧ s = t := by
  constructor
  · intro equal
    have words := Trace.equal_ratio_history left.registered right.registered
      (by decide : 0 < (2:ℕ)^24) left.weight_pos right.weight_pos
      left.good.word right.good.word equal
    exact ⟨words, left.evaluates.symm.trans ((congrArg evaluate words).trans right.evaluates)⟩
  · rintro ⟨_, rfl⟩
    rfl

theorem Run.support_factors {s : Position} {ps : List ℕ} (h : Run s ps) :
    ∀ r ∈ s.support, r.Prime ∧ 3 < r := h.good.factors

theorem Run.support_bound {s : Position} {ps : List ℕ} (h : Run s ps) :
    ∀ r ∈ s.support, r ≤ s.floor := h.good.bounded

theorem Run.threes_le_two {s : Position} {ps : List ℕ} (h : Run s ps) : s.threes ≤ 2 := by
  induction h with
  | root => decide
  | step prefix prime above fuel available sub factor ih =>
    exact (Nat.sub_le _ _).trans ih

#print axioms Run.support_factors
#print axioms Run.support_bound
#print axioms Run.threes_le_two
#print axioms Run.evaluates
#print axioms Run.registered
#print axioms equal_ratio_iff
end MathFleet.W406.RegisteredEndpoint
