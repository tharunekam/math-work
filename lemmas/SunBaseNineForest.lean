import lemmas.SunBaseNineSuccessor
import lemmas.SunBaseNineDisjoint
import lemmas.SunBaseNineSourcePrimes

/-! The prime chains attached to the 44 rows of the base-nine covering.
The construction uses only 43 dynamical chains, since the row at 11 can
be handled by its stationary congruence. Separation holds for all 44. -/
namespace SunBaseNineForest

open SunBaseNineCover PrimitiveSelector SunBaseNine

private theorem source_lower : ∀ r ∈ rows, 7 ≤ r.prime := by decide

private theorem row_of_prime : ∀ r ∈ rows, ∀ s ∈ rows, r.prime = s.prime → r = s := by
  decide

def seed (r : Row) (hr : r ∈ rows) : Seed :=
  ⟨r.prime, SunBaseNinePratt.source_prime_by_divisors hr,
    (source_data r hr).2.2.2.2.1⟩

noncomputable def vertex (r : Row) (hr : r ∈ rows) (i : Nat) : Nat :=
  (chain (seed r hr) i).val

theorem root_vertex (r : Row) (hr : r ∈ rows) : vertex r hr 0 = r.prime := rfl

theorem edge_at (r : Row) (hr : r ∈ rows) (i : Nat) :
    Edge (vertex r hr i) (vertex r hr (i+1)) := chain_edge (seed r hr) i

theorem vertex_prime (r : Row) (hr : r ∈ rows) (i : Nat) :
    PrimeByDivisors (vertex r hr i) := (chain (seed r hr) i).property.1

private theorem vertex_lower (r : Row) (hr : r ∈ rows) (i : Nat) :
    7 ≤ vertex r hr i :=
  Nat.le_trans (source_lower r hr) (seed_le (seed r hr) i)

/-- No depth of one listed row meets any depth of a different listed row. -/
theorem distinct_rows (r s : Row) (hr : r ∈ rows) (hs : s ∈ rows) (ne : r ≠ s)
    (i j : Nat) : vertex r hr i ≠ vertex s hs j := by
  apply SunBaseNineDisjoint.chains_disjoint r s hr hs (fun h => ne (row_of_prime r hr s hs h))
    (vertex r hr) (vertex s hs) rfl rfl (vertex_prime r hr) (vertex_prime s hs)
    (vertex_lower r hr) (vertex_lower s hs)
    (fun k => (edge_at r hr k).order) (fun k => (edge_at s hs k).order)

/-- None of the 35 finite-offset primes can occur at any depth of any listed row. -/
theorem avoids_blockers (r : Row) (hr : r ∈ rows) (i : Nat) :
    vertex r hr i ∉ SunBaseNineDisjoint.blockers :=
  SunBaseNineDisjoint.chain_avoids_blockers r hr (vertex r hr) rfl
    (fun k => (edge_at r hr k).plus) i

theorem vertex_strict (r : Row) (hr : r ∈ rows) {i j : Nat} (lt : i < j) :
    vertex r hr i < vertex r hr j := by
  induction j with
  | zero => omega
  | succ j ih =>
    have step := chain_increases (seed r hr) j
    change vertex r hr j < vertex r hr (j+1) at step
    by_cases eq : i = j
    · simpa [eq] using step
    · exact Nat.lt_trans (ih (by omega)) step

/-- Each row has a different prime at every depth. -/
theorem depth_injective (r : Row) (hr : r ∈ rows) {i j : Nat}
    (eq : vertex r hr i = vertex r hr j) : i = j := by
  by_cases less : i < j
  · exact False.elim ((Nat.ne_of_lt (vertex_strict r hr less)) eq)
  by_cases greater : j < i
  · exact False.elim ((Nat.ne_of_lt (vertex_strict r hr greater)) eq.symm)
  omega

/-- A vertex value determines both its source row and its depth. -/
theorem vertex_injective (r s : Row) (hr : r ∈ rows) (hs : s ∈ rows) {i j : Nat}
    (eq : vertex r hr i = vertex s hs j) : r = s ∧ i = j := by
  by_cases same : r = s
  · subst s
    exact ⟨rfl, depth_injective r hr eq⟩
  · exact False.elim (distinct_rows r s hr hs same i j eq)

/-- Arbitrary powers of two vertices at different row-depth pairs are coprime. -/
theorem coprime_powers (r s : Row) (hr : r ∈ rows) (hs : s ∈ rows) (i j a b : Nat)
    (different : (r,i) ≠ (s,j)) :
    (vertex r hr i ^ a).Coprime (vertex s hs j ^ b) := by
  apply Nat.Coprime.pow
  let p := vertex r hr i
  let q := vertex s hs j
  have hp := vertex_prime r hr i
  have hq := vertex_prime s hs j
  have distinct : p ≠ q := by
    intro h
    obtain ⟨rfl,rfl⟩ := vertex_injective r s hr hs h
    exact different rfl
  rcases hp.2 (p.gcd q) (Nat.gcd_dvd_left p q) with one | full
  · exact one
  · have dp : p ∣ q := by
      have d := Nat.gcd_dvd_right p q
      rwa [full] at d
    rcases hq.2 p dp with unit | eq
    · have large : 1 < p := hp.1
      omega
    · exact False.elim (distinct eq)

#print axioms distinct_rows
#print axioms avoids_blockers
#print axioms depth_injective
#print axioms vertex_injective
#print axioms coprime_powers

/-- Starting period multiplied by all vertices at strictly earlier depths. -/
noncomputable def exponentModulus (r : Row) (hr : r ∈ rows) : Nat → Nat
  | 0 => r.period
  | i+1 => exponentModulus r hr i * vertex r hr i

theorem exponentModulus_pos (r : Row) (hr : r ∈ rows) (i : Nat) :
    0 < exponentModulus r hr i := by
  induction i with
  | zero => exact (source_data r hr).1
  | succ i ih => exact Nat.mul_pos ih (Nat.zero_lt_of_lt (vertex_prime r hr i).1)

theorem period_divides (r : Row) (hr : r ∈ rows) (i : Nat) :
    r.period ∣ exponentModulus r hr i := by
  induction i with
  | zero => exact Nat.dvd_refl _
  | succ i ih => exact Nat.dvd_trans ih (Nat.dvd_mul_right _ _)

theorem predecessor_divides (r : Row) (hr : r ∈ rows) (i : Nat) :
    vertex r hr i ∣ exponentModulus r hr (i+1) := Nat.dvd_mul_left _ _

private theorem period_below_source : ∀ r ∈ rows, r.period < r.prime := by decide

/-- A vertex is coprime to every modulus through its own depth. -/
theorem coprime_prefix (r : Row) (hr : r ∈ rows) (i j : Nat) (le : j ≤ i) :
    (vertex r hr i).Coprime (exponentModulus r hr j) := by
  let p := vertex r hr i
  have hp := vertex_prime r hr i
  induction j with
  | zero =>
    change p.Coprime r.period
    have small : r.period < p :=
      Nat.lt_of_lt_of_le (period_below_source r hr) (seed_le (seed r hr) i)
    rcases hp.2 (p.gcd r.period) (Nat.gcd_dvd_left p r.period) with one | full
    · exact one
    · have bound := Nat.le_of_dvd (source_data r hr).1 (Nat.gcd_dvd_right p r.period)
      omega
  | succ j ih =>
    apply Nat.coprime_mul_iff_right.mpr
    refine ⟨ih (by omega), ?_⟩
    have distinct : (r,i) ≠ (r,j) := by
      intro h
      have eq : i = j := congrArg Prod.snd h
      omega
    simpa only [Nat.pow_one] using coprime_powers r r hr hr i j 1 1 distinct

theorem current_coprime (r : Row) (hr : r ∈ rows) (i : Nat) :
    (vertex r hr i).Coprime (exponentModulus r hr i) := coprime_prefix r hr i i (Nat.le_refl i)

#print axioms exponentModulus_pos
#print axioms period_divides
#print axioms predecessor_divides
#print axioms current_coprime

end SunBaseNineForest
