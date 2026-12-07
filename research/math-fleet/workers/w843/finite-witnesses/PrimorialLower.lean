import FormalConjectures.ErdosProblems.«687»

namespace Fleet687.PrimorialLower

set_option maxRecDepth 100000

def rowOK (q width left period : ℕ) (divisors : Array ℕ) : Bool :=
  divisors.size == width &&
  (List.range width).all (fun i =>
    let p := divisors[i]!
    decide (p ≤ q ∧ p.Prime ∧ p ∣ period ∧ p ∣ left + i + 1 ∧
      (i + 1) % p = (p - left % p) % p))

theorem row_spec {q width left period : ℕ} {divisors : Array ℕ}
    (valid : rowOK q width left period divisors = true) (i : ℕ) (hi : i < width) :
    let p := divisors[i]!
    p ≤ q ∧ p.Prime ∧ p ∣ period ∧ p ∣ left + i + 1 ∧
      (i + 1) % p = (p - left % p) % p := by
  have rows := (Bool.and_eq_true.mp valid).2
  exact of_decide_eq_true (List.all_eq_true.mp rows i (List.mem_range.mpr hi))

theorem lower_of_row {q width left period x : ℕ} {divisors : Array ℕ}
    (valid : rowOK q width left period divisors = true) (cutoff : q ≤ x) :
    width ≤ Erdos687.Y x := by
  have covered : Green46.IsCoveredByResidues x width := by
    refine ⟨fun p => p - left % p, ?_⟩
    intro m hm
    obtain ⟨lo, hi⟩ := Finset.mem_Icc.mp hm
    have small : m - 1 < width := by omega
    have eqn : m - 1 + 1 = m := by omega
    obtain ⟨limit, prime, _, _, hit⟩ := row_spec valid (m-1) small
    rw [eqn] at hit
    exact ⟨divisors[m-1]!, limit.trans cutoff, prime, hit⟩
  change width ≤ sSup {n : ℕ | Green46.IsCoveredByResidues x n}
  have bounded : BddAbove {n : ℕ | Green46.IsCoveredByResidues x n} :=
    ⟨primorial x, fun _ hn => (Erdos687.lt_primorial_of_isCoveredByResidues hn).le⟩
  exact le_csSup bounded covered

theorem interior_nonunits {q width left period : ℕ} {divisors : Array ℕ}
    (valid : rowOK q width left period divisors = true) :
    ∀ n : ℕ, left < n → n < left + width + 1 → ¬ n.Coprime period := by
  intro n lower upper coprime
  let i := n - left - 1
  have small : i < width := by dsimp [i]; omega
  have eqn : left + i + 1 = n := by dsimp [i]; omega
  obtain ⟨_, prime, divides_period, divides_site, _⟩ := row_spec valid i small
  rw [eqn] at divides_site
  apply prime.not_dvd_one
  change Nat.gcd n period = 1 at coprime
  rw [← coprime]
  exact Nat.dvd_gcd divides_site divides_period

#print axioms row_spec
#print axioms lower_of_row
#print axioms interior_nonunits

end Fleet687.PrimorialLower
