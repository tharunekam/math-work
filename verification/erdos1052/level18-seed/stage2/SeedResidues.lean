import Init

namespace SeedResidues

def base : Nat := 53^(2^18)
def pure : Nat := (base + 1) / 2
def triple : Nat := base * (base - 1) + 1

private def squareMod (a m : Nat) : Nat → Nat
  | 0 => a % m
  | k + 1 => let x := squareMod a m k; x * x % m

private theorem squareMod_eq (a m k : Nat) : squareMod a m k = a^(2^k) % m := by
  induction k with
  | zero => simp [squareMod]
  | succ k ih =>
    simp only [squareMod, ih, Nat.pow_succ 2 k, Nat.pow_mul, Nat.pow_two]
    exact (Nat.mul_mod _ _ _).symm

private theorem base_mod_134 : base % 134 = 131 := by
  unfold base
  have small : squareMod 53 134 18 = 131 := by decide +kernel
  exact Eq.trans (squareMod_eq 53 134 18).symm small

private theorem base_mod_1747 : base % 1747 = 1193 := by
  unfold base
  have small : squareMod 53 1747 18 = 1193 := by decide +kernel
  exact Eq.trans (squareMod_eq 53 1747 18).symm small

theorem base_pos : 0 < base := by
  have h := base_mod_134
  omega

theorem pure_even : 2 * pure = base + 1 := by
  have h := base_mod_134
  unfold pure
  omega

theorem pure_next : 67 ∣ pure + 1 := by
  have h := base_mod_134
  unfold pure
  omega

theorem triple_next : 1747 ∣ triple + 1 := by
  have h := base_mod_1747
  have pred : (base - 1) % 1747 = 1192 := by omega
  have hp : (base * (base - 1)) % 1747 = 1745 := by
    rw [Nat.mul_mod, h, pred]
  unfold triple
  omega

/-- The ordinary prime divisors of a unitary perfect number satisfy these
three rules. The predicate `eligible` selects its candidate simple odd primes. -/
structure Rules (eligible occurs : Nat → Prop) : Prop where
  next {p r} : eligible p → occurs p → eligible r → r ∣ p + 1 → occurs r
  square {p r} : eligible p → occurs p → eligible r → r^2 ∣ p + 1 → False
  collision {p q r} : eligible p → occurs p → eligible q → occurs q →
    p ≠ q → eligible r → r ∣ p + 1 → r ∣ q + 1 → False

variable {eligible occurs : Nat → Prop} (rules : Rules eligible occurs)

include rules

theorem exclude67 (h67 : eligible 67) (h17 : eligible 17) (h3 : eligible 3) :
    ¬ occurs 67 := by
  intro occurs67
  have occurs17 := rules.next h67 occurs67 h17 (by decide)
  exact rules.square h17 occurs17 h3 (by decide)

theorem exclude1747 (h1747 : eligible 1747) (h19 : eligible 19) (h5 : eligible 5)
    (h23 : eligible 23) (h3 : eligible 3) : ¬ occurs 1747 := by
  intro occurs1747
  have occurs19 := rules.next h1747 occurs1747 h19 (by decide)
  have occurs5 := rules.next h19 occurs19 h5 (by decide)
  have occurs23 := rules.next h1747 occurs1747 h23 (by decide)
  exact rules.collision h5 occurs5 h23 occurs23 (by decide) h3 (by decide) (by decide)

theorem pure_not_ordinary (h67 : eligible 67) (h17 : eligible 17)
    (h3 : eligible 3) (hp : eligible pure) : ¬ occurs pure := by
  intro present
  exact exclude67 rules h67 h17 h3 (rules.next hp present h67 pure_next)

theorem triple_not_ordinary (h1747 : eligible 1747) (h19 : eligible 19)
    (h5 : eligible 5) (h23 : eligible 23) (h3 : eligible 3)
    (ht : eligible triple) : ¬ occurs triple := by
  intro present
  exact exclude1747 rules h1747 h19 h5 h23 h3 (rules.next ht present h1747 triple_next)

omit rules in
/-- A nonsingleton squarefree factorization of an integer greater than one
contains two different factors. -/
theorem two_factors {v : Nat} (hv : 1 < v) (xs : List Nat) (hn : xs.Nodup)
    (prod : xs.prod = v) (proper : ∀ p ∈ xs, p ≠ v) :
    ∃ p ∈ xs, ∃ q ∈ xs, p ≠ q := by
  cases xs with
  | nil => simp at prod; omega
  | cons p rest =>
    cases rest with
    | nil =>
      have eq := proper p (List.mem_cons_self ..)
      simp at prod
      exact False.elim (eq prod)
    | cons q tail =>
      have distinct : p ≠ q := by
        intro eq
        exact (List.nodup_cons.mp hn).1 (eq ▸ List.mem_cons_self ..)
      exact ⟨p, List.mem_cons_self .., q, List.mem_cons_of_mem _ (List.mem_cons_self ..), distinct⟩

end SeedResidues
