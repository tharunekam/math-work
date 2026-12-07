import PublishedLower
import QuadraticResidual

/-! # Adding primes to a primorial covering problem

Translate any cover by one site when necessary so that its residue for 2 is odd.
Each further prime then covers the even one of the next two sites. This is the
elementary two-site extension behind the constructive bounds in Alben Weeks,
*Computing Jacobsthal's Function on Primorials*, Hexagon 2610.00660v1, Proposition on monotonicity in the prime index.
The statements use the canonical covering length at every integer cutoff. -/

namespace Fleet687.PrimeExtension

private def OddCover (x length : ℕ) : Prop :=
  ∃ a : ℕ → ℕ, a 2 % 2 = 1 ∧
    ∀ n ∈ Finset.Icc 1 length, ∃ p ≤ x, p.Prime ∧ n ≡ a p [MOD p]

private theorem normalize {x length : ℕ} (hx : 2 ≤ x)
    (covered : Green46.IsCoveredByResidues x length) : OddCover x length := by
  obtain ⟨a, cover⟩ := covered
  by_cases odd : a 2 % 2 = 1
  · exact ⟨a, odd, cover⟩
  have shifted : (a 2 + 1) % 2 = 1 := by omega
  refine ⟨fun p => a p + 1, shifted, fun n hn => ?_⟩
  obtain ⟨lo, hi⟩ := Finset.mem_Icc.mp hn
  by_cases first : n = 1
  · subst n
    exact ⟨2, hx, Nat.prime_two, shifted.symm⟩
  · obtain ⟨p, bound, prime, hit⟩ := cover (n - 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    have position : n - 1 + 1 = n := by omega
    exact ⟨p, bound, prime, by simpa only [position] using (Nat.ModEq.add_right 1 hit)⟩

/-- One fresh prime suffices to extend an arbitrary cover by two places. -/
theorem extend_by_prime {x q length : ℕ} (hx : 2 ≤ x) (hq : x < q) (prime : q.Prime)
    (covered : Green46.IsCoveredByResidues x length) :
    Green46.IsCoveredByResidues q (length + 2) := by
  obtain ⟨a, odd, cover⟩ := normalize hx covered
  let extra := if (length + 1) % 2 = 0 then length + 1 else length + 2
  let b := fun p : ℕ => if p = q then extra else a p
  refine ⟨b, fun n hn => ?_⟩
  obtain ⟨lo, hi⟩ := Finset.mem_Icc.mp hn
  by_cases old : n ≤ length
  · obtain ⟨p, bound, primeP, hit⟩ := cover n (Finset.mem_Icc.mpr ⟨lo, old⟩)
    have different : p ≠ q := by omega
    exact ⟨p, bound.trans hq.le, primeP, by simpa only [b, if_neg different] using hit⟩
  · by_cases parity : n % 2 = 1
    · have different : 2 ≠ q := by omega
      refine ⟨2, hx.trans hq.le, Nat.prime_two, ?_⟩
      simpa only [b, if_neg different] using (show n ≡ a 2 [MOD 2] from parity.trans odd.symm)
    · have position : n = extra := by dsimp only [extra]; split <;> omega
      refine ⟨q, le_rfl, prime, ?_⟩
      simpa only [b, if_pos rfl, position] using Nat.ModEq.refl (n := q) extra

/-- The maximum covered length at every cutoff at least two is odd. -/
theorem Y_mod_two {x : ℕ} (hx : 2 ≤ x) : Erdos687.Y x % 2 = 1 := by
  by_contra even
  obtain ⟨a, odd, cover⟩ := normalize hx (Quadratic.attained x)
  have longer : Green46.IsCoveredByResidues x (Erdos687.Y x + 1) := by
    refine ⟨a, fun n hn => ?_⟩
    obtain ⟨lo, hi⟩ := Finset.mem_Icc.mp hn
    by_cases old : n ≤ Erdos687.Y x
    · exact cover n (Finset.mem_Icc.mpr ⟨lo, old⟩)
    · refine ⟨2, hx, Nat.prime_two, ?_⟩
      change n % 2 = a 2 % 2
      omega
  have lower : Erdos687.Y x + 1 ≤ Erdos687.Y x := PublishedLower.lower_of_cover le_rfl longer
  omega

theorem prime_jump {x q : ℕ} (hx : 2 ≤ x) (hq : x < q) (prime : q.Prime) :
    Erdos687.Y x + 2 ≤ Erdos687.Y q :=
  PublishedLower.lower_of_cover le_rfl (extend_by_prime hx hq prime (Quadratic.attained x))

private theorem all_steps (x d : ℕ) (hx : 2 ≤ x) :
    Erdos687.Y x + 2 * ((Finset.Ioc x (x + d)).filter Nat.Prime).card ≤ Erdos687.Y (x + d) := by
  induction d with
  | zero => simp
  | succ d ih =>
    have interval : Finset.Ioc x (x + (d + 1)) = insert (x + d + 1) (Finset.Ioc x (x + d)) := by
      ext n
      simp only [Finset.mem_Ioc, Finset.mem_insert]
      omega
    have absent : x + d + 1 ∉ (Finset.Ioc x (x + d)).filter Nat.Prime := by
      intro member
      have bound := (Finset.mem_Ioc.mp (Finset.mem_filter.mp member).1).2
      omega
    rw [interval, Finset.filter_insert]
    by_cases prime : (x + d + 1).Prime
    · rw [if_pos prime, Finset.card_insert_of_notMem absent]
      have extra : Erdos687.Y (x+d) + 2 ≤ Erdos687.Y (x+(d+1)) := by
        simpa only [Nat.add_assoc] using
          prime_jump (x := x+d) (q := x+d+1) (by omega) (by omega) prime
      omega
    · rw [if_neg prime]
      have mono : Erdos687.Y (x+d) ≤ Erdos687.Y (x+(d+1)) :=
        PublishedLower.lower_of_cover (by omega) (Quadratic.attained (x+d))
      exact ih.trans mono

/-- Each new prime contributes at least two to the canonical maximal covering length. -/
theorem prime_count_increment {x z : ℕ} (hx : 2 ≤ x) (le : x ≤ z) :
    Erdos687.Y x + 2 * ((Finset.Ioc x z).filter Nat.Prime).card ≤ Erdos687.Y z := by
  have bound := all_steps x (z-x) hx
  have endpoint : x + (z-x) = z := by omega
  simpa only [endpoint] using bound

/-- A single verified finite covering supplies numerical lower bounds for all future primorials. -/
theorem lower_of_finite_cover {x z length : ℕ} (hx : 2 ≤ x) (le : x ≤ z)
    (cover : Green46.IsCoveredByResidues x length) :
    length + 2 * ((Finset.Ioc x z).filter Nat.Prime).card ≤ Erdos687.Y z := by
  have start : length ≤ Erdos687.Y x := PublishedLower.lower_of_cover le_rfl cover
  exact (Nat.add_le_add_right start _).trans (prime_count_increment hx le)

#print axioms extend_by_prime
#print axioms Y_mod_two
#print axioms prime_jump
#print axioms prime_count_increment
#print axioms lower_of_finite_cover

end Fleet687.PrimeExtension
