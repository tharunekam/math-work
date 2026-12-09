prelude
import Repeated41TailRows
import Init.Data.Nat.Coprime
import Init.Data.List.Lemmas
import Init.Data.List.Nat.Prod
import Init.Data.Nat.Div.Lemmas
import Init.Omega
import Init.RCases
import Init.Classical
import Init.ByCases

/-! Factorization of positive successors with arbitrary simple ordinary anchors.
The two strong-induction arguments adapt the private helpers of
`Force8191TerminalPowers` to the project's existing divisor-prime predicate. -/
namespace Support26407FactorArithmetic
open Repeated41TailRows

private theorem existsPrimeDivisor (m : Nat) (hm : 1 < m) :
    ∃ p, PrimeDivisors p ∧ p ∣ m := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    by_cases hp : PrimeDivisors m
    · exact ⟨m, hp, Nat.dvd_refl m⟩
    · have witness : ∃ d : Nat, d ∣ m ∧ d ≠ 1 ∧ d ≠ m := by
        apply Classical.byContradiction
        intro none
        apply hp
        refine ⟨hm, ?_⟩
        intro d hd
        by_cases one : d = 1
        · exact Or.inl one
        · exact Or.inr (Classical.byContradiction fun different =>
            none ⟨d, hd, one, different⟩)
      obtain ⟨d, hd, hn, hne⟩ := witness
      have hle := Nat.le_of_dvd (by omega : 0 < m) hd
      have hzero : d ≠ 0 := by
        intro h
        subst d
        simp at hd
        omega
      obtain ⟨p, prime, hpd⟩ := ih d (by omega) (by omega)
      exact ⟨p, prime, Nat.dvd_trans hpd hd⟩

/-- Extract every copy of a chosen factor, without assuming primality. -/
private theorem splitPower (q : Nat) (hq : 1 < q) (n : Nat) (hn : 0 < n) :
    ∃ e t : Nat, n = q^e * t ∧ 0 < t ∧ ¬ q ∣ t := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hd : q ∣ n
    · obtain ⟨u, hu⟩ := hd
      have up : 0 < u := by
        apply Classical.byContradiction
        intro h
        have : u = 0 := by omega
        simp [this] at hu
        omega
      have lt : u < n := by
        rw [hu]
        simpa using Nat.mul_lt_mul_of_pos_right hq up
      obtain ⟨e, t, ht, pos, nd⟩ := ih u lt up
      refine ⟨e+1,t,?_,pos,nd⟩
      rw [hu,ht,Nat.pow_succ]
      simp only [Nat.mul_left_comm, Nat.mul_comm]
    · exact ⟨0,n,by simp,hn,hd⟩


/-- Positive integers whose only possible prime divisors are 2 and 41. -/
theorem pure (n : Nat) (pos : 0 < n)
    (support : ∀ q, PrimeDivisors q → q ∣ n → q = 2 ∨ q = 41) :
    ∃ a b : Nat, n = 2^a * 41^b := by
  obtain ⟨a, u, hu, posu, noTwo⟩ := splitPower 2 (by decide) n pos
  obtain ⟨b, t, ht, post, noFortyOne⟩ := splitPower 41 (by decide) u posu
  have du : u ∣ n := ⟨2^a, by rw [hu, Nat.mul_comm]⟩
  have dt : t ∣ u := ⟨41^b, by rw [ht, Nat.mul_comm]⟩
  have one : t = 1 := by
    apply Classical.byContradiction
    intro other
    obtain ⟨q, hq, hd⟩ := existsPrimeDivisor t (by omega)
    rcases support q hq (Nat.dvd_trans hd (Nat.dvd_trans dt du)) with rfl | rfl
    · exact noTwo (Nat.dvd_trans hd dt)
    · exact noFortyOne hd
  exact ⟨a,b,by simpa [ht,one] using hu⟩

private theorem coprime_primes {q p : Nat} (hq : PrimeDivisors q) (hp : PrimeDivisors p)
    (apart : q ≠ p) : Nat.Coprime q p := by
  rcases hq.2 _ (Nat.gcd_dvd_left q p) with one | eq
  · exact one
  · have divides : q ∣ p := eq ▸ Nat.gcd_dvd_right q p
    rcases hp.2 q divides with h | h
    · have := hq.1
      omega
    · exact False.elim (apart h)

/-- Dividing once by one prime anchor preserves every other anchor's
divisibility test, including the order of the selected list. -/
private theorem filter_after_division (A : List Nat) (p t : Nat) (hp : PrimeDivisors p)
    (fresh : p ∉ A) (prime : ∀ q ∈ A, PrimeDivisors q) :
    A.filter (fun q => (p*t)%q == 0) = A.filter (fun q => t%q == 0) := by
  apply List.filter_congr
  intro q hq
  have ne : q ≠ p := fun eq => fresh (eq ▸ hq)
  have cop := coprime_primes (prime q hq) hp ne
  have iff : q ∣ p*t ↔ q ∣ t :=
    ⟨cop.dvd_of_dvd_mul_left, fun h => Nat.dvd_trans h (Nat.dvd_mul_left t p)⟩
  by_cases h : q ∣ t
  · simp [Nat.mod_eq_zero_of_dvd h,Nat.mod_eq_zero_of_dvd (iff.mpr h)]
  · have h1 : t%q ≠ 0 := fun z => h (Nat.dvd_of_mod_eq_zero z)
    have h2 : (p*t)%q ≠ 0 := fun z => h (iff.mp (Nat.dvd_of_mod_eq_zero z))
    exact (beq_eq_false_iff_ne.mpr h2).trans (beq_eq_false_iff_ne.mpr h1).symm

/-- The ordinary part is exactly the product of the actual anchor divisors.
The exceptional exponents are unrestricted natural numbers. -/
theorem factor (n : Nat) (A : List Nat) (pos : 0 < n) (nd : A.Nodup)
    (primes : ∀ p ∈ A, PrimeDivisors p)
    (support : ∀ q, PrimeDivisors q → q ∣ n → q ≠ 2 → q ≠ 41 → q ∈ A)
    (simple : ∀ p ∈ A, ¬ p*p ∣ n) :
    ∃ a b : Nat, n = 2^a * 41^b * (A.filter (fun p => n%p == 0)).prod := by
  induction A generalizing n with
  | nil =>
    obtain ⟨a,b,eq⟩ := pure n pos (by
      intro q hq hd
      by_cases two : q = 2
      · exact Or.inl two
      by_cases fortyOne : q = 41
      · exact Or.inr fortyOne
      exact False.elim (List.not_mem_nil (support q hq hd two fortyOne)))
    exact ⟨a,b,by simpa using eq⟩
  | cons p A ih =>
    obtain ⟨fresh, ndA⟩ := List.nodup_cons.mp nd
    have hp := primes p (List.mem_cons_self ..)
    have others := fun q (hq : q ∈ A) => primes q (List.mem_cons_of_mem _ hq)
    by_cases divides : p ∣ n
    · obtain ⟨t,ht⟩ := divides
      have post : 0 < t := by
        apply Classical.byContradiction
        intro h
        have z : t=0 := by omega
        simp [z] at ht
        omega
      have dt : t ∣ n := ⟨p, by rw [ht,Nat.mul_comm]⟩
      have noRepeat : ¬p ∣ t := by
        intro again
        apply simple p (List.mem_cons_self ..)
        rw [ht]
        exact Nat.mul_dvd_mul (Nat.dvd_refl _) again
      obtain ⟨a,b,eq⟩ := ih t post ndA others (by
        intro q hq hd neTwo neFortyOne
        rcases List.mem_cons.mp (support q hq (Nat.dvd_trans hd dt) neTwo neFortyOne) with e | inA
        · exact False.elim (noRepeat (e ▸ hd))
        · exact inA) (fun q hq hd => simple q (List.mem_cons_of_mem _ hq) (Nat.dvd_trans hd dt))
      have same := filter_after_division A p t hp fresh others
      refine ⟨a,b,?_⟩
      rw [ht]
      have z : (p*t)%p = 0 := Nat.mod_eq_zero_of_dvd (Nat.dvd_mul_right p t)
      simp only [List.filter_cons, z, beq_self_eq_true, if_true, List.prod_cons, same]
      calc
        p*t = p*(2^a*41^b*(A.filter (fun q => t%q == 0)).prod) := congrArg (p * ·) eq
        _ = _ := by ac_rfl
    · obtain ⟨a,b,eq⟩ := ih n pos ndA others (by
        intro q hq hd neTwo neFortyOne
        rcases List.mem_cons.mp (support q hq hd neTwo neFortyOne) with e | inA
        · exact False.elim (divides (e ▸ hd))
        · exact inA) (fun q hq => simple q (List.mem_cons_of_mem _ hq))
      have z : n%p ≠ 0 := fun h => divides (Nat.dvd_of_mod_eq_zero h)
      exact ⟨a,b,by simpa [List.filter_cons, beq_eq_false_iff_ne.mpr z] using eq⟩

#print axioms pure
#print axioms factor
end Support26407FactorArithmetic
