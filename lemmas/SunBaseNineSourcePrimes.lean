import lemmas.PrimitiveFermat
import lemmas.SunBaseNinePocklington
import lemmas.BaseNineCover
import lemmas.SunBaseNinePrattData

namespace SunBaseNinePratt
open PrimitiveSelector

private theorem modPow_eq (f a e m : Nat) : modPow f a e m = a^e % m := by
  induction f generalizing a e with
  | zero => rfl
  | succ f ih =>
    simp only [modPow]
    split
    next h => subst e; simp
    next _ =>
      split
      next h =>
        rw [ih, ← Nat.pow_mod, ← Nat.pow_two, ← Nat.pow_mul]
        congr 2
        omega
      next h =>
        rw [ih, Nat.mul_mod, Nat.mod_mod, ← Nat.pow_mod, ← Nat.mul_mod,
          ← Nat.pow_two, ← Nat.pow_mul, ← Nat.pow_succ']
        congr 2
        omega

private theorem checks_sound (e : Entry) (tail : List Entry)
    (hTail : ∀ k ∈ tail, PrimeByDivisors k.n) (check : checks e tail = true) :
    PrimeByDivisors e.n := by
  simp only [checks, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq,
    List.all_eq_true, List.any_eq_true, modPow_eq] at check
  rcases check with h2 | ⟨⟨⟨⟨hpos,hunit⟩,hprod⟩,hpow⟩,hfac⟩
  · rw [h2]
    refine ⟨by decide, ?_⟩
    intro d hd
    have le := Nat.le_of_dvd (by decide : 0 < 2) hd
    have dn : d ≠ 0 := by intro h; subst d; simp at hd
    omega
  · refine SunBaseNinePocklington.primality e.factors
      (fun _ pr _ hn => fermatPrimeByDivisors pr _ hn) hpos hunit hprod ?_ hpow ?_
    · intro f hf
      obtain ⟨prev,hprev,he⟩ := (hfac f hf).2
      exact he ▸ hTail prev hprev
    · intro f hf
      exact (hfac f hf).1

private theorem verified_sound (xs : List Entry) (hv : verified xs = true) :
    ∀ k ∈ xs, PrimeByDivisors k.n := by
  induction xs with
  | nil => simp
  | cons e tail ih =>
    obtain ⟨he,ht⟩ := Bool.and_eq_true_iff.mp hv
    intro k hk
    rcases List.mem_cons.mp hk with rfl | hh
    · exact checks_sound k tail (ih ht) he
    · exact ih ht k hh

set_option maxRecDepth 32000 in
private theorem sources_listed :
    SunBaseNineCover.rows.all (fun r => entries.any (fun e => e.n == r.prime)) = true := by
  decide +kernel

/-- All 44 moduli in the base-nine covering are prime. -/
theorem source_prime_by_divisors {r : SunBaseNineCover.Row}
    (hr : r ∈ SunBaseNineCover.rows) : PrimeByDivisors r.prime := by
  have h := List.all_eq_true.mp sources_listed r hr
  obtain ⟨e, he, eqn⟩ := List.any_eq_true.mp h
  exact (beq_iff_eq.mp eqn) ▸ verified_sound entries entries_verified e he

end SunBaseNinePratt

#print axioms SunBaseNinePratt.source_prime_by_divisors
