module

public import Mathlib.NumberTheory.ArithmeticFunction.Misc

/-! The square class of a multiple of four attaining the endpoint budget. -/

@[expose] public section
namespace W13EvenRecord

/-- The wheel and the score equality determine the divisor count modulo four. -/
theorem tau_mod_four_of_attaining {r n : ℕ} (hw : 360360 ∣ n) (hr4 : 4 ∣ r)
    (hscore : r+r.divisors.card=n+2) : r.divisors.card % 4=2 := by
  have hn4 := (show 4 ∣ 360360 by decide).trans hw
  omega

/-- A divisor count congruent to two modulo four has one odd prime exponent.
That exponent itself is one modulo four. The equivalence quantifies over
all natural indices, and hence also excludes indices outside the support. -/
theorem unique_odd_exponent {r : ℕ} (hr : 0<r) (htau : r.divisors.card%4=2) :
    ∃ q : ℕ, q.Prime ∧ q ∣ r ∧ r.factorization q%4=1 ∧
      ∀ p : ℕ, Odd (r.factorization p) ↔ p=q := by
  let f : ℕ → ℕ := fun p => r.factorization p+1
  have hprod : r.divisors.card = r.primeFactors.prod f := Nat.card_divisors hr.ne'
  have h2 : 2 ∣ r.primeFactors.prod f := by omega
  have h4 : ¬4 ∣ r.primeFactors.prod f := by omega
  obtain ⟨q,hq,hq2⟩ := (Nat.prime_two.prime.dvd_finsetProd_iff f).mp h2
  have hq4 : ¬4 ∣ f q := fun h => h4 (h.trans (Finset.dvd_prod_of_mem f hq))
  have heq : r.factorization q%4=1 := by dsimp [f] at hq2 hq4; omega
  refine ⟨q,Nat.prime_of_mem_primeFactors hq,Nat.dvd_of_mem_primeFactors hq,heq,?_⟩
  intro p
  constructor
  · intro hp
    by_contra hpq
    have hpos : r.factorization p ≠ 0 := by obtain ⟨t,ht⟩ := hp; omega
    have hmem : p ∈ r.primeFactors := Finsupp.mem_support_iff.mpr hpos
    have hpf : 2 ∣ f p := by obtain ⟨t,ht⟩ := hp; dsimp [f]; omega
    have htail : 2 ∣ (r.primeFactors.erase q).prod f :=
      hpf.trans (Finset.dvd_prod_of_mem f (Finset.mem_erase.mpr ⟨hpq,hmem⟩))
    have both : 4 ∣ (r.primeFactors.erase q).prod f * f q := Nat.mul_dvd_mul htail hq2
    rw [Finset.prod_erase_mul _ _ hq] at both
    exact h4 both
  · rintro rfl
    exact ⟨r.factorization p/2,by omega⟩

/-- Extract the unique odd-powered prime, then halve every exponent to
obtain the square factor as an explicit finite product. -/
theorem square_class_of_odd_exponent {r q : ℕ} (hr : 0<r) (hq : q ∈ r.primeFactors)
    (hu : ∀ p : ℕ, Odd (r.factorization p) ↔ p=q) :
    ∃ s : ℕ, r=q*s^2 := by
  let g : ℕ → ℕ := fun p => p^(r.factorization p/2)
  refine ⟨r.primeFactors.prod g,?_⟩
  have hterm (p : ℕ) : p^r.factorization p = (if p=q then q else 1)*(g p)^2 := by
    by_cases h : p=q
    · subst p
      simp only [g]
      obtain ⟨t,ht⟩ := (hu q).mpr rfl
      calc
        q^r.factorization q = q^((r.factorization q/2)*2+1) :=
          congrArg (fun e : ℕ => q^e) (by omega)
        _ = q*(q^(r.factorization q/2))^2 := by rw [pow_succ',pow_mul]
    · have heven : r.factorization p%2=0 := by
        by_contra bad
        exact h ((hu p).mp ⟨r.factorization p/2,by omega⟩)
      simp only [if_neg h,one_mul,g]
      calc
        p^r.factorization p = p^((r.factorization p/2)*2) :=
          congrArg (fun e : ℕ => p^e) (by omega)
        _ = (p^(r.factorization p/2))^2 := pow_mul _ _ _
  calc
    r = ∏ p∈r.primeFactors, p^r.factorization p := Nat.prod_primeFactors_pow_factorization hr.ne'
    _ = ∏ p∈r.primeFactors, (if p=q then q else 1)*(g p)^2 :=
      Finset.prod_congr rfl (fun p _ => hterm p)
    _ = q*(r.primeFactors.prod g)^2 := by
      rw [Finset.prod_mul_distrib,Finset.prod_pow]
      simp [hq]

/-- Arithmetic consequence of attaining f(r)=n+2. No record hypothesis
is needed, and the conclusion makes no record-existence assertion. -/
theorem attaining_multiple_four_square_class {r n : ℕ} (hr : 0<r)
    (hr4 : 4 ∣ r) (hw : 360360 ∣ n) (hscore : r+r.divisors.card=n+2) :
    ∃ q : ℕ, q.Prime ∧ q∣r ∧ r.factorization q%4=1 ∧
      (∀ p : ℕ, Odd (r.factorization p) ↔ p=q) ∧ ∃ s : ℕ, r=q*s^2 := by
  obtain ⟨q,hq,hdiv,hmod,hu⟩ := unique_odd_exponent hr (tau_mod_four_of_attaining hw hr4 hscore)
  exact ⟨q,hq,hdiv,hmod,hu,square_class_of_odd_exponent hr
    (Nat.mem_primeFactors.mpr ⟨hq,hdiv,hr.ne'⟩) hu⟩

#print axioms tau_mod_four_of_attaining
#print axioms unique_odd_exponent
#print axioms square_class_of_odd_exponent
#print axioms attaining_multiple_four_square_class

end W13EvenRecord
