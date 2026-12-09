import E39SingleProductTag
import E39UnusedPrimeModuli
import PrimeDigits

namespace DenseSidon.MixedRadix.PrimeReconstruction

/-- A fixed auxiliary prime offers exactly q−1 possible logarithm values.
Its absolute scale can be kept independent of height. -/
structure AuxiliaryDigit (q : ℕ) where
  digit : ℕ → ℕ
  bounded : ∀ p, p%q≠0 → digit p<q-1
  recover : ∀ a b c d, a%q≠0 → b%q≠0 → c%q≠0 → d%q≠0 →
    digit a+digit b=digit c+digit d → (a*b)%q=(c*d)%q

noncomputable def auxiliaryDigit {q : ℕ} (prime : q.Prime) : AuxiliaryDigit q := by
  classical
  let raw (p : ℕ) : ℕ := if ok : p%q≠0 then
    Classical.choose ((DenseSidon.PrimeDigits.base_spec prime).2 p ok) else q+1
  have spec (p : ℕ) (ok : p%q≠0) :
      q<raw p ∧ raw p<2*q ∧ p%q=(DenseSidon.PrimeDigits.base q)^(raw p)%q := by
    simpa only [raw,dif_pos ok] using
      Classical.choose_spec ((DenseSidon.PrimeDigits.base_spec prime).2 p ok)
  refine ⟨fun p => raw p-(q+1),?_,?_⟩
  · intro p ok
    obtain ⟨h,k,_⟩ := spec p ok
    omega
  · intro a b c d aa bb cc dd sum
    obtain ⟨la,_,ra⟩ := spec a aa
    obtain ⟨lb,_,rb⟩ := spec b bb
    obtain ⟨lc,_,rc⟩ := spec c cc
    obtain ⟨ld,_,rd⟩ := spec d dd
    apply residue_of_digit_sum ra rb rc rd
    change raw a-(q+1)+(raw b-(q+1))=raw c-(q+1)+(raw d-(q+1)) at sum
    omega

/-- Existence of arbitrarily large unused primes follows from their divergent
reciprocal sum; no assumption about how the original coordinate primes were chosen. -/
theorem auxiliary_prime_above (B : ℕ) :
    ∃ q : ℕ, B<q ∧ q.Prime ∧ (∀ j, Nat.Coprime q (OctaveVolume.modulus j)) := by
  classical
  have large : ∃ p : UnusedPrimeModuli.Unused,B<p.1.val := by
    by_contra! small
    let e (p : UnusedPrimeModuli.Unused) : Fin (B+1) := ⟨p.1.val,by have := small p; omega⟩
    have inj : Function.Injective e := by
      intro a b eq
      exact Subtype.ext (Subtype.ext (congrArg Fin.val eq))
    letI : Finite UnusedPrimeModuli.Unused := Finite.of_injective e inj
    exact UnusedPrimeModuli.unused_reciprocals Summable.of_finite
  obtain ⟨p,above⟩ := large
  refine ⟨p.1.val,above,p.1.2,?_⟩
  intro j
  apply (Nat.coprime_primes p.1.2 (OctaveVolume.modulus_spec j).1).mpr
  intro same
  exact p.2 ⟨j,Subtype.ext same.symm⟩

/-- For any requested threshold an actual prime and a single fixed small
digit impose the extra product congruence on the complete nonzero cohorts. -/
theorem arbitrarily_large_product_digits (B : ℕ) :
    ∃ q : ℕ, B<q ∧ q.Prime ∧ (∀ j, Nat.Coprime q (OctaveVolume.modulus j)) ∧
    ∃ digit : ℕ → ℕ, (∀ p,p%q≠0 → digit p<q-1) ∧
    ∀ (word : ℕ → ℕ) a b c d, a%q≠0 → b%q≠0 → c%q≠0 → d%q≠0 →
      productWord (q-1) digit word a+productWord (q-1) digit word b=
        productWord (q-1) digit word c+productWord (q-1) digit word d →
      word a+word b=word c+word d ∧ (a*b)%q=(c*d)%q := by
  obtain ⟨q,above,prime,coprime⟩ := auxiliary_prime_above B
  let D:=auxiliaryDigit prime
  refine ⟨q,above,prime,coprime,D.digit,D.bounded,?_⟩
  intro word a b c d aa bb cc dd eq
  have a0:=D.bounded a aa
  have b0:=D.bounded b bb
  have c0:=D.bounded c cc
  have d0:=D.bounded d dd
  have pos := prime.two_le
  let R:=2*(q-1)
  have form (p t : ℕ) : productWord (q-1) D.digit word p+productWord (q-1) D.digit word t=
      R*(word p+word t)+(D.digit p+D.digit t) := by unfold productWord R; ring
  rw [form a b,form c d] at eq
  have rem := congrArg (fun z => z%R) eq
  have ab : D.digit a+D.digit b<R := by unfold R; omega
  have cd : D.digit c+D.digit d<R := by unfold R; omega
  simp only [Nat.mul_add_mod_self_left,Nat.mod_eq_of_lt ab,Nat.mod_eq_of_lt cd] at rem
  exact ⟨Nat.eq_of_mul_eq_mul_left (by unfold R; omega : 0<R) (by omega),
    D.recover a b c d aa bb cc dd rem⟩

end DenseSidon.MixedRadix.PrimeReconstruction
#print axioms DenseSidon.MixedRadix.PrimeReconstruction.auxiliary_prime_above
#print axioms DenseSidon.MixedRadix.PrimeReconstruction.arbitrarily_large_product_digits
