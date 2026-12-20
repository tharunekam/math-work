import ConcretePrimeCode
import CoordinatesBounds
import CompleteDeletionBound
import AlterationHeight

namespace DenseSidon.MixedRadix

def eligiblePrime (p : ℕ) : Prop := p.Prime ∧ 2^500≤p

private theorem eligible_large {p : ℕ} (hp : eligiblePrime p) : largePrime p :=
  ⟨hp.1,le_trans (Nat.pow_le_pow_right (by decide : 0<2) (by decide : 50≤500)) hp.2⟩

private theorem altered_read {p j : ℕ} (hp : eligiblePrime p) (hj : j<alteredHeight p) :
    ∃ e, primeModulus j<e ∧ e<2*primeModulus j ∧
      p%primeModulus j=DenseSidon.PrimeDigits.base (primeModulus j)^e%primeModulus j := by
  have q := primeModulus_spec j
  have below := altered_modulus_lt (eligible_large hp).2 hj q.2.2
  apply (DenseSidon.PrimeDigits.base_spec q.1).2
  intro zero
  exact (Nat.ne_of_lt below) ((Nat.prime_dvd_prime_iff_eq q.1 hp.1).mp (Nat.dvd_of_mod_eq_zero zero))

noncomputable def alteredCoordinates : Coordinates := by
  classical
  exact { q := primeModulus, g := fun j => DenseSidon.PrimeDigits.base (primeModulus j),
    height := alteredHeight, digit := fun p j =>
      if h : eligiblePrime p ∧ j<alteredHeight p then Classical.choose (altered_read h.1 h.2) else 0 }

theorem altered_valid {p : ℕ} (hp : eligiblePrime p) : alteredCoordinates.valid p := by
  classical
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro j hj
    change j<alteredHeight p at hj
    have data := Classical.choose_spec (altered_read hp hj)
    simpa [alteredCoordinates,hp,hj] using And.intro data.1 data.2.1
  · intro j hj
    change alteredHeight p≤j at hj
    simp [alteredCoordinates,show ¬j<alteredHeight p by omega]
  · intro j hj
    change j<alteredHeight p at hj
    simpa [alteredCoordinates,hp,hj] using (Classical.choose_spec (altered_read hp hj)).2.2

theorem altered_grows (j : ℕ) : 2^(2*j+1)<alteredCoordinates.q j := (primeModulus_spec j).2.1

theorem altered_upper (j : ℕ) : alteredCoordinates.q j≤2^(2*j+2) := (primeModulus_spec j).2.2

theorem altered_coprime (i j : ℕ) (ji : j<i) : Nat.Coprime (alteredCoordinates.q i) (alteredCoordinates.q j) :=
  concreteCode.coprime i j ji

theorem altered_inj {p r : ℕ} (hp : eligiblePrime p) (hr : eligiblePrime r)
    (same : alteredCoordinates.word p=alteredCoordinates.word r) : p=r := by
  have cap (x : ℕ) (hx : eligiblePrime x) : x≤2^(alteredHeight x*alteredHeight x) := by
    have upper := (alteredHeight_spec hx.1.ne_zero).2.2
    exact le_trans upper (Nat.pow_le_pow_right (by decide) (by omega))
  exact alteredCoordinates.word_injective altered_grows altered_coprime (altered_valid hp)
    (altered_valid hr) (alteredHeight_spec hp.1.ne_zero).1 (cap p hp) (cap r hr) same

noncomputable def erased (K : ℕ) : List ℕ := allHeightOwners (alteredCoordinates.deletionTable eligiblePrime) K

theorem erased_size (K : ℕ) : (erased K).length ≤ (K+1)*(K+1)*2^(239*(K*K)/577+2) :=
  alteredCoordinates.deletion_table_size _ altered_grows K

theorem erased_mem {p K : ℕ} (hp : eligiblePrime p) (hk : alteredHeight p≤K)
    (bad : alteredCoordinates.discard eligiblePrime p) : p∈erased K := by
  apply alteredCoordinates.discard_in_table eligiblePrime altered_grows altered_coprime
    (fun _ h => altered_valid h) (fun _ h => ⟨h.1.pos,alteredHeight_large h.2⟩)
    (fun _ h => (alteredHeight_spec h.1.ne_zero).2.2) (fun _ h => (alteredHeight_spec h.1.ne_zero).2.1)
    (fun _ _ h p neq => (Nat.coprime_primes h.1 p.1).mpr neq) _ hp hk bad
  intro a b c d ha hb hc hd eq
  exact concreteCode.unique_products a b c d (eligible_large ha) (eligible_large hb)
    (eligible_large hc) (eligible_large hd) eq

end DenseSidon.MixedRadix
#print axioms DenseSidon.MixedRadix.altered_inj
#print axioms DenseSidon.MixedRadix.erased_mem
