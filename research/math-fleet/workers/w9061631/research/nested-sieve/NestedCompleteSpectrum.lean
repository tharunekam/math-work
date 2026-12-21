import NestedMultiplierSpectrum

/-! The actual 25 masks remove all small candidate prime least multipliers.
The resulting bidirectional theorem describes the entire spectrum. -/

namespace SierpinskiNestedEscape

private theorem small_obstructions : ∀ i : Fin 128, i.val.Prime → i.val%4=3 →
    (decide (i.val ∣ 278460) ||
      original.any (fun row => decide (row.1=i.val ∧ 4 ≤ i.val ∧ row.2.testBit (i.val-4)=false)))=true := by
  decide +kernel

private theorem source_excludes_small {p q : ℕ} (base : p%278460=1)
    (masks : original.all (fun row => row.2.testBit (p%row.1))=true)
    (primeQ : q.Prime) (residue : q%4=3) (reverse : 5*q ∣ p+4) : 127<q := by
  by_contra! small
  have ob := small_obstructions ⟨q,by omega⟩ primeQ residue
  have div : q ∣ p+4 := (show q ∣ 5*q from dvd_mul_left _ _).trans reverse
  rcases Bool.or_eq_true_iff.mp ob with first|second
  · have qbase : q ∣ 278460 := of_decide_eq_true first
    have main : p ≡ 1 [MOD 278460] := base
    have same := (main.of_dvd qbase).add_right 4
    have five : q ∣ 5 := Nat.modEq_zero_iff_dvd.mp (same.symm.trans (Nat.modEq_zero_iff_dvd.mpr div))
    have le := Nat.le_of_dvd (by decide : 0<5) five
    have eqn : q=3 := by omega
    rw [eqn] at five
    omega
  · obtain ⟨row,mem,failed⟩ := List.any_eq_true.mp second
    obtain ⟨qrow,large,clear⟩ : row.1=q ∧ 4≤q ∧ row.2.testBit (q-4)=false := of_decide_eq_true failed
    have endpoint : (q-4)+4 ≡ 0 [MOD q] := by
      rw [Nat.sub_add_cancel large]
      exact Nat.modEq_zero_iff_dvd.mpr (dvd_refl q)
    have combined := (Nat.modEq_zero_iff_dvd.mpr div).trans endpoint.symm
    have same : p ≡ q-4 [MOD q] := Nat.ModEq.add_right_cancel' 4 combined
    change p%q=(q-4)%q at same
    rw [Nat.mod_eq_of_lt (by omega : q-4<q)] at same
    have hit := List.all_eq_true.mp masks row mem
    rw [qrow,same,clear] at hit
    contradiction

/-- Across the registered masks, at every height, the possible least positive
multipliers for divisor 4 are exactly the primes q>127 in class 3 modulo 4. -/
theorem complete_least_multiplier_spectrum {q : ℕ} (L : ℕ) :
    (∃ p : ℕ, p.Prime ∧ L<p ∧ p%278460=1 ∧
      original.all (fun z => z.2.testBit (p%z.1))=true ∧ leastFourWitness p q) ↔
      127<q ∧ q.Prime ∧ q%4=3 := by
  constructor
  · rintro ⟨p,_,_,base,masks,least⟩
    have mod20 : p%20=1 := by
      calc
        p%20 = (p%278460)%20 := (Nat.mod_mod_of_dvd p (by decide : 20∣278460)).symm
        _ = 1 := by rw [base]; decide
    obtain ⟨prime,residue⟩ := leastFourWitness_prime mod20 least
    exact ⟨source_excludes_small base masks prime residue least.1.2.2,prime,residue⟩
  · rintro ⟨large,prime,residue⟩
    exact (leastFourWitness_spectrum large L).mpr ⟨prime,residue⟩

end SierpinskiNestedEscape
