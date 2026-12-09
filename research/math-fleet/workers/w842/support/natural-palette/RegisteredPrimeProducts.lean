import RegisteredNative

namespace Erickson.EnumeratedPalette
open OMA.S_opg_exact_colorings_of_graphs

private def primeRowBlock (k : Nat) : Bool :=
  (List.range 37).all fun j =>
    let x := 37*k+j
    decide (1350697 % x ≠ 0 ∨ x ≤ 1)

private theorem primeRowBlocks : ∀ k : Fin 36, primeRowBlock k = true := by decide

theorem primeRow_max_divisor (x : Nat) (bound : x ≤ 1299) (dvd : x ∣ 1350697) : x ≤ 1 := by
  have block := primeRowBlocks ⟨x/37, by omega⟩
  have entry := List.all_eq_true.mp block (x%37) (List.mem_range.mpr (by omega))
  have combine : 37*(x/37)+x%37 = x := by omega
  simp only [combine, decide_eq_true_eq] at entry
  exact entry.resolve_left (fun ne => ne (Nat.mod_eq_zero_of_dvd dvd))

/-- Every eligible product of the two anchor sizes gives an exclusion in the
new interval, not just a fixed arithmetic progression of totals. -/
theorem registered_prime_products_1350697 {m a b : Nat}
    (lo : 1350699 ≤ m) (hi : m ≤ 1351738)
    (ha : 0 < a) (ha' : a ≤ 1299) (hb : b ≤ 1079521)
    (hab : 1350697 < a*b) : ¬ P (m+(a*b-1350697)) m := by
  have cut : a*1039 < 1350697 := by
    have h := Nat.mul_le_mul_right 1039 ha'
    omega
  have plane : a*b ≤ a*1079521 := Nat.mul_le_mul_left a hb
  have cap : a*b < a*1350697 :=
    Nat.mul_lt_mul_of_pos_left (by omega : b < 1350697) ha
  have eq : 1350697+(a*b-1350697) = a*b := by omega
  refine not_P_of_avoiding
    (avoiding_of_prime_interval (lo := 1350699) (hi := 1351738)
      (a := a) (q := 1039) (L := 1350697) (d := 1)
      EricksonParallel.prime_1039_by_trial (by decide) ha (by omega)
      lo hi (by decide) (by decide) cut ?_ ?_ ?_ ?_)
  · rw [eq]
    exact Nat.mod_eq_zero_of_dvd ⟨b,rfl⟩
  · omega
  · simp only [Nat.div_one]
    omega
  · intro x hx dvd
    exact primeRow_max_divisor x (Nat.le_trans hx ha') dvd

theorem registered_prime_family_1350697 {m k : Nat}
    (lo : 1350699 ≤ m) (hi : m ≤ 1351738) (hk : k < 1078482) :
    ¬ P (m+(263+1299*k)) m := by
  have h := registered_prime_products_1350697 (a := 1299) (b := 1040+k)
    lo hi (by decide) (by decide) (by omega) (by omega)
  have eq : 1299*(1040+k)-1350697 = 263+1299*k := by omega
  rw [eq] at h
  exact h

end Erickson.EnumeratedPalette

#print axioms Erickson.EnumeratedPalette.primeRow_max_divisor
#print axioms Erickson.EnumeratedPalette.registered_prime_products_1350697
#print axioms Erickson.EnumeratedPalette.registered_prime_family_1350697
