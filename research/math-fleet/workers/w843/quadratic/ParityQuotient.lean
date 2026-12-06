import QuadraticResidual

/-! Removing the class modulo two and dividing the remaining arithmetic
progression by two gives an exact covering problem with the odd primes. -/

namespace Fleet687.ParityQuotient

def OddCovered (x k : ℕ) : Prop :=
  ∃ a : ℕ → ℕ, ∀ j ∈ Finset.Icc 1 k, ∃ p ≤ x, p.Prime ∧ p ≠ 2 ∧ j ≡ a p [MOD p]

noncomputable def oddMaximum (x : ℕ) : ℕ := sSup {k : ℕ | OddCovered x k}

private theorem restrict {x y z : ℕ} (zy : z ≤ y) (cover : Green46.IsCoveredByResidues x y) :
    Green46.IsCoveredByResidues x z := by
  obtain ⟨a, old⟩ := cover
  exact ⟨a, fun m hm => old m (Finset.mem_Icc.mpr
    ⟨(Finset.mem_Icc.mp hm).1, (Finset.mem_Icc.mp hm).2.trans zy⟩)⟩

theorem double_odd_cover {x k : ℕ} (two : 2 ≤ x) (cover : OddCovered x k) :
    Green46.IsCoveredByResidues x (2 * k + 1) := by
  obtain ⟨a, old⟩ := cover
  let b := fun p : ℕ => if p = 2 then 1 else 2 * a p
  refine ⟨b, fun m hm => ?_⟩
  obtain ⟨lo, hi⟩ := Finset.mem_Icc.mp hm
  by_cases odd : m % 2 = 1
  · refine ⟨2, two, Nat.prime_two, ?_⟩
    change m % 2 = 1 % 2
    exact odd
  · have restore : 2 * (m / 2) = m := by omega
    obtain ⟨p, px, prime, ne, hit⟩ := old (m / 2) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    refine ⟨p, px, prime, ?_⟩
    simpa only [b, if_neg ne, restore] using hit.mul_left 2

theorem halve_even_cover {x k : ℕ} (cover : Green46.IsCoveredByResidues x (2 * k)) :
    OddCovered x k := by
  classical
  obtain ⟨a, old⟩ := cover
  let shift := 1 - a 2 % 2
  let Good := fun p j : ℕ => 1 ≤ j ∧ (2 * j - shift) ≡ a p [MOD p]
  let b := fun p : ℕ => if h : ∃ j, Good p j then h.choose else 0
  have shift_le : shift ≤ 1 := by dsimp only [shift]; omega
  refine ⟨b, fun j hj => ?_⟩
  obtain ⟨positive, within⟩ := Finset.mem_Icc.mp hj
  have inside : 2 * j - shift ∈ Finset.Icc 1 (2 * k) :=
    Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  obtain ⟨p, px, prime, hit⟩ := old _ inside
  have ne : p ≠ 2 := by
    intro bad
    subst p
    change (2 * j - shift) % 2 = a 2 % 2 at hit
    dsimp only [shift] at hit
    omega
  have exists_hit : ∃ i, Good p i := ⟨j, positive, hit⟩
  have picked : Good p (b p) := by
    simpa only [b, dif_pos exists_hit] using exists_hit.choose_spec
  obtain ⟨first, same⟩ := picked
  have recover_j : 2 * j - shift + shift = 2 * j := by omega
  have recover_b : 2 * b p - shift + shift = 2 * b p := by omega
  have doubled := (hit.trans same.symm).add_right shift
  rw [recover_j, recover_b] at doubled
  exact ⟨p, px, prime, ne, Nat.ModEq.cancel_left_of_coprime
    ((Nat.coprime_primes prime Nat.prime_two).mpr ne).gcd_eq_one doubled⟩

theorem cover_iff_odd_half {x y : ℕ} (two : 2 ≤ x) :
    Green46.IsCoveredByResidues x y ↔ OddCovered x (y / 2) := by
  constructor
  · exact fun h => halve_even_cover (restrict (by omega : 2 * (y / 2) ≤ y) h)
  · exact fun h => restrict (by omega : y ≤ 2 * (y / 2) + 1) (double_odd_cover two h)

private theorem odd_bounded {x : ℕ} (two : 2 ≤ x) : BddAbove {k : ℕ | OddCovered x k} := by
  refine ⟨primorial x, fun k hk => ?_⟩
  have bound := Erdos687.lt_primorial_of_isCoveredByResidues (double_odd_cover two hk)
  omega

theorem maximum_eq_twice_add_one {x : ℕ} (two : 2 ≤ x) :
    Erdos687.Y x = 2 * oddMaximum x + 1 := by
  have attained : OddCovered x (oddMaximum x) := by
    change sSup {k : ℕ | OddCovered x k} ∈ {k : ℕ | OddCovered x k}
    apply Nat.sSup_mem
    · exact ⟨0, fun _ => 0, by simp⟩
    · exact odd_bounded two
  have full := double_odd_cover two attained
  have lower : 2 * oddMaximum x + 1 ≤ Erdos687.Y x := by
    change 2 * oddMaximum x + 1 ≤ sSup {k : ℕ | Green46.IsCoveredByResidues x k}
    exact le_csSup (s := {k : ℕ | Green46.IsCoveredByResidues x k})
      ⟨primorial x, fun _ h => (Erdos687.lt_primorial_of_isCoveredByResidues h).le⟩ full
  have half := (cover_iff_odd_half two).mp (Fleet687.Quadratic.attained x)
  have upper : Erdos687.Y x / 2 ≤ oddMaximum x :=
    le_csSup (s := {k : ℕ | OddCovered x k}) (odd_bounded two) half
  omega

#print axioms double_odd_cover
#print axioms halve_even_cover
#print axioms cover_iff_odd_half
#print axioms maximum_eq_twice_add_one

end Fleet687.ParityQuotient
