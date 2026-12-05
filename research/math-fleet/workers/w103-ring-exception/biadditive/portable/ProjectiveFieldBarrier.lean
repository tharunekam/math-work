import FieldWindowCore

/-! Finite-field constructions near the square threshold.

For fixed offsets a and b, allowing a construction throughout
    (k+1-a)q ≤ n ≤ (q+b)²
still misses entire scheduled bands for arbitrarily large even k, even when
every prime power q is available. This is a limitation of the parameter
interval, not a nonexistence theorem for quadrilateral-free graphs. -/
namespace Ramsey552.ProjectiveFieldBarrier
open FieldWindowCore

/-- The original square-band theorem yields a whole interval of consecutive
integers, none of which is a prime power. Its position relative to an even
integer is prescribed, allowing a later choice of the degree's parity. -/
theorem prime_power_gap (width K : Nat) :
    ∃ j : Nat, K ≤ j ∧ 2 ≤ j ∧ j % 2 = 0 ∧ ∀ q,
      j+width+1 ≤ q → q ≤ j+2*width+1 → ∀ p e, Prime p → q ≠ p^e := by
  obtain ⟨j,large,two,even,none⟩ := infinitely_many_uncovered_bands width K
  refine ⟨j,large,two,even,?_⟩
  intro q lo hi
  let n := (j+width+1)^2
  have next := Nat.mul_self_lt_mul_self (show j+width+1 < j+width+3 by omega)
  have endBand : n < (j+width+3)^2 := by simpa only [n,Nat.pow_two] using next
  have upper := Nat.mul_self_le_mul_self lo
  have start := Nat.mul_le_mul_left (j+1) hi
  have identity : (j+1)*(j+2*width+1)+width^2 = n := by dsimp [n]; grind
  exact none n q (Nat.le_refl _) endBand (by omega) (by simpa only [n,Nat.pow_two] using upper)

/-- In a band near k² the candidate field orders have uniformly bounded
distance from k, including simultaneous constant shifts of both endpoints. -/
theorem field_range {a b c k n q : Nat} (ak : a ≤ k)
    (large : (a+c+2)^2 ≤ k+1-a)
    (lo : (k+c+1)^2 ≤ n) (hi : n < (k+c+3)^2)
    (start : (k+1-a)*q ≤ n) (stop : n ≤ (q+b)^2) :
    k+c+1 ≤ q+b ∧ q ≤ k+a+2*c+5 := by
  constructor
  · by_cases done : k+c+1 ≤ q+b
    · exact done
    have h := Nat.mul_self_lt_mul_self (show q+b < k+c+1 by omega)
    simp only [Nat.pow_two] at lo stop
    omega
  · let v := k+1-a
    let d := a+c+2
    have sum : v+d = k+c+3 := by dsimp [v,d]; omega
    have square : (v+d)^2 = v*(v+2*d) + d^2 := by grind
    have bounded : q ≤ v+2*d := by
      by_cases done : q ≤ v+2*d
      · exact done
      have m := Nat.mul_le_mul_left v (show v+2*d+1 ≤ q by omega)
      have expand : v*(v+2*d+1) = v*(v+2*d)+v := by grind
      change v*q ≤ n at start
      change d^2 ≤ v at large
      rw [←sum,square] at hi
      omega
    dsimp [v,d] at bounded
    omega

/-- No fixed widening of the single-field interval covers all large scheduled
bands. The quantifiers permit every prime and every extension degree. -/
theorem uncovered (a b c K : Nat) :
    ∃ k : Nat, K ≤ k ∧ 2 ≤ k ∧ k % 2 = 0 ∧ ∀ n q,
      (k+c+1)^2 ≤ n → n < (k+c+3)^2 → (k+1-a)*q ≤ n → n ≤ (q+b)^2 →
      ∀ p e, Prime p → q ≠ p^e := by
  let width := 2*(a+b+2*c+6)
  obtain ⟨j,large,two,even,none⟩ := prime_power_gap width (K+a+(a+c+2)^2)
  let k := j+width+2*b+2
  have keq : k = j+2*(a+b+2*c+6)+2*b+2 := rfl
  refine ⟨k,by omega,by omega,by omega,?_⟩
  intro n q lo hi start stop
  obtain ⟨lower,upper⟩ := field_range (a:=a) (b:=b) (by omega) (by omega) lo hi start stop
  apply none q <;> dsimp only [width] <;> omega

/-- Every projective interval (k+1)q ≤ n ≤ q²+q+1 has the same obstruction. -/
theorem projective_uncovered (c K : Nat) :
    ∃ k : Nat, K ≤ k ∧ 2 ≤ k ∧ k % 2 = 0 ∧ ∀ n q,
      (k+c+1)^2 ≤ n → n < (k+c+3)^2 → (k+1)*q ≤ n → n ≤ q^2+q+1 →
      ∀ p e, Prime p → q ≠ p^e := by
  obtain ⟨k,large,two,even,none⟩ := uncovered 0 1 c K
  refine ⟨k,large,two,even,?_⟩
  intro n q lo hi start stop
  apply none n q lo hi start
  have expansion : (q+1)^2=q^2+q+q+1 := by grind
  omega

/-- Extending q² to projective order can add individual orders, but cannot
make a previously disjoint square band intersect the same field interval. -/
theorem projective_intersection {k c q : Nat} (two : 2 ≤ k) :
    (∃ n, (k+c+1)^2 ≤ n ∧ n < (k+c+3)^2 ∧ (k+1)*q ≤ n ∧ n ≤ q^2+q+1) ↔
    (∃ m, (k+c+1)^2 ≤ m ∧ m < (k+c+3)^2 ∧ (k+1)*q ≤ m ∧ m ≤ q^2) := by
  constructor
  · rintro ⟨n,lo,hi,start,stop⟩
    have positive : 0 < q := by
      by_cases zero : q=0
      · subst q
        have h := Nat.mul_self_le_mul_self (show 3 ≤ k+c+1 by omega)
        simp only [Nat.pow_two] at lo stop
        omega
      · omega
    have lower : k+c+1 ≤ q := by
      by_cases done : k+c+1 ≤ q
      · exact done
      have square := Nat.mul_self_le_mul_self (show q+1 ≤ k+c+1 by omega)
      have expand : (q+1)*(q+1) = q*q+q+q+1 := by grind
      simp only [Nat.pow_two] at lo stop
      omega
    have lower' : (k+c+1)^2 ≤ q^2 := by
      simpa only [Nat.pow_two] using Nat.mul_self_le_mul_self lower
    have enough : (k+1)*q ≤ q^2 := by
      simpa only [Nat.pow_two] using Nat.mul_le_mul_right q (show k+1 ≤ q by omega)
    exact ⟨min n (q^2),Nat.le_min.mpr ⟨lo,lower'⟩,Nat.lt_of_le_of_lt (Nat.min_le_left _ _) hi,
      Nat.le_min.mpr ⟨start,enough⟩,Nat.min_le_right _ _⟩
  · rintro ⟨n,lo,hi,start,stop⟩
    exact ⟨n,lo,hi,start,by omega⟩

#print axioms prime_power_gap
#print axioms field_range
#print axioms uncovered
#print axioms projective_uncovered
#print axioms projective_intersection
end Ramsey552.ProjectiveFieldBarrier
