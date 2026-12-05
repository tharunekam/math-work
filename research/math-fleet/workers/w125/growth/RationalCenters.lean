import Init

namespace A087597.RationalCenters

private theorem coprime_five (x : Nat) (h : ¬ 5 ∣ x) : Nat.Coprime 5 x := by
  change Nat.gcd 5 x = 1
  rw [Nat.gcd_rec]
  have tab : ∀ i : Fin 5, i.val ≠ 0 → Nat.gcd i.val 5 = 1 := by decide
  exact tab ⟨x % 5, Nat.mod_lt _ (by decide)⟩ (fun hz => h (Nat.dvd_of_mod_eq_zero hz))

private theorem separated (k : Nat) : 70 * 2^(k+5) + 3 < 5^(k+5) := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [show k+1+5=(k+5)+1 by omega, Nat.pow_succ 2 (k+5), Nat.pow_succ 5 (k+5)]
    omega

/-- Two positive factors at distance 1, 2 or 3 cannot have this particular product. -/
theorem no_near_product (k a x g : Nat) (ha : 0<a) (hA : a≤70)
    (hg : 0<g) (hG : g≤3) : x*(x+g) ≠ a*10^(k+5) := by
  intro h
  let r := k+5
  have eq : x*(x+g) = (a*2^r)*5^r := by
    rw [Nat.mul_assoc, ← Nat.mul_pow 2 5]
    exact h
  have h5 : 5^r ∣ x*(x+g) := ⟨a*2^r, by simpa only [Nat.mul_comm] using eq⟩
  have xpos : 0<x := by
    by_cases hz : x=0
    · rw [hz, Nat.zero_mul] at h
      have hp := Nat.mul_pos ha (Nat.pow_pos (n:=k+5) (by decide : 0<10))
      omega
    · omega
  have upper : 5^r ≤ x+g := by
    by_cases hx : 5 ∣ x
    · have hn : ¬5 ∣ x+g := by omega
      have a1 := ((coprime_five (x+g) hn).pow_left r).dvd_of_dvd_mul_right h5
      have a2 := Nat.le_of_dvd xpos a1
      omega
    · exact Nat.le_of_dvd (by omega) (((coprime_five x hx).pow_left r).dvd_of_dvd_mul_left h5)
  have sep : 70*2^r+3 < 5^r := separated k
  have hmax := Nat.mul_le_mul_right (2^r) hA
  have first : a*2^r<x := by omega
  have strict := Nat.mul_lt_mul_of_pos_right first (Nat.pow_pos (n:=r) (by decide : 0<5))
  have weak := Nat.mul_le_mul (Nat.le_refl x) upper
  omega

private theorem twice_triangle (j : Nat) : 2*(j*(j+1)/2)=j*(j+1) := by
  have he : (j*(j+1))%2=0 := by
    rw [Nat.mul_mod,Nat.add_mod]
    have hh : j%2=0 ∨ j%2=1 := by omega
    rcases hh with h|h <;> simp [h]
  omega

/-- For all r≥5, neither A·10^r nor A·10^r+1 is triangular when 1≤A≤35. -/
theorem triangular_decimal_obstruction (k A c j : Nat) (hA : 0<A) (hB : A≤35)
    (hc : c≤1) : j*(j+1)/2 ≠ A*10^(k+5)+c := by
  intro eq
  have dbl := twice_triangle j
  rw [eq] at dbl
  have pos : 0<A*10^(k+5) := Nat.mul_pos hA (Nat.pow_pos (n:=k+5) (by decide))
  have hprod : j*(j+1) = (2*A)*10^(k+5)+2*c := by
    rw [Nat.mul_assoc]
    omega
  have hpos : 0<2*A := by omega
  have hb : 2*A≤70 := by omega
  by_cases hz : c=0
  · subst c
    simp only [Nat.mul_zero, Nat.add_zero] at hprod
    exact no_near_product k (2*A) j 1 hpos hb (by decide) (by decide) hprod
  · have one : c=1 := by omega
    subst c
    cases j with
    | zero => simp at dbl
    | succ j =>
      have nij : (j+1)*(j+1+1) = j*(j+3)+2 := by
        simp only [Nat.add_mul, Nat.one_mul, Nat.mul_succ]
        omega
      have heq : j*(j+3) = (2*A)*10^(k+5) := by omega
      exact no_near_product k (2*A) j 3 hpos hb (by decide) (by decide) heq

#print axioms no_near_product
#print axioms triangular_decimal_obstruction
end A087597.RationalCenters
