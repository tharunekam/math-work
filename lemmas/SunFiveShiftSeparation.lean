module
prelude
public import Init.Data.Nat.Lemmas
public import Init.Data.Nat.Coprime
import Init.Data.List.Lemmas
import Init.Data.Nat.Dvd
import Init.Data.Fin.Lemmas
import Init.Omega
import Init.RCases
import Init.ByCases
public section

namespace SunFiveShiftSeparation

/-- Primality by its positive divisors, compatible with the branch-local core proofs. -/
def PrimeByDivisors (p : Nat) : Prop := 1 < p ∧ ∀ d, d ∣ p → d=1 ∨ d=p

private theorem unit_of_nondiv {p a : Nat} (hp : PrimeByDivisors p) (ha : ¬p ∣ a) :
    p.Coprime a := by
  rcases hp.2 (p.gcd a) (Nat.gcd_dvd_left p a) with one | self
  · exact one
  · exact False.elim (ha (self ▸ Nat.gcd_dvd_right p a))

private def universalMultiple : Nat := (2*3*5*7*13*41)^8

private theorem coprime_difference_multiple {p : Nat}
    (hp : PrimeByDivisors p) (lower : 11≤p) (cl : p%4=3) : p.Coprime universalMultiple := by
  have small (d : Nat) (hd : d ∈ [2,3,5,7,13,41]) : p.Coprime d := by
    apply unit_of_nondiv hp
    intro dv
    have bounds : 0<d ∧ d≤41 := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
      omega
    have le := Nat.le_of_dvd bounds.1 dv
    have chk : ∀ x y : Fin 42, 11≤x.val → x.val%4=3 →
        ([2,3,5,7,13,41] : List Nat).contains y.val = true → ¬x.val ∣ y.val := by decide
    have inb : ([2,3,5,7,13,41] : List Nat).contains d = true := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with h|h|h|h|h|h <;> subst d <;> decide
    exact chk ⟨p,by omega⟩ ⟨d,by omega⟩ lower cl inb dv
  exact ((((((small 2 (by simp)).mul_right (small 3 (by simp))).mul_right
    (small 5 (by simp))).mul_right (small 7 (by simp))).mul_right
    (small 13 (by simp))).mul_right (small 41 (by simp))).pow_right 8

private theorem separated_lt {p A C : Nat} (hp : PrimeByDivisors p) (lower : 11≤p)
    (cl : p%4=3) (unit : A%p≠0) (i j : Fin 5) (lt : i.val<j.val) :
    (A*9^i.val+C)%p ≠ (A*9^j.val+C)%p := by
  intro eq
  have dv := Nat.dvd_of_mod_eq_zero (Nat.sub_mod_eq_zero_of_mod_eq eq.symm)
  rw [Nat.add_sub_add_right, ←Nat.mul_sub] at dv
  have nd : ¬p∣A := fun h => unit (Nat.mod_eq_zero_of_dvd h)
  have div := (unit_of_nondiv hp nd).dvd_of_dvd_mul_left dv
  have table : ∀ u v : Fin 5, u.val<v.val →
      (9^v.val-9^u.val) ∣ universalMultiple := by decide
  have pd := Nat.dvd_trans div (table i j lt)
  have hd := Nat.dvd_gcd (Nat.dvd_refl p) pd
  have h1 : p.gcd universalMultiple=1 := coprime_difference_multiple hp lower cl
  rw [h1] at hd
  have := Nat.le_of_dvd (by decide : 0<1) hd
  omega

theorem five_separated {p α β b d : Nat} (hp : PrimeByDivisors p) (lower : 11≤p)
    (cl : p%4=3) (unit : (α*9^b)%p≠0) (i j : Fin 5) (hne : i≠j) :
    (α*9^(b+i.val)+β*25^d)%p ≠ (α*9^(b+j.val)+β*25^d)%p := by
  rw [Nat.pow_add,Nat.pow_add,←Nat.mul_assoc,←Nat.mul_assoc α]
  have ne : i.val≠j.val := fun e => hne (Fin.ext e)
  by_cases h : i.val<j.val
  · exact separated_lt hp lower cl unit i j h
  · exact Ne.symm (separated_lt hp lower cl unit j i (by omega))

set_option maxHeartbeats 5000000 in
/-- At 7 the order of 9 is three. Rotating the exponent moves the
unique possible residue hit to index 2, which occurs only once among five. -/
theorem seven_rotation (A C n : Nat) (unit : A%7 ≠ 0) :
    ∃ u : Fin 3, ∀ i : Fin 5, (A*9^(u.val+i.val)+C)%7 = n%7 → i.val=2 := by
  have tab : ∀ a c t : Fin 7, a.val≠0 →
      ∃ u : Fin 3, ∀ i : Fin 5, (a.val*9^(u.val+i.val)+c.val)%7=t.val → i.val=2 := by decide
  obtain ⟨u,hu⟩ := tab ⟨A%7,Nat.mod_lt _ (by decide)⟩
    ⟨C%7,Nat.mod_lt _ (by decide)⟩ ⟨n%7,Nat.mod_lt _ (by decide)⟩ unit
  refine ⟨u, fun i hi => hu i ?_⟩
  change ((A%7)*9^(u.val+i.val)+C%7)%7=n%7
  rw [Nat.add_mod,Nat.mul_mod,Nat.mod_mod,Nat.mod_mod,←Nat.mul_mod,←Nat.add_mod]
  exact hi

end SunFiveShiftSeparation
