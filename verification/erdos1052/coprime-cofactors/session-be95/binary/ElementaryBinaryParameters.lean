module
prelude
public import Init.Data.Nat.Coprime
public import Init.Data.Nat.Div.Lemmas
public import Init.Data.Fin.Basic
public import Init.Data.Fin.Lemmas
public import Init.Data.Nat.Lemmas
public import Init.Data.Nat.Dvd
public import Init.Data.Int.Pow
public import Init.Omega
public import Init.Tactics
public import Init.RCases
public import Init.ByCases

@[expose] public section

/-! A direct elementary construction of the reduced residue class used for binary obstruction primes. -/
namespace ElementaryBinaryParameters

private theorem separate_three (M : Nat) (pos : 0 < M) :
    ∃ k r : Nat, 0 < r ∧ ¬ 3 ∣ r ∧ M = 3^k * r := by
  induction M using Nat.strongRecOn with
  | ind M ih =>
    by_cases ht : 3 ∣ M
    · obtain ⟨v,hv⟩ := ht
      have dec : v < M := by omega
      obtain ⟨k,r,hr,hn,h⟩ := ih v dec (by omega)
      refine ⟨k+1,r,hr,hn,?_⟩
      rw [hv,h,Nat.pow_succ,Nat.mul_assoc,Nat.mul_left_comm (3^k)]
    · exact ⟨0,M,pos,ht,by simp⟩

private theorem coprime_add_multiple {x c M : Nat} (unit : c.Coprime M) (h : M ∣ x+c) :
    x.Coprime M := by
  let g := x.gcd M
  have hm : g ∣ M := Nat.gcd_dvd_right _ _
  have hx : g ∣ x := Nat.gcd_dvd_left _ _
  have hc : g ∣ c := by
    have both := Nat.dvd_trans hm h
    have diff := Nat.dvd_sub both hx
    rw [Nat.add_sub_cancel_left] at diff
    exact diff
  have ho := Nat.dvd_gcd hc hm
  rw [unit.gcd_eq_one] at ho
  exact Nat.eq_one_of_dvd_one ho

private theorem three_unit {x : Nat} (hx : x % 3 ≠ 0) : x.Coprime 3 := by
  change x.gcd 3 = 1
  rw [Nat.gcd_comm,Nat.gcd_rec]
  have h : x % 3 = 1 ∨ x % 3 = 2 := by omega
  rcases h with h | h <;> rw [h] <;> decide

private theorem two_unit {x : Nat} (hx : x % 2 = 1) : x.Coprime 2 := by
  change x.gcd 2 = 1
  rw [Nat.gcd_comm,Nat.gcd_rec,hx]
  decide

/-- For every positive modulus M there are an odd cofactor a coprime to M and
a step S divisible by 2, 9 and M, with 4a+1 a reduced residue modulo 4S and
4a+1 congruent to 8 modulo 9. -/
theorem parameters (M : Nat) (pos : 0 < M) :
    ∃ a S : Nat, 0 < S ∧ 4*a+1 < 4*S ∧ a%2=1 ∧ a.Coprime M ∧
      (4*a+1).Coprime (4*S) ∧ M ∣ S ∧ 2 ∣ S ∧ 9 ∣ 4*S ∧ (4*a+1)%9=8 := by
  obtain ⟨k,r,hr,hnot,hm⟩ := separate_three M pos
  have nonzero : (2*r)%3 ≠ 0 := by
    have hn : r%3 ≠ 0 := fun h => hnot (Nat.dvd_of_mod_eq_zero h)
    omega
  let y := 2*r
  let w : Fin 9 := ⟨y%9, Nat.mod_lt _ (by decide)⟩
  have table : ∀ b : Fin 9, b.val % 3 ≠ 0 →
      ∃ t : Fin 9, 0 < t.val ∧ (b.val * t.val)%9=5 := by decide
  have reduced : w.val%3 ≠ 0 := by
    dsimp only [w]
    rwa [Nat.mod_mod_of_dvd _ (by decide : 3 ∣ 9)]
  obtain ⟨t,ht,hw⟩ := table w reduced
  let u := y*t.val
  let a := u-1
  have hu : 0 < u := Nat.mul_pos (by dsimp [y]; omega) ht
  have ha : a+1 = u := Nat.sub_add_cancel hu
  have ut : u % 9 = 5 := by
    have he := Nat.mul_mod y t.val 9
    have ht9 := Nat.mod_eq_of_lt t.isLt
    have hres : (y%9*t.val)%9=5 := hw
    exact he.trans (by rw [ht9,hres])
  have ueven : 2 ∣ u := ⟨r*t.val, Nat.mul_assoc _ _ _⟩
  have odd : a%2=1 := by obtain ⟨v,hv⟩ := ueven; omega
  have ra : r ∣ a+1 := by
    rw [ha]
    exact Nat.dvd_mul_right_of_dvd (Nat.dvd_mul_left r 2) _
  have ca : a.Coprime r := coprime_add_multiple (Nat.coprime_one_left _) ra
  have copma : a.Coprime M := by
    rw [hm]
    exact (Nat.Coprime.pow_right k (three_unit (by omega))).mul_right ca
  have four : (4*a+1)+3 = 4*(a+1) := by omega
  have cq : (4*a+1).Coprime r :=
    coprime_add_multiple (three_unit (x:=r) (fun h => hnot (Nat.dvd_of_mod_eq_zero h))).symm
      (four ▸ Nat.dvd_mul_left_of_dvd ra 4)
  have q3 : (4*a+1).Coprime 3 := three_unit (by omega)
  have q2 : (4*a+1).Coprime 2 := two_unit (by omega)
  have qM : (4*a+1).Coprime M := hm ▸ (q3.pow_right k).mul_right cq
  let s := 18*M
  have qs : (4*a+1).Coprime s := by
    change (4*a+1).Coprime ((2*(3^2))*M)
    exact (q2.mul_right (q3.pow_right 2)).mul_right qM
  -- Enlarge the step without introducing a new prime divisor.
  let S := s * 2^(a+1)
  have sPos : 0 < s := Nat.mul_pos (by decide) pos
  have powPos : 0 < 2^(a+1) := Nat.two_pow_pos _
  have lg : a < 2^(a+1) := by exact Nat.lt_trans (Nat.lt_succ_self _) Nat.lt_two_pow_self
  have lg' : 2^(a+1) ≤ S := by
    simpa only [Nat.one_mul] using Nat.mul_le_mul_right (2^(a+1)) sPos
  have Ms : M ∣ s := Nat.dvd_mul_left _ _
  have twos : 2 ∣ s := Nat.dvd_mul_right_of_dvd (by decide : 2 ∣ 18) M
  have nines : 9 ∣ s := Nat.dvd_mul_right_of_dvd (by decide : 9 ∣ 18) M
  have sS : s ∣ S := Nat.dvd_mul_right _ _
  refine ⟨a,S,Nat.mul_pos sPos powPos,by omega,odd,copma,?_,Nat.dvd_trans Ms sS,
    Nat.dvd_trans twos sS,Nat.dvd_trans (Nat.dvd_trans nines sS) (Nat.dvd_mul_left S 4),by omega⟩
  exact (q2.pow_right 2).mul_right (qs.mul_right (q2.pow_right (a+1)))

end ElementaryBinaryParameters
