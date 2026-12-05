import TerminalDigits
import RationalCenters

namespace A087597.W125.TerminalDigits

/-- Append one digit repeatedly on the right of a decimal numeral. -/
private def appendRun (d : Nat) : Nat → Nat → Nat
  | 0, n => n
  | k+1, n => 10*appendRun d k n+d

private theorem append_value (d k n : Nat) : appendRun d k n = 10^k*n + rep d k := by
  induction k with
  | zero => simp [appendRun,rep]
  | succ k ih =>
    simp only [appendRun,rep,Nat.pow_succ,ih,Nat.mul_add]
    rw [Nat.mul_right_comm (10^k) 10 n, Nat.mul_comm (10^k*n) 10]
    omega

private theorem rep_factor (d k : Nat) : rep d k = d*rep 1 k := by
  induction k with
  | zero => simp [rep]
  | succ k ih =>
    simp only [rep,ih,Nat.mul_add,Nat.mul_one]
    rw [Nat.mul_left_comm 10 d]

private theorem rep_power (k : Nat) : 10^k=9*rep 1 k+1 := by
  induction k with
  | zero => decide
  | succ k ih => rw [Nat.pow_succ,ih,rep]; omega

private theorem difference_digit (n d : Nat) (hn : 0<n) (hd : d<10) :
    difference (10*n+d)=gap d (n%10)+10*difference n := by
  have hl : ¬10*n+d<10 := by omega
  have hm : (10*n+d)%10=d := by omega
  have hv : (10*n+d)/10=n := by omega
  rw [difference.eq_def, dif_neg hl,hm,hv]

private theorem run_last (d k n : Nat) (hd : d<10) (h : n%10=d) :
    appendRun d k n%10=d := by
  cases k with
  | zero => exact h
  | succ k => simp only [appendRun]; omega

private theorem run_difference (d k n : Nat) (hn : 0<n) (hd : d<10) (h : n%10=d) :
    difference (appendRun d k n) = 10^k*difference n := by
  induction k with
  | zero => simp [appendRun]
  | succ k ih =>
    have pos : 0<appendRun d k n := by
      rw [append_value]
      have := Nat.mul_pos (Nat.pow_pos (n:=k) (by decide : 0<10)) hn
      omega
    rw [appendRun,difference_digit _ _ pos hd,run_last d k n hd h]
    simp only [gap,Nat.sub_self,Nat.add_zero,Nat.zero_add,ih,Nat.pow_succ]
    ac_rfl

private theorem six_word (k : Nat) :
    tri (rep 6 (k+1))=appendRun 1 k (10*rep 2 (k+1)+1) := by
  let R := rep 1 k
  have id6 : rep 6 (k+1)=60*R+6 := by
    rw [rep,rep_factor 6 k]; dsimp [R]; omega
  have id2 : rep 2 (k+1)=20*R+2 := by
    rw [rep,rep_factor 2 k]; dsimp [R]; omega
  rw [tri,id6,id2,append_value,rep_power]
  change (60*R+6)*(60*R+6+1)/2 = (9*R+1)*(10*(20*R+2)+1)+R
  have e : (60*R+6)*(60*R+6+1) = 2*((9*R+1)*(10*(20*R+2)+1)+R) := by
    grind
  omega

theorem six_output (k : Nat) : difference (tri (rep 6 (k+1)))=10^k := by
  rw [six_word]
  have r2 : rep 2 (k+1)=appendRun 2 k 2 := by
    rw [append_value,rep,rep_factor 2 k,rep_power]
    omega
  have z : difference (rep 2 (k+1))=0 := by
    rw [r2,run_difference 2 k 2 (by decide) (by decide) (by decide)]
    have small : difference 2=0 := by rw [difference.eq_def]; decide
    rw [small,Nat.mul_zero]
  have hpos : 0<rep 2 (k+1) := by simp only [rep]; omega
  have hm : rep 2 (k+1)%10=2 := by simp only [rep]; omega
  rw [run_difference 1 k _ (by omega) (by decide) (by omega)]
  rw [difference_digit _ _ hpos (by decide),hm,z]
  simp [gap]

private theorem tri_modulus (n m : Nat) :
    tri n % m = ((n%(2*m))*((n%(2*m)+1)%(2*m))%(2*m))/2 := by
  have h : (n+1)%(2*m)=(n%(2*m)+1)%(2*m) := by
    rw [Nat.add_mod n 1,Nat.add_mod (n%(2*m)) 1,Nat.mod_mod]
  unfold tri
  rw [← Nat.mod_mul_right_div_self,Nat.mul_mod,h]

private theorem short_obstruction (j : Nat) : tri j≠100 ∧ tri j≠1000 ∧ tri j≠10000 := by
  have h7 : tri j%7≠2 ∧ tri j%7≠4 := by
    rw [tri_modulus j 7]
    have tab : ∀ x : Fin 14, let r:=x.val*((x.val+1)%14)%14/2; r≠2 ∧ r≠4 := by decide
    exact tab ⟨j%14,Nat.mod_lt _ (by decide)⟩
  have h13 : tri j%13≠12 := by
    rw [tri_modulus j 13]
    have tab : ∀ x : Fin 26, x.val*((x.val+1)%26)%26/2≠12 := by decide
    exact tab ⟨j%26,Nat.mod_lt _ (by decide)⟩
  omega

private theorem powers_of_ten (r : Nat) : (∃ j, 10^r=tri j) ↔ r=0 ∨ r=1 := by
  constructor
  · rintro ⟨j,h⟩
    cases r with
    | zero => exact Or.inl rfl
    | succ r =>
      cases r with
      | zero => exact Or.inr rfl
      | succ r =>
        exfalso
        have short := short_obstruction j
        cases r with
        | zero => exact short.1 h.symm
        | succ r =>
          cases r with
          | zero => exact short.2.1 h.symm
          | succ r =>
            cases r with
            | zero => exact short.2.2 h.symm
            | succ r =>
              apply A087597.RationalCenters.triangular_decimal_obstruction r 1 0 j
                (by decide) (by decide) (by decide)
              simpa [tri] using h.symm
  · rintro (rfl|rfl)
    · exact ⟨1,by decide⟩
    · exact ⟨4,by decide⟩

theorem six_complete (k : Nat) (hk : 0<k) :
    (∃ j, difference (tri (rep 6 k))=tri j) ↔ k=1 ∨ k=2 := by
  cases k with
  | zero => omega
  | succ k => rw [six_output,powers_of_ten]; omega

private theorem nine_word (k : Nat) :
    tri (rep 9 (k+2))=appendRun 0 (k+1) (10*appendRun 9 (k+1) 4+5) := by
  let R := rep 1 k
  have hp : 10^(k+1)=90*R+10 := by rw [Nat.pow_succ,rep_power]; dsimp [R]; omega
  have id9 : rep 9 (k+1)=90*R+9 := by rw [rep,rep_factor 9 k]; dsimp [R]; omega
  have id0 : rep 0 (k+1)=0 := by rw [rep_factor, Nat.zero_mul]
  change (10*rep 9 (k+1)+9)*(10*rep 9 (k+1)+9+1)/2 = _
  rw [id9,append_value,append_value,hp,id0,id9]
  have e : (10*(90*R+9)+9)*(10*(90*R+9)+9+1) =
      2*((90*R+10)*(10*((90*R+10)*4+(90*R+9))+5)+0) := by grind
  omega

private theorem ten_power_mod_three (k : Nat) : 10^k%3=1 := by
  induction k with
  | zero => decide
  | succ k ih => rw [Nat.pow_succ,Nat.mul_mod,ih]

private theorem nine_bad (k : Nat) : difference (tri (rep 9 (k+2)))%3=2 := by
  rw [nine_word]
  have xs : ∀ d k n, appendRun d (k+1) n=appendRun d k (10*n+d) := by
    intro d k n
    induction k with
    | zero => rfl
    | succ k ih =>
      change 10*appendRun d (k+1) n+d=10*appendRun d k (10*n+d)+d
      rw [ih]
  have mid : difference (appendRun 9 (k+1) 4)=10^k*5 := by
    rw [xs,run_difference 9 k 49 (by decide) (by decide) (by decide)]
    have eq : difference 49=5 := by
      rw [difference.eq_def, dif_neg (by decide)]
      change gap 9 4 + 10*difference 4 = 5
      rw [difference.eq_def, dif_pos (by decide)]; decide
    rw [eq]
  let N:=appendRun 9 (k+1) 4
  have pos : 0<N := by dsimp [N]; rw [appendRun]; omega
  have last : N%10=9 := by dsimp [N]; rw [appendRun]; omega
  have mid' : difference N=10^k*5 := mid
  change difference (appendRun 0 (k+1) (10*N+5))%3=2
  rw [xs]
  rw [run_difference 0 k _ (by omega) (by decide) (by omega)]
  rw [difference_digit (10*N+5) 0 (by omega) (by decide)]
  rw [show (10*N+5)%10=5 by omega,difference_digit N 5 pos (by decide),last,mid']
  have g1 : gap 0 5=5 := by decide
  have g2 : gap 5 9=4 := by decide
  rw [g1,g2]
  have hout : (5+10*(4+10*(10^k*5)))%3=2 := by
    have := ten_power_mod_three k
    omega
  simpa only [ten_power_mod_three,hout] using
    Nat.mul_mod (10^k) (5+10*(4+10*(10^k*5))) 3

theorem nine_complete (k : Nat) (hk : 0<k) :
    (∃ j, difference (tri (rep 9 k))=tri j) ↔ k=1 := by
  constructor
  · rintro ⟨j,h⟩
    cases k with
    | zero => omega
    | succ k =>
      cases k with
      | zero => rfl
      | succ k =>
        have z:=nine_bad k
        rw [h] at z
        rw [tri_modulus j 3] at z
        have tab : ∀ x : Fin 6, x.val*((x.val+1)%6)%6/2≠2 := by decide
        exact False.elim (tab ⟨j%6,Nat.mod_lt _ (by decide)⟩ z)
  · rintro rfl
    refine ⟨1,?_⟩
    change difference 45=1
    rw [difference.eq_def, dif_neg (by decide)]
    change gap 5 4+10*difference 4=1
    rw [difference.eq_def,dif_pos (by decide)]; decide

#print axioms six_output
#print axioms six_complete
#print axioms nine_complete
end A087597.W125.TerminalDigits
