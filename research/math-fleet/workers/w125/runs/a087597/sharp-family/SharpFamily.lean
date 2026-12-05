import Init

namespace A087597.SharpFamily

private theorem five_cancel {a b : Nat} (ha : ¬5 ∣ a) (h : 5 ∣ a*b) : 5 ∣ b := by
  have hab := Nat.mod_eq_zero_of_dvd h
  rw [Nat.mul_mod] at hab
  have htable : ∀ (i j : Fin 5), (i.val*j.val)%5=0 → i.val=0 ∨ j.val=0 := by decide
  have h' := htable ⟨a%5,Nat.mod_lt a (by decide)⟩ ⟨b%5,Nat.mod_lt b (by decide)⟩ hab
  exact Nat.dvd_of_mod_eq_zero (h'.resolve_left (fun hz => ha (Nat.dvd_of_mod_eq_zero hz)))

private theorem five_pow_cancel (k a b : Nat) (ha : ¬5 ∣ a) (h : 5^k ∣ a*b) :
    5^k ∣ b := by
  induction k generalizing b with
  | zero => simp
  | succ k ih =>
    obtain ⟨u,hu⟩ := h
    rw [Nat.pow_succ] at hu
    have h5 : 5 ∣ a*b := ⟨5^k*u, by simpa only [Nat.mul_assoc, Nat.mul_left_comm,
      Nat.mul_comm] using hu⟩
    obtain ⟨v,hv⟩ := five_cancel ha h5
    subst b
    have hcancel : a*v=5^k*u := by
      apply Nat.mul_left_cancel (n:=5) (by decide)
      simpa only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using hu
    obtain ⟨s,hs⟩ := ih v ⟨u,hcancel⟩
    exact ⟨s, by rw [hs,Nat.pow_succ]; simp only [Nat.mul_left_comm,Nat.mul_comm]⟩

private theorem consecutive_split (k j : Nat) (h : 5^k ∣ j*(j+1)) :
    5^k ∣ j ∨ 5^k ∣ j+1 := by
  by_cases hj : 5 ∣ j
  · left
    have hsucc : ¬5 ∣ j+1 := by omega
    apply five_pow_cancel k (j+1) j hsucc
    simpa only [Nat.mul_comm] using h
  · exact Or.inr (five_pow_cancel k j (j+1) hj h)

private theorem separated (r : Nat) : 3*2^(r+2)+1 < 5^(r+2) := by
  induction r with
  | zero => decide
  | succ r ih =>
    rw [show r+1+2=(r+2)+1 by omega, Nat.pow_succ 2 (r+2), Nat.pow_succ 5 (r+2)]
    omega

private theorem double_triangular (j : Nat) : 2*(j*(j+1)/2)=j*(j+1) := by
  have h2 : (j*(j+1))%2=0 := by
    rw [Nat.mul_mod,Nat.add_mod]
    have hj : j%2=0 ∨ j%2=1 := by omega
    rcases hj with h | h <;> simp [h]
  omega

/-- Among the values 15·10^r, only the first is triangular. -/
theorem triangular_fifteen_pow_ten (r : Nat) :
    (∃ j : Nat, 15*10^r=j*(j+1)/2) ↔ r=0 := by
  constructor
  · rintro ⟨j,h⟩
    cases r with
    | zero => rfl
    | succ s =>
      exfalso
      have heq : j*(j+1) = (3*2^(s+2))*5^(s+2) := by
        rw [← double_triangular j, ← h, Nat.mul_assoc 3, ← Nat.mul_pow 2 5]
        change 2*(15*10^(s+1))=3*10^(s+2)
        rw [show s+2=(s+1)+1 by omega,Nat.pow_succ 10 (s+1)]
        omega
      have hd : 5^(s+2) ∣ j*(j+1) := ⟨3*2^(s+2), by simpa only [Nat.mul_comm] using heq⟩
      have hj : 0<j := by
        cases j with
        | zero =>
          have hp := Nat.pow_pos (n:=s+1) (by decide : 0<10)
          simp at h
          omega
        | succ n => omega
      have hlarge : 5^(s+2) ≤ j+1 := by
        rcases consecutive_split (s+2) j hd with h1 | h2
        · exact Nat.le_succ_of_le (Nat.le_of_dvd hj h1)
        · exact Nat.le_of_dvd (by omega) h2
      have hsep := separated s
      have hfirst : 3*2^(s+2)<j := by omega
      have hlt := Nat.mul_lt_mul_of_pos_right hfirst (Nat.pow_pos (n:=s+2) (by decide : 0<5))
      have hle := Nat.mul_le_mul (Nat.le_refl j) hlarge
      omega
  · rintro rfl
    exact ⟨5,by decide⟩

#print axioms triangular_fifteen_pow_ten

end A087597.SharpFamily
