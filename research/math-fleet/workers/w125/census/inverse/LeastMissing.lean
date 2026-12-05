import TerminalDigits

namespace A087597.W125.LeastMissing

open A087597.W125.TerminalDigits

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

private theorem tri_mod (n k : Nat) :
    tri n % k = ((n%(2*k))*((n%(2*k)+1)%(2*k))%(2*k))/2 := by
  have h : (n+1)%(2*k) = (n%(2*k)+1)%(2*k) := by
    rw [Nat.add_mod n 1, Nat.add_mod (n%(2*k)) 1, Nat.mod_mod]
  unfold tri
  rw [← Nat.mod_mul_right_div_self, Nat.mul_mod, h]

private theorem double_triangular (j : Nat) : 2*(j*(j+1)/2)=j*(j+1) := by
  have h2 : (j*(j+1))%2=0 := by
    rw [Nat.mul_mod,Nat.add_mod]
    have hj : j%2=0 ∨ j%2=1 := by omega
    rcases hj with h | h <;> simp [h]
  omega

private theorem zero_rep (x : Nat) (_hx : 0<x) (hz : difference x=0) :
    ∃ h, 0<h ∧ x=rep (x%10) h := by
  by_cases small : x<10
  · exact ⟨1, by decide, by simp [rep, Nat.mod_eq_of_lt small]⟩
  · rw [difference.eq_def, dif_neg small] at hz
    have e : x%10=x/10%10 := by unfold gap at hz; omega
    obtain ⟨h,hh,H⟩ := zero_rep (x/10) (by omega) (by omega)
    refine ⟨h+1, by omega, ?_⟩
    rw [rep, e, ← H]
    omega
termination_by x
decreasing_by exact Nat.div_lt_self _hx (by decide)

private theorem peel (x d : Nat) (hd : 0<d) (h : difference x=d) :
    10≤x ∧ gap (x%10) (x/10%10)=d%10 ∧ difference (x/10)=d/10 := by
  by_cases small : x<10
  · rw [difference.eq_def, dif_pos small] at h
    omega
  · rw [difference.eq_def, dif_neg small] at h
    have size : gap (x%10) (x/10%10)<10 := by unfold gap; omega
    omega

theorem four_words (x : Nat) (h : difference x=28) :
    ∃ t, 0<t ∧ (x=100*rep 2 t+8 ∨ x=100*rep 3 t+19 ∨
                x=100*rep 6 t+80 ∨ x=100*rep 7 t+91) := by
  obtain ⟨_,h8,h2⟩ := peel x 28 (by decide) h
  obtain ⟨hy,hg,hz⟩ := peel (x/10) 2 (by decide) h2
  obtain ⟨t,ht,word⟩ := zero_rep (x/10/10) (by omega) hz
  refine ⟨t,ht,?_⟩
  have table : ∀ a b c : Fin 10, gap a.val b.val=8 → gap b.val c.val=2 →
      (c.val=2 ∧ b.val=0 ∧ a.val=8) ∨ (c.val=3 ∧ b.val=1 ∧ a.val=9) ∨
      (c.val=6 ∧ b.val=8 ∧ a.val=0) ∨ (c.val=7 ∧ b.val=9 ∧ a.val=1) := by decide
  have poss := table ⟨x%10, Nat.mod_lt _ (by decide)⟩
    ⟨x/10%10, Nat.mod_lt _ (by decide)⟩ ⟨x/10/10%10, Nat.mod_lt _ (by decide)⟩ h8 hg
  rcases poss with ⟨c,b,a⟩|⟨c,b,a⟩|⟨c,b,a⟩|⟨c,b,a⟩
  all_goals
    change x/10/10%10 = _ at c
    change x/10%10 = _ at b
    change x%10 = _ at a
    rw [c] at word
    omega

private theorem separated (s : Nat) : 56*2^(s+5)+62<5^(s+5) := by
  induction s with
  | zero => decide
  | succ s ih =>
    rw [show s+1+5=(s+5)+1 by omega, Nat.pow_succ 2 (s+5), Nat.pow_succ 5 (s+5)]
    omega

private theorem no_factors (s a : Nat) (pos : 0<a)
    (eq : a*(a+62)=(56*2^(s+5))*5^(s+5)) : False := by
  have dv : 5^(s+5) ∣ a*(a+62) :=
    ⟨56*2^(s+5), by simpa only [Nat.mul_comm] using eq⟩
  have big : 5^(s+5) ≤ a+62 := by
    by_cases ha : 5 ∣ a
    · have hn : ¬5 ∣ a+62 := by omega
      have hh : 5^(s+5) ∣ a := five_pow_cancel _ (a+62) a hn (by simpa [Nat.mul_comm] using dv)
      have := Nat.le_of_dvd pos hh
      omega
    · exact Nat.le_of_dvd (by omega) (five_pow_cancel _ a (a+62) ha dv)
  have sep := separated s
  have small : 56*2^(s+5)<a := by omega
  have lt := Nat.mul_lt_mul_of_pos_right small (Nat.pow_pos (n:=s+5) (by decide : 0<5))
  have le := Nat.mul_le_mul (Nat.le_refl a) big
  omega

private theorem rep7 (t : Nat) : 9*rep 7 t+7=7*10^t := by
  induction t with
  | zero => decide
  | succ t ih => rw [rep,Nat.pow_succ]; omega

private theorem rep6 (t : Nat) : rep 6 t%3=0 := by
  induction t with
  | zero => decide
  | succ t ih => rw [rep]; omega

private theorem lies_between (a n x : Nat) (lo : tri a<x) (hi : x<tri (a+1)) :
    tri n≠x := by
  have mono : ∀ i j, i≤j → tri i≤tri j := by
    intro i j hj
    apply Nat.div_le_div_right
    exact Nat.mul_le_mul hj (Nat.add_le_add_right hj 1)
  by_cases h : n≤a
  · have := mono n a h
    omega
  · have := mono (a+1) n (by omega)
    omega

private theorem seven_family (t n : Nat) (hp : 0<t) :
    tri n≠100*rep 7 t+91 := by
  intro eq
  cases t with
  | zero => omega
  | succ t =>
    cases t with
    | zero => exact lies_between 39 n _ (by decide) (by decide) eq
    | succ t =>
      cases t with
      | zero => exact lies_between 124 n _ (by decide) (by decide) eq
      | succ s =>
        have hn : 5≤n := by
          by_cases h : n≤4
          · have upper := Nat.mul_le_mul h (show n+1≤5 by omega)
            unfold tri at eq
            omega
          · omega
        obtain ⟨r,hr⟩ : ∃ r,n=r+5 := ⟨n-5,by omega⟩
        subst n
        apply no_factors s (6*r+2) (by omega)
        change tri (r+5)=100*rep 7 (s+3)+91 at eq
        have dbl := double_triangular (r+5)
        change 2*tri (r+5)=(r+5)*(r+5+1) at dbl
        rw [eq] at dbl
        have digits := rep7 (s+3)
        rw [Nat.mul_assoc 56, ← Nat.mul_pow 2 5]
        change (6*r+2)*(6*r+64)=56*10^(s+5)
        rw [show s+5=(s+3)+2 by omega, Nat.pow_add]
        have quad : (6*r)*(6*r)=36*(r*r) := Nat.mul_mul_mul_comm 6 r 6 r
        simp only [Nat.mul_add,Nat.add_mul,Nat.mul_one] at dbl
        simp only [Nat.add_mul,Nat.mul_add,quad]
        omega

theorem missing (n : Nat) : difference (tri n) ≠ tri 7 := by
  intro eq
  obtain ⟨t,hp,w⟩ := four_words (tri n) eq
  rcases w with w|w|w|w
  · have bad : tri n%25≠8 := by
      rw [tri_mod]
      have tab : ∀ t : Fin 50, (t.val*((t.val+1)%50)%50)/2≠8 := by decide
      exact tab ⟨n%50,Nat.mod_lt _ (by decide)⟩
    omega
  · have bad : tri n%5≠4 := by
      rw [tri_mod]
      have tab : ∀ t : Fin 10, (t.val*((t.val+1)%10)%10)/2≠4 := by decide
      exact tab ⟨n%10,Nat.mod_lt _ (by decide)⟩
    omega
  · have bad : tri n%3≠2 := by
      rw [tri_mod]
      have tab : ∀ t : Fin 6, (t.val*((t.val+1)%6)%6)/2≠2 := by decide
      exact tab ⟨n%6,Nat.mod_lt _ (by decide)⟩
    have := rep6 t
    omega
  · exact seven_family t n hp w

private def bounded : Nat → Nat → Nat
  | 0, _ => 0
  | k+1, n => if n<10 then 0 else gap (n%10) (n/10%10) + 10*bounded k (n/10)

private theorem bounded_eq (k n : Nat) (h : n<10^k) : bounded k n = difference n := by
  induction k generalizing n with
  | zero =>
    have hn : n=0 := by simpa using h
    subst n
    rw [difference.eq_def, dif_pos (by decide : 0<10)]
    rfl
  | succ k ih =>
    rw [bounded, difference.eq_def]
    by_cases hs : n<10
    · simp [hs]
    · simp only [if_neg hs, dif_neg hs]
      have hdiv : n/10<10^k := by
        rw [Nat.pow_succ] at h
        omega
      rw [ih _ hdiv]

theorem least_missing :
    (∀ n, difference (tri n)≠tri 7) ∧
    ∀ j, j<7 → ∃ n, difference (tri n)=tri j := by
  refine ⟨missing,?_⟩
  intro j hj
  have h : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 := by omega
  rcases h with h|h|h|h|h|h|h <;> subst j
  · exact ⟨0,by rw [← bounded_eq 5 _ (by decide)]; decide⟩
  · exact ⟨4,by rw [← bounded_eq 5 _ (by decide)]; decide⟩
  · exact ⟨8,by rw [← bounded_eq 5 _ (by decide)]; decide⟩
  · exact ⟨7,by rw [← bounded_eq 5 _ (by decide)]; decide⟩
  · exact ⟨66,by rw [← bounded_eq 5 _ (by decide)]; decide⟩
  · exact ⟨14,by rw [← bounded_eq 5 _ (by decide)]; decide⟩
  · exact ⟨30,by rw [← bounded_eq 5 _ (by decide)]; decide⟩

#print axioms four_words
#print axioms missing
#print axioms least_missing

end A087597.W125.LeastMissing
