import FiveOffsets

set_option autoImplicit false

namespace A154258.Five

open Nat

theorem fib_ratio {s u : ℕ} (hs : 2≤s) (hlt : s<u) : 3*fib s ≤ 2*fib u := by
  have hm := @Nat.fib_le_fib_succ (s-2)
  have hs0 := @Nat.fib_add_two (s-2)
  have hs1 := @Nat.fib_add_two (s-1)
  rw [show s-2+1=s-1 by omega] at hm
  rw [show s-2+2=s by omega, show s-2+1=s-1 by omega] at hs0
  rw [show s-1+2=s+1 by omega, show s-1+1=s by omega] at hs1
  have hu := Nat.fib_mono (show s+1≤u by omega)
  omega

theorem major_indices_close {x s u : ℕ} (hx : 1000≤x) (hs : 2≤s)
    (major : x≤2*fib s) (cap : fib u≤x+4) : u≤s+1 := by
  by_contra! h
  have h1 := fib_ratio hs (show s<s+1 by omega)
  have h2 := @Nat.fib_add_two s
  have h3 := Nat.fib_mono (show s+2≤u by omega)
  omega

theorem square_index_close {x s u : ℕ} (hx : 1000≤x) (hs : 2≤s)
    (major : x≤2*fib s^2) (cap : fib u^2≤x+4) : u≤s := by
  by_contra! h
  have ratio := fib_ratio hs h
  have square_ratio : 9*fib s^2≤4*fib u^2 := by
    nlinarith [Nat.mul_le_mul ratio ratio]
  omega

theorem nearby_squares {a b : ℕ} (a_pos : 0<a) (lt : a^2<b^2)
    (near : b^2≤a^2+4) : a=1 ∧ b=2 := by
  have ab : a+1≤b := by
    by_contra! bad
    have cmp := Nat.mul_le_mul (show b≤a by omega) (show b≤a by omega)
    nlinarith
  have sq := Nat.mul_le_mul ab ab
  have linear : 2*a+1≤4 := by nlinarith
  have a_le : a≤1 := by omega
  have ha : a=1 := by omega
  have hb : b≤2 := by
    by_contra! bad
    have bound := Nat.mul_le_mul (show 3≤b by omega) (show 3≤b by omega)
    subst a
    nlinarith
  exact ⟨ha,by omega⟩

theorem repeat_row {x a i j b c : ℕ} (hij : i<j) (hj : j<5) (hb : 0<b)
    (ri : a+b^2=x+i) (rj : a+c^2=x+j) : b=1 ∧ c=2 := by
  exact nearby_squares hb (by omega) (by omega)

theorem no_three_in_row {x a i j k b c d : ℕ} (hi : i<j) (hj : j<k) (hk : k<5)
    (hb : 0<b) (hc : 0<c) (ri : a+b^2=x+i) (rj : a+c^2=x+j)
    (rk : a+d^2=x+k) : False := by
  have h1 := repeat_row hi (show j<5 by omega) hb ri rj
  have h2 := repeat_row hj hk hc rj rk
  omega

theorem close_high_indices {x s u : ℕ} (hx : 1000≤x) (hs : 2≤s) (hu : 2≤u)
    (hslo : x≤fib s+4) (hsup : fib s≤x+4)
    (hulo : x≤fib u+4) (huup : fib u≤x+4) : s=u := by
  by_contra! ne
  by_cases h : s<u
  · have := fib_ratio hs h
    omega
  · have := fib_ratio hu (show u<s by omega)
    omega

theorem four_labels {a b c d : ℕ}
    (close : ∀ i ∈ [a,b,c,d], ∀ j ∈ [a,b,c,d], i≤j+1)
    (abc : ¬(a=b ∧ b=c)) (abd : ¬(a=b ∧ b=d))
    (acd : ¬(a=c ∧ c=d)) (bcd : ¬(b=c ∧ c=d))
    (ab_cd : a=b → c=d → a=c) (ac_bd : a=c → b=d → a=b)
    (ad_bc : a=d → b=c → a=b) : False := by
  have ab := close a (by simp) b (by simp)
  have ba := close b (by simp) a (by simp)
  have ac := close a (by simp) c (by simp)
  have ca := close c (by simp) a (by simp)
  have ad := close a (by simp) d (by simp)
  have da := close d (by simp) a (by simp)
  have bc := close b (by simp) c (by simp)
  have cb := close c (by simp) b (by simp)
  have bd := close b (by simp) d (by simp)
  have db := close d (by simp) b (by simp)
  have cd := close c (by simp) d (by simp)
  have dc := close d (by simp) c (by simp)
  by_cases hab : a=b
  · have hac : a≠c := fun h => abc ⟨hab,hab.symm.trans h⟩
    have had : a≠d := fun h => abd ⟨hab,hab.symm.trans h⟩
    have hcd : c=d := by omega
    exact hac (ab_cd hab hcd)
  · have hc : c=a ∨ c=b := by omega
    have hd : d=a ∨ d=b := by omega
    rcases hc with hca|hcb <;> rcases hd with hda|hdb
    · exact acd ⟨hca.symm,hca.trans hda.symm⟩
    · exact hab (ac_bd hca.symm hdb.symm)
    · exact hab (ad_bc hda.symm hcb.symm)
    · exact bcd ⟨hcb.symm,hcb.trans hdb.symm⟩

/-- At most one of the five positions may fail P. Four ordered positions therefore satisfy it. -/
theorem select_four (P : ℕ → Prop)
    (pair : ∀ i j, i<j → j<5 → P i ∨ P j)
    (no_four : ∀ a b c d, a<b → b<c → c<d → d<5 → P a → P b → P c → P d → False) : False := by
  classical
  by_cases a : P 0
  · by_cases b : P 1
    · by_cases c : P 2
      · by_cases d : P 3
        · exact no_four 0 1 2 3 (by decide) (by decide) (by decide) (by decide) a b c d
        · exact no_four 0 1 2 4 (by decide) (by decide) (by decide) (by decide) a b c
            ((pair 3 4 (by decide) (by decide)).resolve_left d)
      · exact no_four 0 1 3 4 (by decide) (by decide) (by decide) (by decide) a b
          ((pair 2 3 (by decide) (by decide)).resolve_left c)
          ((pair 2 4 (by decide) (by decide)).resolve_left c)
    · exact no_four 0 2 3 4 (by decide) (by decide) (by decide) (by decide) a
        ((pair 1 2 (by decide) (by decide)).resolve_left b)
        ((pair 1 3 (by decide) (by decide)).resolve_left b)
        ((pair 1 4 (by decide) (by decide)).resolve_left b)
  · exact no_four 1 2 3 4 (by decide) (by decide) (by decide) (by decide)
      ((pair 0 1 (by decide) (by decide)).resolve_left a)
      ((pair 0 2 (by decide) (by decide)).resolve_left a)
      ((pair 0 3 (by decide) (by decide)).resolve_left a)
      ((pair 0 4 (by decide) (by decide)).resolve_left a)

#print axioms square_index_close
#print axioms no_three_in_row
#print axioms four_labels
#print axioms select_four

end A154258.Five
