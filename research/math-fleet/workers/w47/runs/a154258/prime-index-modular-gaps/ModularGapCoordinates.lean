import ModularGapArithmetic

set_option autoImplicit false
set_option maxRecDepth 20000

namespace A154258.ModularGap.Bands

open Nat

def inside (M z lo hi : ℕ) : Prop := lo*M ≤ 10000*z ∧ 10000*z ≤ hi*M

theorem consecutive_ratio (n : ℕ) : inside (fib (n+11)) (fib (n+10)) 6179 6182 := by
  induction n with
  | zero => unfold inside; decide
  | succ n ih =>
    obtain ⟨hl,hu⟩ := ih
    have hf : fib (n+12)=fib (n+10)+fib (n+11) := Nat.fib_add_two
    change 6179*fib (n+12)≤10000*fib (n+11) ∧ 10000*fib (n+11)≤6182*fib (n+12)
    omega

theorem ordinary_bands (n : ℕ) :
    inside (fib (n+11)) (fib (n+10)) 6179 6182 ∧
    inside (fib (n+11)) (fib (n+9)) 3818 3821 ∧
    inside (fib (n+11)) (fib (n+8)) 2358 2364 ∧
    inside (fib (n+11)) (fib (n+7)) 1454 1463 ∧
    inside (fib (n+11)) (fib (n+6)) 895 910 ∧
    inside (fib (n+11)) (fib (n+5)) 544 568 := by
  obtain ⟨hl,hu⟩ := consecutive_ratio n
  have h9 : fib (n+11)=fib (n+9)+fib (n+10) := Nat.fib_add_two
  have h8 : fib (n+10)=fib (n+8)+fib (n+9) := Nat.fib_add_two
  have h7 : fib (n+9)=fib (n+7)+fib (n+8) := Nat.fib_add_two
  have h6 : fib (n+8)=fib (n+6)+fib (n+7) := Nat.fib_add_two
  have h5 : fib (n+7)=fib (n+5)+fib (n+6) := Nat.fib_add_two
  unfold inside
  omega

theorem square_band (b z M nlo nhi dlo dhi blo bhi : ℕ)
    (hnlo : nlo*b ≤ 10000*z) (hnhi : 10000*z ≤ nhi*b)
    (hdlo : dlo*b^2 ≤ 10000^2*M) (hdhi : 10000^2*M ≤ dhi*b^2)
    (hlo : blo*dhi ≤ 10000*nlo^2) (hhi : 10000*nhi^2 ≤ bhi*dlo) :
    inside M (z^2) blo bhi := by
  constructor
  · refine Nat.le_of_mul_le_mul_left (c:=10000^2) ?_ (by decide)
    calc
      10000^2*(blo*M) = blo*(10000^2*M) := by ring
      _ ≤ blo*(dhi*b^2) := Nat.mul_le_mul_left _ hdhi
      _ = (blo*dhi)*b^2 := by ring
      _ ≤ (10000*nlo^2)*b^2 := Nat.mul_le_mul_right _ hlo
      _ = 10000*(nlo*b)^2 := by ring
      _ ≤ 10000*(10000*z)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hnlo 2)
      _ = 10000^2*(10000*z^2) := by ring
  · refine Nat.le_of_mul_le_mul_left (c:=10000^2) ?_ (by decide)
    calc
      10000^2*(10000*z^2) = 10000*(10000*z)^2 := by ring
      _ ≤ 10000*(nhi*b)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hnhi 2)
      _ = (10000*nhi^2)*b^2 := by ring
      _ ≤ (bhi*dlo)*b^2 := Nat.mul_le_mul_right _ hhi
      _ = bhi*(dlo*b^2) := by ring
      _ ≤ bhi*(10000^2*M) := Nat.mul_le_mul_left _ hdlo
      _ = 10000^2*(bhi*M) := by ring

theorem odd_denominators {b x : ℕ} (hl : 6179*b ≤ 10000*x) (hu : 10000*x ≤ 6182*b) :
    (10000^2+16179^2)*b^2 ≤ 10000^2*(b^2+(b+x)^2) ∧
    10000^2*(b^2+(b+x)^2) ≤ (10000^2+16182^2)*b^2 := by
  have ha : 16179*b ≤ 10000*(b+x) := by omega
  have hb : 10000*(b+x) ≤ 16182*b := by omega
  constructor
  · calc
      _ = (10000*b)^2+(16179*b)^2 := by ring
      _ ≤ (10000*b)^2+(10000*(b+x))^2 := Nat.add_le_add_left (Nat.pow_le_pow_left ha 2) _
      _ = _ := by ring
  · calc
      _ = (10000*b)^2+(10000*(b+x))^2 := by ring
      _ ≤ (10000*b)^2+(16182*b)^2 := Nat.add_le_add_left (Nat.pow_le_pow_left hb 2) _
      _ = _ := by ring

theorem even_denominators {b x : ℕ} (hl : 6179*b ≤ 10000*x) (hu : 10000*x ≤ 6182*b) :
    (10000*(10000+2*6179))*b^2 ≤ 10000^2*(b*(b+2*x)) ∧
    10000^2*(b*(b+2*x)) ≤ (10000*(10000+2*6182))*b^2 := by
  have ha : (10000+2*6179)*b ≤ 10000*(b+2*x) := by omega
  have hb : 10000*(b+2*x) ≤ (10000+2*6182)*b := by omega
  constructor
  · calc
      _ = (10000*b)*((10000+2*6179)*b) := by ring
      _ ≤ (10000*b)*(10000*(b+2*x)) := Nat.mul_le_mul_left _ ha
      _ = _ := by ring
  · calc
      _ = (10000*b)*(10000*(b+2*x)) := by ring
      _ ≤ (10000*b)*((10000+2*6182)*b) := Nat.mul_le_mul_left _ hb
      _ = _ := by ring

theorem fibonacci_moduli (n : ℕ) :
    fib (2*(n+11)+1) = fib (n+11)^2+(fib (n+11)+fib (n+10))^2 ∧
    fib (2*(n+11)) = fib (n+11)*(fib (n+11)+2*fib (n+10)) := by
  have hf : fib (n+12)=fib (n+10)+fib (n+11) := Nat.fib_add_two
  constructor
  · rw [Nat.fib_two_mul_add_one,hf]
    ring
  · rw [Nat.fib_two_mul,hf]
    congr 1
    omega

theorem odd_square_bands (n : ℕ) :
    inside (fib (2*(n+11)+1)) (fib (n+11)^2) 2760 2768 ∧
    inside (fib (2*(n+11)+1)) (fib (n+10)^2) 1052 1060 ∧
    inside (fib (2*(n+11)+1)) (fib (n+9)^2) 400 408 ∧
    ∀ j ≤ n+8, inside (fib (2*(n+11)+1)) (fib j^2) 0 157 := by
  obtain ⟨h1,h2,h3,_⟩ := ordinary_bands n
  obtain ⟨dl,du⟩ := odd_denominators h1.1 h1.2
  have hm := (fibonacci_moduli n).1
  rw [←hm] at dl du
  refine ⟨?_,?_,?_,?_⟩
  · exact square_band (fib (n+11)) (fib (n+11)) (fib (2*(n+11)+1)) 10000 10000 (10000^2+16179^2) (10000^2+16182^2) 2760 2768 le_rfl le_rfl dl du (by decide) (by decide)
  · exact square_band (fib (n+11)) (fib (n+10)) (fib (2*(n+11)+1)) 6179 6182 (10000^2+16179^2) (10000^2+16182^2) 1052 1060 h1.1 h1.2 dl du (by decide) (by decide)
  · exact square_band (fib (n+11)) (fib (n+9)) (fib (2*(n+11)+1)) 3818 3821 (10000^2+16179^2) (10000^2+16182^2) 400 408 h2.1 h2.2 dl du (by decide) (by decide)
  · intro j hj
    have ht := Nat.mul_le_mul_left 10000 (Nat.fib_mono hj)
    exact square_band (fib (n+11)) (fib j) (fib (2*(n+11)+1)) 0 2364 (10000^2+16179^2) (10000^2+16182^2) 0 157 (by omega) (ht.trans h3.2) dl du (by decide) (by decide)

theorem even_square_bands (n : ℕ) :
    inside (fib (2*(n+11))) (fib (n+11)^2) 4468 4476 ∧
    inside (fib (2*(n+11))) (fib (n+10)^2) 1704 1712 ∧
    inside (fib (2*(n+11))) (fib (n+9)^2) 648 657 ∧
    ∀ j ≤ n+8, inside (fib (2*(n+11))) (fib j^2) 0 253 := by
  obtain ⟨h1,h2,h3,_⟩ := ordinary_bands n
  obtain ⟨dl,du⟩ := even_denominators h1.1 h1.2
  have hm := (fibonacci_moduli n).2
  rw [←hm] at dl du
  refine ⟨?_,?_,?_,?_⟩
  · exact square_band (fib (n+11)) (fib (n+11)) (fib (2*(n+11))) 10000 10000 (10000*(10000+2*6179)) (10000*(10000+2*6182)) 4468 4476 le_rfl le_rfl dl du (by decide) (by decide)
  · exact square_band (fib (n+11)) (fib (n+10)) (fib (2*(n+11))) 6179 6182 (10000*(10000+2*6179)) (10000*(10000+2*6182)) 1704 1712 h1.1 h1.2 dl du (by decide) (by decide)
  · exact square_band (fib (n+11)) (fib (n+9)) (fib (2*(n+11))) 3818 3821 (10000*(10000+2*6179)) (10000*(10000+2*6182)) 648 657 h2.1 h2.2 dl du (by decide) (by decide)
  · intro j hj
    have ht := Nat.mul_le_mul_left 10000 (Nat.fib_mono hj)
    exact square_band (fib (n+11)) (fib j) (fib (2*(n+11))) 0 2364 (10000*(10000+2*6179)) (10000*(10000+2*6182)) 0 253 (by omega) (ht.trans h3.2) dl du (by decide) (by decide)

#print axioms consecutive_ratio
#print axioms ordinary_bands
#print axioms odd_square_bands
#print axioms even_square_bands

end A154258.ModularGap.Bands
