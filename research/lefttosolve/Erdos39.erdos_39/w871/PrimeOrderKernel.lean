module
prelude
public import Init.Data.Nat.Gcd
public import Init.Data.Nat.Dvd
public import Init.Data.Nat.Lemmas
public import Init.Data.Int.Pow
public import Init.RCases
public import Init.ByCases
public import Init.Omega

public section

namespace Erdos39.PrimeOrderKernel

/-- Divisor formulation shared with the two-lift endpoint theorem. -/
abbrev PrimeDivisors (n : Nat) : Prop := ∀ d : Nat, d∣n → d=1 ∨ d=n

private theorem no_injection (n : Nat) (f : Nat → Nat)
    (hb : ∀ i, i≤n → f i<n)
    (hi : ∀ i j, i≤n → j≤n → f i=f j → i=j) : False := by
  induction n generalizing f with
  | zero => exact Nat.not_lt_zero _ (hb 0 (Nat.le_refl _))
  | succ n ih =>
    let g := fun i => if f i=n then f (n+1) else f i
    have hlast (i : Nat) (h : i≤n) : f i≠f (n+1) := by
      intro he
      have := hi i (n+1) (by omega) (by omega) he
      omega
    apply ih g
    · intro i hs
      have hl := hlast i hs
      have h₁ := hb i (by omega)
      have h₂ := hb (n+1) (by omega)
      by_cases h : f i=n <;> simp only [g, h, if_true, if_false] <;> omega
    · intro i j h₁ h₂ hval
      have hl := hlast i h₁
      have hr := hlast j h₂
      apply hi i j (by omega) (by omega)
      by_cases a : f i=n <;> by_cases b : f j=n <;>
        simp only [g, a, b, if_true, if_false] at hval <;> omega

private theorem product_of_one {a b d : Nat} (ha : a%d=1) :
    (a*b)%d=b%d := by
  rw [Nat.mul_mod, ha, Nat.one_mul, Nat.mod_mod]

private theorem gcd_period {a d : Nat} (hd : 1<d) (m n : Nat)
    (hm : a^m%d=1) (hn : a^n%d=1) : a^(Nat.gcd m n)%d=1 := by
  induction m, n using Nat.gcd.induction with
  | H0 n => simpa only [Nat.gcd_zero_left] using hn
  | H1 m n _ ih =>
    rw [Nat.gcd_rec]
    apply ih _ hm
    have hpart : (a^m)^(n/m)%d=1 := by
      rw [Nat.pow_mod, hm, Nat.one_pow]
      exact Nat.mod_eq_of_lt hd
    have hsplit := Nat.mod_add_div n m
    rw [Nat.add_comm] at hsplit
    calc
      a^(n%m)%d = ((a^m)^(n/m)*a^(n%m))%d := (product_of_one hpart).symm
      _ = a^n%d := by rw [← Nat.pow_mul, ← Nat.pow_add, hsplit]
      _ = 1 := hn

private theorem ordered_powers_ne {a d q i j : Nat}
    (hp : PrimeDivisors q) (h₁ : 1<d) (ha : a%d≠1) (hq : a^q%d=1)
    (hij : i<j) (hj : j<q) (he : a^i%d=a^j%d) : False := by
  have hplus : a^(i+(q-i))%d=a^(j+(q-i))%d := by
    rw [Nat.pow_add, Nat.pow_add, Nat.mul_mod (a^i), Nat.mul_mod (a^j), he]
  have hdiff : a^(j-i)%d=1 := by
    rw [show i+(q-i)=q by omega, show j+(q-i)=q+(j-i) by omega,
      Nat.pow_add, product_of_one hq, hq] at hplus
    exact hplus.symm
  have hdiv := Nat.gcd_dvd_left q (j-i)
  have hone : Nat.gcd q (j-i)=1 := by
    rcases hp _ hdiv with h|h
    · exact h
    · have hd := Nat.gcd_dvd_right q (j-i)
      rw [h] at hd
      have := Nat.le_of_dvd (show 0<j-i by omega) hd
      omega
  have h := gcd_period h₁ q (j-i) hq hdiff
  rw [hone, Nat.pow_one] at h
  exact ha h

/-- A large prime-order unit remains nontrivial modulo each nontrivial divisor
of n, so each such divisor has at least q distinct residues. -/
theorem large_order_certificate {n q a : Nat} (hn : 1<n) (hq : PrimeDivisors q)
    (hbig : n<q*q) (hpwr : a^q%n=1) (hcop : Nat.gcd n (a-1)=1) : PrimeDivisors n := by
  have bound (d : Nat) (hd : d∣n) (hd' : 1<d) : q≤d := by
    have hpow : a^q%d=1 := by
      rw [← Nat.mod_mod_of_dvd _ hd, hpwr, Nat.mod_eq_of_lt hd']
    have ha : a%d≠1 := by
      intro h
      have hsub : d∣a-1 := Nat.dvd_of_mod_eq_zero <|
        Nat.sub_mod_eq_zero_of_mod_eq (show a%d=1%d by rw [h,Nat.mod_eq_of_lt hd'])
      have hgd := Nat.dvd_gcd hd hsub
      rw [hcop] at hgd
      have := Nat.le_of_dvd (by decide : 0<1) hgd
      omega
    by_cases small : d<q
    · exact False.elim (no_injection d (fun i => a^i%d)
        (fun i _ => Nat.mod_lt _ (by omega)) (by
          intro i j hi hj he
          by_cases h : i<j
          · exact False.elim (ordered_powers_ne hq hd' ha hpow h (by omega) he)
          · by_cases k : j<i
            · exact False.elim (ordered_powers_ne hq hd' ha hpow k (by omega) he.symm)
            · omega))
    · omega
  intro d hd
  obtain ⟨b, hprod⟩ := hd
  by_cases hd1 : d=1
  · exact Or.inl hd1
  · by_cases hb1 : b=1
    · subst b
      rw [Nat.mul_one] at hprod
      exact Or.inr hprod.symm
    · have hdn : d∣n := ⟨b, hprod⟩
      have hbn : b∣n := ⟨d, hprod.trans (Nat.mul_comm d b)⟩
      have hdpos : 1<d := by
        by_cases h : d=0
        · subst d; simp only [Nat.zero_mul] at hprod; omega
        · omega
      have hbpos : 1<b := by
        by_cases h : b=0
        · subst b; simp only [Nat.mul_zero] at hprod; omega
        · omega
      have hsize := Nat.mul_le_mul (bound d hdn hdpos) (bound b hbn hbpos)
      omega

end Erdos39.PrimeOrderKernel
