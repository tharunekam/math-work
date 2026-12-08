import KnownOrder

namespace A154258.Pocklington

/-- A certificate for a nonsquare discriminant in the cubic order test.
All comparisons are natural-number inequalities, including the case of
a negative discriminant. The candidate `j` only occurs in the second
alternative and can be set to zero in the first. -/
def CubicDiscriminantCheck (n F j : ℕ) : Prop :=
  let k := (n-1)/F
  let r := k%F
  let s := k/F
  r^2 < 4*s ∨ (4*s+j^2 < r^2 ∧ r^2 < 4*s+(j+1)^2)

instance (n F j : ℕ) : Decidable (CubicDiscriminantCheck n F j) := by
  unfold CubicDiscriminantCheck
  infer_instance

/-- Reduction of the witnessed order to each individual prime divisor. -/
theorem known_order_dvd_prime_sub_one {n F : ℕ} (hF : 0<F) (w : ZMod n)
    (full : w^F=1)
    (units : ∀ q : ℕ, q.Prime → q∣F → ∃ v : ZMod n, (w^(F/q)-1)*v=1)
    (r : ℕ) (rp : r.Prime) (rn : r∣n) : F∣r-1 := by
  letI : Fact r.Prime := ⟨rp⟩
  let f := ZMod.castHom rn (ZMod r)
  have pf : (f w)^F=1 := by simpa only [map_pow,map_one] using congrArg f full
  have nz : f w≠0 := by
    intro h
    rw [h,zero_pow (ne_of_gt hF)] at pf
    exact zero_ne_one pf
  have ord : orderOf (f w)=F := by
    apply orderOf_eq_of_pow_and_pow_div_prime hF pf
    intro q hq hd eq
    obtain ⟨v,hv⟩ := units q hq hd
    have killed := congrArg f hv
    simp only [map_mul,map_sub,map_pow,map_one,eq,sub_self,zero_mul] at killed
    exact zero_ne_one killed
  rw [←ord]
  exact orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one nz)

/-- If all prime factors are 1 mod F, a composite under F cubed has
exactly two prime factors, counted with multiplicity. -/
private theorem two_large_factors {n F : ℕ} (hn : 1<n) (large : n<F^3)
    (factors : ∀ r : ℕ, r.Prime → r∣n → F∣r-1) (composite : ¬n.Prime) :
    ∃ l q : ℕ, l.Prime ∧ q.Prime ∧ n=l*q ∧ F∣l-1 ∧ F∣q-1 := by
  let l := n.minFac
  have lp : l.Prime := Nat.minFac_prime (ne_of_gt hn)
  have ln : l∣n := Nat.minFac_dvd n
  obtain ⟨q,eq⟩ := ln
  have qn : q∣n := ⟨l,by rw [eq,Nat.mul_comm]⟩
  have qpos : 1<q := by
    by_contra! small
    rcases (show q=0 ∨ q=1 by omega) with z|o
    · simp [z] at eq
      omega
    · have same : n=l := by simpa only [o,Nat.mul_one] using eq
      exact composite (by simpa only [same] using lp)
  have ld := factors l lp (Nat.minFac_dvd n)
  have lower : F≤l := (Nat.le_of_dvd (Nat.sub_pos_of_lt lp.one_lt) ld).trans (Nat.sub_le _ _)
  have qp : q.Prime := by
    by_contra bad
    let t := q.minFac
    have tp : t.Prime := Nat.minFac_prime (ne_of_gt qpos)
    have td := factors t tp (dvd_trans (Nat.minFac_dvd q) qn)
    have ft : F≤t := (Nat.le_of_dvd (Nat.sub_pos_of_lt tp.one_lt) td).trans (Nat.sub_le _ _)
    have sq : F^2≤q := (Nat.pow_le_pow_left ft 2).trans (Nat.minFac_sq_le_self (by omega) bad)
    have impossible : F^3≤n := calc
      _ = F*F^2 := by ring
      _ ≤ l*q := Nat.mul_le_mul lower sq
      _ = n := eq.symm
    omega
  exact ⟨l,q,lp,qp,eq,ld,factors q qp qn⟩

/-- Arithmetic part of the cubic criterion. Larger certificates use
`prime_of_cubic_order` to supply the prime-factor congruences. -/
theorem prime_of_cubic_factor_congruences {n F j : ℕ} (hn : 1<n) (hF : 0<F)
    (large : n<F^3) (check : CubicDiscriminantCheck n F j)
    (factors : ∀ r : ℕ, r.Prime → r∣n → F∣r-1) : n.Prime := by
  by_contra composite
  obtain ⟨l,q,lp,qp,eq,⟨a,ha⟩,⟨b,hb⟩⟩ := two_large_factors hn large factors composite
  have lp' := lp.one_lt
  have qp' := qp.one_lt
  have ll : l=F*a+1 := by omega
  have qq : q=F*b+1 := by omega
  have an : a≠0 := by intro z; simp only [z,Nat.mul_zero] at ll; omega
  have bn : b≠0 := by intro z; simp only [z,Nat.mul_zero] at qq; omega
  have product : n=(F*a+1)*(F*b+1) := by rw [←ll,←qq,eq]
  have ab : a+b≤a*b+1 := by
    obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero an
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero bn
    nlinarith only [Nat.zero_le (i*k)]
  have digit : a+b<F := by
    by_contra! g
    have upper := Nat.mul_le_mul_left (F^2) (g.trans ab)
    have lower := Nat.mul_le_mul_left F g
    nlinarith only [upper,lower,large,product]
  have expansion : n=F*((a+b)+F*(a*b))+1 := by rw [product]; ring
  have kt : (n-1)/F=(a+b)+F*(a*b) := by
    have e : n-1=F*((a+b)+F*(a*b)) := by omega
    rw [e,Nat.mul_div_cancel_left _ hF]
  have rd : (a+b+F*(a*b))%F=a+b := by rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt digit]
  have sd : (a+b+F*(a*b))/F=a*b := by rw [Nat.add_mul_div_left _ _ hF,Nat.div_eq_of_lt digit,Nat.zero_add]
  have diff : ∃ k : ℕ, (a+b)^2=4*(a*b)+k^2 := by
    rcases le_total a b with le|le
    · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le le
      exact ⟨k,by ring⟩
    · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le le
      exact ⟨k,by ring⟩
  obtain ⟨k,disc⟩ := diff
  unfold CubicDiscriminantCheck at check
  rw [kt,rd,sd,disc] at check
  rcases check with negative|⟨low,high⟩
  · omega
  · rcases le_or_gt k j with small|big
    · have bound := Nat.pow_le_pow_left small 2
      omega
    · have bound := Nat.pow_le_pow_left (show j+1≤k by omega) 2
      omega

/-- Cubic-bound Pocklington with one checked order witness. -/
theorem prime_of_cubic_order {n F j : ℕ} (hn : 1<n) (hF : 0<F)
    (large : n<F^3) (check : CubicDiscriminantCheck n F j) (w : ZMod n)
    (full : w^F=1)
    (units : ∀ q : ℕ, q.Prime → q∣F → ∃ v : ZMod n, (w^(F/q)-1)*v=1) : n.Prime :=
  prime_of_cubic_factor_congruences hn hF large check (known_order_dvd_prime_sub_one hF w full units)

#print axioms prime_of_cubic_factor_congruences
#print axioms prime_of_cubic_order

end A154258.Pocklington
