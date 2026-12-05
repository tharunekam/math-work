import W96PeakQuad

/-! A finite sufficient condition for a thin scale after a near-maximal prefix.
All large numerical hypotheses are explicit natural-number inequalities. -/

namespace W96PeakThin

open W96PeakHardy W96PeakQuad

private theorem contradict_capacity {T H h d m E total : ℕ}
    (hT : 0<T) (hH : 0<H) (hh : 0<h) (hd : 0<d)
    (gap : T*H ≤ 208*d*E) (peak : (1000*d-1)*H ≤ 1000*d*m^2)
    (smallH : 1000*d*h ≤ H) (smallT : 1000*d*total ≤ h)
    (cap : h^2*(T*m^2+E) ≤ (T*(H+h))*(h*total+h^2)) : False := by
  let a := 1000*d
  have ha : 0<a := by dsimp [a]; positivity
  have hu : a-1+1=a := by omega
  have hp : a*H ≤ a*m^2+H := by
    change (a-1)*H ≤ a*m^2 at peak
    nlinarith only [peak, congrArg (· * H) hu]
  have hE : 0<E := by
    by_contra! he
    have : E=0 := by omega
    subst E
    have := Nat.mul_pos hT hH
    simp at gap
    omega
  have bigger : 4*(T*H) < a*E := by
    dsimp [a]
    nlinarith only [gap, Nat.mul_pos hd hE]
  have low : (a+3)*T*H < a*(T*m^2+E) := by
    have := Nat.mul_le_mul_left T hp
    nlinarith only [this,bigger]
  have cap' : h*(T*m^2+E) ≤ T*(H+h)*(h+total) := by
    have scaled : h*(h*(T*m^2+E)) ≤ h*(T*(H+h)*(h+total)) := by
      convert cap using 1 <;> ring
    exact Nat.le_of_mul_le_mul_left scaled hh
  change a*h ≤ H at smallH
  change a*total ≤ h at smallT
  have lhs : a*(H+h) ≤ (a+1)*H := by nlinarith only [smallH]
  have rhs : a*(h+total) ≤ (a+1)*h := by nlinarith only [smallT]
  have product := Nat.mul_le_mul lhs rhs
  have coeff : (a+1)^2 ≤ a*(a+3) := by nlinarith only [ha]
  have major : a^2*((H+h)*(h+total)) ≤ a*(a+3)*(H*h) := by
    have eq := Nat.mul_le_mul_right (H*h) coeff
    nlinarith only [product,eq]
  have scale : (a*h)*(a*(T*m^2+E)) ≤ (a*h)*((a+3)*T*H) := by
    have one := Nat.mul_le_mul_left (a^2) cap'
    have two := Nat.mul_le_mul_left T major
    nlinarith only [one,two]
  exact (not_lt_of_ge (Nat.le_of_mul_le_mul_left scale (Nat.mul_pos ha hh))) low

private theorem two_ge (n : ℕ) : n ≤ 2^n := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [pow_succ]
    have : 0 < 2^n := by positivity
    omega

private theorem fourpow (k : ℕ) : (4:ℕ)^k = 2^(2*k) := by
  calc
    (4:ℕ)^k = ((2:ℕ)^2)^k := rfl
    _ = 2^(2*k) := (pow_mul (2:ℕ) 2 k).symm

/-- At and above an explicit exponent, a saturated starting prefix forces
a thin checkpoint by j+4*(j/8). The result applies to arbitrary finite inputs
of positive marks irrespective of where their maximum lies. -/
theorem near_peak_thin {S : Finset ℕ} (sid : IsSidon (S : Set ℕ)) (pos : 0 ∉ S)
    {d j : ℕ} (hd : 0<d) (large : 64000*d+7 ≤ j/8)
    (peak : (1000*d-1)*2^j ≤ 1000*d*(count S (2^j))^2) :
    ∃ i ∈ Finset.Icc j (j+4*(j/8)), d*(count S (2^i))^2*i ≤ 2^i := by
  let n := j/8
  let H := 2^j
  let t := 2^n
  let h := t^7
  let c (k : ℕ) := count S (H*4^k)
  let b (k : ℕ) := c k-count S H
  have hn : 0<n := by change 64000*d+7 ≤ n at large; omega
  have hH : 0<H := by dsimp [H]; positivity
  have ht : 0<t := by dsimp [t]; positivity
  have hh : 0<h := by dsimp [h]; positivity
  have big : 64000*d+7 ≤ t := large.trans (two_ge n)
  have bands : 8*n ≤ j ∧ j ≤ 8*n+7 := by dsimp [n]; omega
  have Hlo : t^8 ≤ H := by
    change ((2:ℕ)^n)^8 ≤ 2^j
    rw [← pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have Hhi : H ≤ 128*t^8 := by
    have bound := Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) bands.2
    calc
      H ≤ 2^(8*n+7) := bound
      _ = 128*t^8 := by dsimp [t]; rw [pow_add, Nat.mul_comm 8 n, pow_mul]; ring
  have smallH : 1000*d*h ≤ H := by
    have := Nat.mul_le_mul_right (t^7) (show 1000*d ≤ t by omega)
    dsimp [h]
    nlinarith only [this,Hlo]
  have lastPow : (4:ℕ)^(2*n) = t^4 := by
    rw [fourpow]
    change 2^(2*(2*n)) = ((2:ℕ)^n)^4
    rw [← pow_mul, show 2*(2*n)=n*4 by omega]
  have cs : (c (2*n))^2 ≤ 4*(H*4^(2*n)) :=
    count_sq sid pos (by positivity)
  have last : c (2*n) ≤ 32*t^6 := by
    have product := Nat.mul_le_mul_right (t^4) Hhi
    rw [lastPow] at cs
    by_contra! fail
    have sq := Nat.pow_le_pow_left (show 32*t^6+1 ≤ c (2*n) by omega) 2
    nlinarith only [cs,product,sq,Nat.zero_le (t^12), Nat.zero_le (t^6)]
  have smallT : 1000*d*c (2*n) ≤ h := by
    have one := Nat.mul_le_mul_left (1000*d) last
    have two := Nat.mul_le_mul_right (t^6) (show 32000*d ≤ t by omega)
    dsimp [h]
    nlinarith only [one,two]
  have exp : 208*d*n ≤ 4^n := by
    have product := Nat.mul_le_mul (show 208*d ≤ t by omega) (two_ge n)
    have eq : (4:ℕ)^n=t*t := by
      change 4^n=2^n*2^n
      rw [fourpow,two_mul,pow_add]
    rw [eq]
    exact product
  have base : c 0 = count S H := by simp [c]
  have le (k : ℕ) : count S H ≤ c k := by
    apply count_mono
    have pw : 1 ≤ (4:ℕ)^k := Nat.succ_le_of_lt (pow_pos (by decide : 0 < (4:ℕ)) k)
    simpa using Nat.mul_le_mul_left H pw
  have zero : b 0=0 := by simp [b,base]
  have step (k : ℕ) : b (k+1)=b k+increment S H (k+1) := by
    have order : c k ≤ c (k+1) := by
      apply count_mono
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))
    have lo := le k
    change c (k+1)-count S H = (c k-count S H)+(c (k+1)-c k)
    omega
  by_contra! fail
  have lower (k : ℕ) (hl : n<k) (hu : k≤2*n) : H*4^k ≤ (52*d*n)*b k^2 := by
    have inrange : j+2*k ∈ Finset.Icc j (j+4*(j/8)) := by
      apply Finset.mem_Icc.mpr
      change j≤j+2*k ∧ j+2*k≤j+4*n
      omega
    have tr := fail (j+2*k) inrange
    have shift : 2^(j+2*k) = H*4^k := by
      change 2^(j+2*k) = 2^j*4^k
      rw [pow_add,←fourpow]
    rw [shift] at tr
    exact late_lower hH hd (count_sq sid pos hH) hl
      (by change 64000*d+7 ≤ n at large; omega) exp tr
  have cost := increment_mass hn zero step lower
  have upper := capacity sid pos hH hh (2*n)
  exact contradict_capacity (by positivity) hH hh hd (by simpa only [Nat.mul_comm H (4^(2*n))] using cost)
    peak smallH smallT upper

end W96PeakThin
