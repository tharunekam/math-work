import W96PeakQuad

/-! # Counting thin dyadic cutoffs after a dense Sidon prefix

The finite-window energy argument uses the W96 simultaneous budget, based on
the canonical Sidon difference lemmas of connoranderson (PR 18715) and the
shifted-window method of Kevin O'Bryant (arXiv:2606.28651). The unconditional
thin-scale density result of antigravity-neon (iis:2611.00077) applies at large
normalized thresholds. Here a near-maximal prefix supplies the small threshold.
-/

namespace W96PeakFrequency

open Finset W96PeakHardy W96PeakQuad

/-- A positive lower bound at an arbitrary collection of checkpoints costs
their cardinality times that bound in the weighted square sum. -/
theorem selected_mass {f : ℕ → ℕ} {H C K : ℕ} {J : Finset ℕ}
    (sub : J ⊆ range K)
    (lower : ∀ i ∈ J, H*4^(i+1) ≤ C*f (i+1)^2) :
    J.card*(H*4^K) ≤ C*mass f K := by
  calc
    _ = ∑ _i ∈ J, H*4^K := by simp
    _ ≤ ∑ i ∈ J, C*(4^(K-(i+1))*f (i+1)^2) := by
      apply sum_le_sum
      intro i hi
      have small : i+1 ≤ K := mem_range.mp (sub hi)
      have powers : 4^(K-(i+1))*4^(i+1) = (4:ℕ)^K := by
        rw [← pow_add, Nat.sub_add_cancel small]
      calc
        H*4^K = 4^(K-(i+1))*(H*4^(i+1)) := by rw [← powers]; ring
        _ ≤ 4^(K-(i+1))*(C*f (i+1)^2) := Nat.mul_le_mul_left _ (lower i hi)
        _ = _ := by ring
    _ ≤ ∑ i ∈ range K, C*(4^(K-(i+1))*f (i+1)^2) := by
      exact sum_le_sum_of_subset_of_nonneg sub (by intros; positivity)
    _ = _ := by rw [mass_eq_sum, mul_sum]

private theorem sixteen_mul_le_pow {n : ℕ} (hn : 8 ≤ n) : 16*n ≤ 2^n := by
  obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le hn
  induction u with
  | zero => decide
  | succ u ih =>
    rw [Nat.add_succ, pow_succ]
    omega

private theorem fourpow (k : ℕ) : (4:ℕ)^k = 2^(2*k) := by
  calc
    (4:ℕ)^k = ((2:ℕ)^2)^k := rfl
    _ = 2^(2*k) := (pow_mul (2:ℕ) 2 k).symm

private theorem energy_after_peak {T H h d m E M : ℕ}
    (hh : 0<h) (hd : 0<d)
    (peak : (1000*d-1)*H ≤ 1000*d*m^2)
    (smallH : 30000*d*h ≤ H) (smallM : 30000*d*M ≤ h)
    (capacity_bound : h^2*(T*m^2+E) ≤ T*(H+h)*(h*M+h^2)) :
    900*d*E ≤ T*H := by
  let a := 30000*d
  have ha : 0<a := by dsimp [a]; positivity
  have cap : h*(T*m^2+E) ≤ T*(H+h)*(h+M) := by
    have scaled : h*(h*(T*m^2+E)) ≤ h*(T*(H+h)*(h+M)) := by
      convert capacity_bound using 1 <;> ring
    exact Nat.le_of_mul_le_mul_left scaled hh
  change a*h ≤ H at smallH
  change a*M ≤ h at smallM
  have h1 : a*(H+h) ≤ (a+1)*H := by nlinarith only [smallH]
  have h2 : a*(h+M) ≤ (a+1)*h := by nlinarith only [smallM]
  have coeff : (a+1)^2 ≤ a*(a+3) := by nlinarith only [ha]
  have product : a^2*((H+h)*(h+M)) ≤ a*(a+3)*(H*h) := by
    nlinarith only [Nat.mul_le_mul h1 h2, Nat.mul_le_mul_right (H*h) coeff]
  have both : (a*h)*(a*(T*m^2+E)) ≤ (a*h)*((a+3)*T*H) := by
    nlinarith only [Nat.mul_le_mul_left (a^2) cap, Nat.mul_le_mul_left T product]
  have top := Nat.le_of_mul_le_mul_left both (Nat.mul_pos ha hh)
  have sub_one : 1000*d-1+1=1000*d := by omega
  have low : 1000*d*H ≤ 1000*d*m^2+H := by
    nlinarith only [peak, congrArg (· * H) sub_one]
  dsimp [a] at top
  nlinarith only [top, Nat.mul_le_mul_left (30*T) low]

/-- Zero-based indices for the last n quadrupling checkpoints exceeding the
chosen threshold, with the physical exponent j+2*(i+1). -/
def largeChecks (c : ℕ → ℕ) (j H n η : ℕ) : Finset ℕ :=
  (range (2*n)).filter fun i => n ≤ i ∧ H*4^(i+1) < η*c (i+1)^2*(j+2*(i+1))

private theorem selected_cost {c Δ : ℕ → ℕ} {j H n m η : ℕ}
    (hm : m^2 ≤ 4*H) (indices : j+4*n ≤ 13*n) (power : 53248*η*n ≤ 4^n)
    (start : c 0-m=0) (step : ∀ k, c (k+1)-m=(c k-m)+Δ (k+1)) :
    15*(largeChecks c j H n η).card*(H*4^(2*n))
      ≤ 832*η*n*mass Δ (2*n) := by
  let J := largeChecks c j H n η
  let b (k : ℕ) := c k-m
  have sub : J ⊆ range (2*n) := filter_subset _ _
  have lower (i : ℕ) (hi : i ∈ J) :
      (15*H)*4^(i+1) ≤ (208*η*n)*b (i+1)^2 := by
    have data := (mem_filter.mp hi)
    have ik := mem_range.mp data.1
    have ni : n ≤ i := data.2.1
    have thick := data.2.2
    have width : j+2*(i+1) ≤ 13*n := by omega
    have pw : 4^n ≤ (4:ℕ)^(i+1) := Nat.pow_le_pow_right (by decide) (by omega)
    have many : 32*m < c (i+1) := by
      by_contra! small
      have sq : c (i+1)^2 ≤ 4096*H := by
        nlinarith only [Nat.pow_le_pow_left small 2,hm]
      have upper := Nat.mul_le_mul (Nat.mul_le_mul_left η sq) width
      have bottom := Nat.mul_le_mul_left H (power.trans pw)
      nlinarith only [thick,upper,bottom]
    have delta_eq : b (i+1)+m=c (i+1) := Nat.sub_add_cancel (by omega)
    have linear : 31*c (i+1) ≤ 32*b (i+1) := by omega
    have squares : 15*c (i+1)^2 ≤ 16*b (i+1)^2 := by
      nlinarith only [Nat.pow_le_pow_left linear 2, Nat.zero_le (c (i+1)^2)]
    have a := Nat.mul_le_mul_left (η*c (i+1)^2) width
    have b' := Nat.mul_le_mul_left (η*(13*n)) squares
    nlinarith only [thick,a,b']
  have total := selected_mass sub lower
  have tail := hardy (b := b) start step (2*n)
  have bound : mass b (2*n) ≤ 4*mass Δ (2*n) := by omega
  change 15*J.card*(H*4^(2*n)) ≤ _
  nlinarith only [total, Nat.mul_le_mul_left (208*η*n) bound]

private theorem fraction {T H n d u E z : ℕ}
    (hT : 0<T) (hH : 0<H) (hn : 0<n) (hu : 0<u)
    (cost : 15*z*(H*T) ≤ 832*(u*d)*n*E) (budget : 900*d*E ≤ T*H) :
    16*z < u*n := by
  have scaled : (T*H)*(13500*z) ≤ (T*H)*(832*u*n) := by
    nlinarith only [Nat.mul_le_mul_left 900 cost, Nat.mul_le_mul_left (832*u*n) budget]
  have bound := Nat.le_of_mul_le_mul_left scaled (Nat.mul_pos hT hH)
  nlinarith only [bound, Nat.mul_pos hu hn]

/-- The number of thick indices across both parities is bounded by the
numbers of thick upper checkpoints at levels d and 2*d. -/
theorem pair_parities (S : Finset ℕ) (j n d : ℕ) :
    let H := 2^j
    let c := fun k => count S (H*4^k)
    let bad := (Icc (j+2*n+1) (j+4*n)).filter
      (fun i => 2^i < d*(count S (2^i))^2*i)
    bad.card ≤ (largeChecks c j H n d).card + (largeChecks c j H n (2*d)).card := by
  dsimp only
  let H := 2^j
  let c := fun k => count S (H*4^k)
  let bad := (Icc (j+2*n+1) (j+4*n)).filter
    (fun i => 2^i < d*(count S (2^i))^2*i)
  let even := largeChecks c j H n d
  let odd := largeChecks c j H n (2*d)
  let e (x : ℕ) := j+2*(x+1)
  have shift (x : ℕ) : (2:ℕ)^e x=H*4^(x+1) := by
    change 2^(j+2*(x+1))=2^j*4^(x+1)
    rw [pow_add,←fourpow]
  have subset : bad ⊆ even.image e ∪ odd.image (fun x => e x-1) := by
    intro i hi
    obtain ⟨bounds,thick⟩ := mem_filter.mp hi
    have bounds' := mem_Icc.mp bounds
    let x := (i-j-1)/2
    have xrange : x ∈ range (2*n) := by
      apply mem_range.mpr
      dsimp [x]
      omega
    have nx : n ≤ x := by dsimp [x]; omega
    have parity : i=e x ∨ i+1=e x := by dsimp [e,x]; omega
    rcases parity with eq | eq
    · apply mem_union_left
      apply mem_image.mpr
      refine ⟨x, mem_filter.mpr ⟨xrange,nx,?_⟩, eq.symm⟩
      change H*4^(x+1)<d*(count S (H*4^(x+1)))^2*e x
      rwa [←shift,←eq]
    · apply mem_union_right
      apply mem_image.mpr
      refine ⟨x, mem_filter.mpr ⟨xrange,nx,?_⟩,by omega⟩
      have inc : (2:ℕ)^i ≤ 2^(e x) := Nat.pow_le_pow_right (by decide) (by omega)
      have sq := Nat.pow_le_pow_left (count_mono S inc) 2
      have mono := Nat.mul_le_mul (Nat.mul_le_mul_left d sq) (show i ≤ e x by omega)
      have pw : 2^(e x)=2^i*2 := by rw [←eq,pow_succ]
      change H*4^(x+1)<2*d*(count S (H*4^(x+1)))^2*e x
      rw [←shift]
      nlinarith only [thick,mono,pw]
  change bad.card ≤ even.card+odd.card
  exact (card_le_card subset).trans ((card_union_le _ _).trans
    (Nat.add_le_add card_image_le card_image_le))

/-- Among all 2*n consecutive dyadic exponents after the first half of the
window, strictly fewer than 3*n/16 violate the thin threshold. Equivalently,
strictly more than 29/32 of those exponents are thin. -/
theorem near_peak_few_thick {S : Finset ℕ} (sid : IsSidon (S : Set ℕ)) (pos : 0 ∉ S)
    {d j : ℕ} (hd : 0<d) (large : 64000*d+7 ≤ j/8)
    (peak : (1000*d-1)*2^j ≤ 1000*d*(count S (2^j))^2) :
    let n := j/8
    16*((Icc (j+2*n+1) (j+4*n)).filter
      (fun i => 2^i < d*(count S (2^i))^2*i)).card < 3*n := by
  let n := j/8
  let H := 2^j
  let t := 2^n
  let h := t^7
  let T := (4:ℕ)^(2*n)
  let c (k : ℕ) := count S (H*4^k)
  let m := count S H
  let Δ := increment S H
  let E := mass Δ (2*n)
  change 64000*d+7 ≤ n at large
  have hn : 0<n := by omega
  have hH : 0<H := by dsimp [H]; positivity
  have ht : 0<t := by dsimp [t]; positivity
  have hh : 0<h := by dsimp [h]; positivity
  have hT : 0<T := by dsimp [T]; positivity
  have many : 16*n ≤ t := sixteen_mul_le_pow (by omega)
  have bands : 8*n ≤ j ∧ j ≤ 8*n+7 := by dsimp [n]; omega
  have Hlo : t^8 ≤ H := by
    change ((2:ℕ)^n)^8 ≤ 2^j
    rw [←pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have Hhi : H ≤ 128*t^8 := by
    have bound := Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) bands.2
    calc
      H ≤ 2^(8*n+7) := bound
      _ = 128*t^8 := by dsimp [t]; rw [pow_add,Nat.mul_comm 8 n,pow_mul]; ring
  have Tval : T=t^4 := by
    change (4:ℕ)^(2*n)=t^4
    rw [fourpow]
    change 2^(2*(2*n))=((2:ℕ)^n)^4
    rw [←pow_mul,show 2*(2*n)=n*4 by omega]
  have smallH : 30000*d*h ≤ H := by
    have up := Nat.mul_le_mul_right (t^7) (show 30000*d ≤ t by omega)
    dsimp [h]
    nlinarith only [up,Hlo]
  have last : c (2*n) ≤ 32*t^6 := by
    have square : (c (2*n))^2 ≤ 4*(H*T) := count_sq sid pos (by positivity)
    have scale := Nat.mul_le_mul_right (t^4) Hhi
    rw [Tval] at square
    by_contra! high
    have sq := Nat.pow_le_pow_left (show 32*t^6+1 ≤ c (2*n) by omega) 2
    nlinarith only [square,scale,sq,Nat.zero_le (t^12),Nat.zero_le (t^6)]
  have smallM : 30000*d*c (2*n) ≤ h := by
    have up := Nat.mul_le_mul_left (30000*d) last
    have scale := Nat.mul_le_mul_right (t^6) (show 960000*d ≤ t by omega)
    dsimp [h]
    nlinarith only [up,scale]
  have budget : 900*d*E ≤ T*H :=
    energy_after_peak hh hd peak smallH smallM (capacity sid pos hH hh (2*n))
  have base : c 0-m=0 := by simp [c,m]
  have step (k : ℕ) : c (k+1)-m=(c k-m)+Δ (k+1) := by
    have order : c k ≤ c (k+1) := by
      apply count_mono
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))
    have lower : m ≤ c k := by
      apply count_mono
      have pw : 1 ≤ (4:ℕ)^k := Nat.succ_le_of_lt (pow_pos (by decide : 0 < (4:ℕ)) k)
      simpa using Nat.mul_le_mul_left H pw
    change c (k+1)-m=(c k-m)+(c (k+1)-c k)
    omega
  have fraction_bound (u : ℕ) (hu : 0<u) (umax : u≤2) :
      16*(largeChecks c j H n (u*d)).card < u*n := by
    have eta := Nat.mul_le_mul_right d umax
    have sizes : 53248*(u*d) ≤ 2*n := by omega
    have sq := Nat.mul_le_mul (show 2*n ≤ t by omega) (show n ≤ t by omega)
    have coef := Nat.mul_le_mul_right n sizes
    have eqn : (4:ℕ)^n=t*t := by
      change (4:ℕ)^n=2^n*2^n
      rw [fourpow,two_mul,pow_add]
    have power : 53248*(u*d)*n ≤ 4^n := by
      rw [eqn]
      exact coef.trans sq
    have cost := selected_cost (c := c) (Δ := Δ) (count_sq sid pos hH)
      (show j+4*n ≤ 13*n by omega) power base step
    exact fraction hT hH hn hu cost budget
  have even := fraction_bound 1 (by decide) (by decide)
  have odd := fraction_bound 2 (by decide) (by decide)
  simp only [one_mul] at even
  have combined := pair_parities S j n d
  change ((Icc (j+2*n+1) (j+4*n)).filter
    (fun i => 2^i < d*(count S (2^i))^2*i)).card ≤
      (largeChecks c j H n d).card+(largeChecks c j H n (2*d)).card at combined
  change 16*((Icc (j+2*n+1) (j+4*n)).filter
    (fun i => 2^i < d*(count S (2^i))^2*i)).card < 3*n
  omega

end W96PeakFrequency
