import W96PeakDyadic

/-! # Frequency of thin dyadic cutoffs following a near-maximal prefix

The consecutive annuli use the simultaneous dyadic gap charge. The explicit
rational certificate below works with natural counts and strict thickness.
-/

namespace W96PeakProportion

open Finset W96PeakQuad W96PeakDyadic

/-- The element i represents the physical cutoff j+i+1. Thus this set counts
all thick exponents in the interval from j+2n+1 to j+4n inclusive. -/
def thickOffsets (S : Finset ℕ) (j n d : ℕ) :=
  (Ico (2*n) (4*n)).filter fun i =>
    2^(j+(i+1)) < d*(marks S j (i+1))^2*(j+(i+1))

private theorem many {n : ℕ} (hn : 24≤n) : 131072*n ≤ 2^n := by
  obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le hn
  induction u with
  | zero => decide
  | succ u ih =>
    rw [Nat.add_succ,pow_succ]
    omega

private theorem selected {f : ℕ → ℕ} {D C K : ℕ} {I : Finset ℕ}
    (sub : I ⊆ range K) (cost : ∀ i ∈ I, D*2^(i+1) ≤ C*f (i+1)^2) :
    I.card*(D*2^K) ≤ C*energy f K := by
  calc
    _ = ∑ _i ∈ I, D*2^K := by simp
    _ ≤ ∑ i ∈ I, C*(2^(K-(i+1))*f (i+1)^2) := by
      apply sum_le_sum
      intro i hi
      have ik : i+1≤K := mem_range.mp (sub hi)
      have prod : 2^(K-(i+1))*2^(i+1)=(2:ℕ)^K := by
        rw [←pow_add,Nat.sub_add_cancel ik]
      calc
        D*2^K = 2^(K-(i+1))*(D*2^(i+1)) := by rw [←prod]; ring
        _ ≤ 2^(K-(i+1))*(C*f (i+1)^2) := Nat.mul_le_mul_left _ (cost i hi)
        _ = _ := by ring
    _ ≤ ∑ i ∈ range K, C*(2^(K-(i+1))*f (i+1)^2) :=
      sum_le_sum_of_subset_of_nonneg sub (by intros; positivity)
    _ = _ := by rw [energy_eq_sum,mul_sum]

private theorem energy_bound {T H m d h M E : ℕ} (hd : 0<d) (hh : 0<h)
    (peak : (1000*d-1)*H ≤ 1000*d*m^2)
    (smallH : 100000000*d*h ≤ H) (smallM : 100000000*d*M ≤ h)
    (cap : h^2*(35*E+204*T*m^2) ≤ 204*T*(H+h)*(h*M+h^2)) :
    100000*d*E ≤ 583*T*H := by
  let a := 100000000*d
  have ha : 0<a := by dsimp [a]; positivity
  have after : h*(35*E+204*T*m^2) ≤ 204*T*(H+h)*(M+h) := by
    have scaled : h*(h*(35*E+204*T*m^2)) ≤ h*(204*T*(H+h)*(M+h)) := by
      convert cap using 1 <;> ring
    exact Nat.le_of_mul_le_mul_left scaled hh
  change a*h ≤ H at smallH
  change a*M ≤ h at smallM
  have forward : a*(H+h) ≤ (a+1)*H := by nlinarith only [smallH]
  have backward : a*(M+h) ≤ (a+1)*h := by nlinarith only [smallM]
  have coeff : (a+1)^2 ≤ a*(a+3) := by nlinarith only [ha]
  have windows : a^2*((H+h)*(M+h)) ≤ a*(a+3)*(H*h) := by
    nlinarith only [Nat.mul_le_mul forward backward,Nat.mul_le_mul_right (H*h) coeff]
  have scaled : (a*h)*(a*(35*E+204*T*m^2)) ≤ (a*h)*(204*T*(a+3)*H) := by
    nlinarith only [Nat.mul_le_mul_left (a^2) after,Nat.mul_le_mul_left (204*T) windows]
  have budget := Nat.le_of_mul_le_mul_left scaled (Nat.mul_pos ha hh)
  have ss : 1000*d-1+1=1000*d := by omega
  have low : 1000*d*H ≤ 1000*d*m^2+H := by
    nlinarith only [peak,congrArg (·*H) ss]
  dsimp [a] at budget
  nlinarith only [budget,Nat.mul_le_mul_left (20400000*T) low,Nat.zero_le (T*H)]

/-- More than 193/200 of the consecutive 2n physical cutoffs are thin.
The normalized threshold is d and n=floor(j/8). -/
theorem near_peak_thick_card {S : Finset ℕ} (sid : IsSidon (S : Set ℕ)) (pos : 0∉S)
    {j n d : ℕ} (scale : n=j/8) (hd : 0<d) (hn : 64000*d+7≤n)
    (peak : (1000*d-1)*2^j ≤ 1000*d*(marks S j 0)^2) :
    100*(thickOffsets S j n d).card < 7*n := by
  let t := 2^n
  let H := 2^j
  let h := t^7
  let T := (2:ℕ)^(4*n)
  let m := marks S j 0
  let M := marks S j (4*n)
  let E := energy (excess S j) (4*n)
  have long : 131072*n≤t := many (by omega)
  have ht : 0<t := by dsimp [t]; positivity
  have hH : 0<H := by dsimp [H]; positivity
  have hT : 0<T := by dsimp [T]; positivity
  have hh : 0<h := by dsimp [h]; positivity
  have bands : 8*n≤j ∧ j≤8*n+7 := by omega
  have Hlo : t^8≤H := by
    change ((2:ℕ)^n)^8 ≤ 2^j
    rw [←pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have Hhi : H≤128*t^8 := by
    have upper := Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) bands.2
    calc
      H ≤ (2:ℕ)^(8*n+7) := upper
      _ = 128*t^8 := by dsimp [t]; rw [pow_add,Nat.mul_comm 8 n,pow_mul]; ring
  have Tval : T=t^4 := by
    change (2:ℕ)^(4*n)=((2:ℕ)^n)^4
    rw [←pow_mul,Nat.mul_comm 4 n]
  have low : m^2≤4*H := by
    simpa only [m,marks,Nat.add_zero] using count_sq sid pos hH
  have last : M≤32*t^6 := by
    have square : M^2≤4*(H*T) := by
      dsimp only [M,marks,H,T]
      rw [←pow_add]
      exact count_sq sid pos (by positivity)
    have upper := Nat.mul_le_mul_right (t^4) Hhi
    rw [Tval] at square
    by_contra! high
    have sq := Nat.pow_le_pow_left (show 32*t^6+1≤M by omega) 2
    nlinarith only [square,upper,sq,Nat.zero_le (t^12),Nat.zero_le (t^6)]
  have smallH : 100000000*d*h ≤ H := by
    have upper := Nat.mul_le_mul_right (t^7) (show 100000000*d≤t by omega)
    dsimp [h]
    nlinarith only [upper,Hlo]
  have smallM : 100000000*d*M ≤ h := by
    have first := Nat.mul_le_mul_left (100000000*d) last
    have second := Nat.mul_le_mul_right (t^6) (show 3200000000*d≤t by omega)
    dsimp [h]
    nlinarith only [first,second]
  have budget : 100000*d*E≤583*T*H := energy_bound hd hh peak smallH smallM
    (cumulative_rational sid pos j (4*n) h hh)
  let I := thickOffsets S j n d
  have subset : I ⊆ range (4*n) := fun _ hi => mem_range.mpr (mem_Ico.mp (mem_filter.mp hi).1).2
  have cost (i : ℕ) (hi : i∈I) :
      (4999*H)*2^(i+1) ≤ (5000*d*(j+4*n))*(excess S j (i+1))^2 := by
    obtain ⟨interval,thick⟩ := mem_filter.mp hi
    obtain ⟨lo,up⟩ := mem_Ico.mp interval
    let c := marks S j (i+1)
    let b := excess S j (i+1)
    change 2^(j+(i+1)) < d*c^2*(j+(i+1)) at thick
    rw [pow_add] at thick
    change H*2^(i+1) < d*c^2*(j+(i+1)) at thick
    have width : j+(i+1)≤13*n := by omega
    have pw : t*t≤(2:ℕ)^(i+1) := by
      change 2^n*2^n ≤ (2:ℕ)^(i+1)
      rw [←pow_add]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    have factor := Nat.mul_le_mul (show 5200000000*d≤t by omega) (show n≤t by omega)
    have big : 10000*m<c := by
      by_contra! little
      have sq : c^2≤400000000*H := by
        nlinarith only [Nat.pow_le_pow_left little 2,low]
      have upper := Nat.mul_le_mul (Nat.mul_le_mul_left d sq) width
      have bottom := Nat.mul_le_mul_left H (factor.trans pw)
      nlinarith only [thick,upper,bottom]
    have eq : b+m=c := Nat.sub_add_cancel (show m≤c by omega)
    have slope : 9999*c≤10000*b := by omega
    have sq : 4999*c^2 ≤ 5000*b^2 := by
      nlinarith only [Nat.pow_le_pow_left slope 2,Nat.zero_le (c^2)]
    have upper := Nat.mul_le_mul (Nat.mul_le_mul_left d sq) (show j+(i+1)≤j+4*n by omega)
    change (4999*H)*2^(i+1)≤(5000*d*(j+4*n))*b^2
    nlinarith only [thick,upper]
  have charge := selected subset cost
  change I.card*((4999*H)*T) ≤ (5000*d*(j+4*n))*E at charge
  have scaled : (H*T)*(499900000*I.card) ≤ (H*T)*(2915000*(j+4*n)) := by
    nlinarith only [Nat.mul_le_mul_left 100000 charge,
      Nat.mul_le_mul_left (5000*(j+4*n)) budget]
  have countBound := Nat.le_of_mul_le_mul_left scaled (Nat.mul_pos hH hT)
  change 100*I.card<7*n
  omega

end W96PeakProportion
