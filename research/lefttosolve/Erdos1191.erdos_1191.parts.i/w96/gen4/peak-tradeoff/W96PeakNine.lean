import W96PeakAttainable

/-! # An explicit frequency bound in the residual Sidon density range

A peak of squared relative size at least `1−1/(9d)` forces strictly more
than one fiftieth of the next specified cutoffs to be `d`-thin. The onset
is logarithmic in `d`. The finite shifted-window input is connoranderson's
PR 18715. The reciprocal weighting is from the dyadic Sidon energy method.
-/

namespace W96PeakNine

open Finset W96PeakQuad W96PeakDyadic W96PeakAttainable

/-- The element `k` tests the physical exponent `j+4n+k+1`. -/
def thinOffsets (S : Finset ℕ) (j n d : ℕ) : Finset ℕ :=
  (range (198*(4*n))).filter fun k =>
    d*(marks S j (4*n+k+1))^2*(j+(4*n+k+1)) ≤ 2^(j+(4*n+k+1))

private theorem reciprocal_sum : (∑ i ∈ range 198, 1000000/(204+i))=679448 := by
  decide +kernel

/-- Removing a thin index loses at most 5000 units of reciprocal weight.
Every other index is charged to the same scale-weighted energy. -/
theorem harmonic_with_exceptions (f : ℕ → ℕ) (I : Finset ℕ) {H j u d : ℕ}
    (hu : 0<u) (hj : j≤202*u) (sub : I ⊆ range (198*u))
    (thick : ∀ k<198*u, k∉I →
      99*H*2^(u+k+1) ≤ 100*d*(j+(u+k+1))*f (u+k+1)^2) :
    (u*679448)*(99*(H*2^(199*u))) ≤
      (100*d*1000000*u)*energy f (199*u)+I.card*(5000*(99*(H*2^(199*u)))) := by
  let K := 199*u
  let a (k : ℕ) := 1000000/(204+k/u)
  let W (i : ℕ) := 2^(K-(i+1))*f (i+1)^2
  let L := 99*(H*2^K)
  let R := 100*d*1000000*u
  have point (k : ℕ) (hk : k<198*u) :
      a k*L ≤ R*W (u+k)+(if k∈I then 5000*L else 0) := by
    let v := 204+k/u
    have unit : a k*v≤1000000 := Nat.div_mul_le_self _ _
    by_cases member : k∈I
    · have least : 200 ≤ v :=
        (show (200 : ℕ) ≤ 204 by decide).trans (Nat.le_add_right 204 (k/u))
      have av := Nat.mul_le_mul_left (a k) least
      have b : a k≤5000 := by omega
      simpa only [if_pos member] using
        (Nat.mul_le_mul_right L b).trans (Nat.le_add_left (5000*L) (R*W (u+k)))
    · simp only [if_neg member,Nat.add_zero]
      let i := u+k
      let s := j+(i+1)
      have endpoint : s≤u*v := by
        have md := Nat.mod_lt k hu
        have eq := Nat.mod_add_div k u
        dsimp [s,v,i]
        rw [Nat.mul_add]
        omega
      have scaled : a k*s≤1000000*u := by
        nlinarith only [Nat.mul_le_mul_left (a k) endpoint,Nat.mul_le_mul_right u unit]
      have ik : i+1≤K := by dsimp [i,K]; omega
      have prod : 2^(K-(i+1))*(2:ℕ)^(i+1)=2^K := by
        rw [←pow_add,Nat.sub_add_cancel ik]
      have cost : 99*H*2^(i+1) ≤ 100*d*s*f (i+1)^2 := thick k hk member
      have weighted := Nat.mul_le_mul_left (a k*2^(K-(i+1))) cost
      have upper := Nat.mul_le_mul_right (100*d*W i) scaled
      change a k*(99*(H*2^K)) ≤ (100*d*1000000*u)*W i
      rw [←prod]
      dsimp only [W] at weighted upper ⊢
      nlinarith only [weighted,upper]
  have total := sum_le_sum (s:=range (198*u)) (fun k hk => point k (mem_range.mp hk))
  have full : (∑ k ∈ range (198*u), a k)=u*679448 := by
    simpa only [a,reciprocal_sum] using sum_constant_blocks (fun i => 1000000/(204+i)) hu 198
  have debit : (∑ k ∈ range (198*u), if k∈I then 5000*L else 0)=I.card*(5000*L) := by
    rw [←Finset.sum_filter]
    have filt : (range (198*u)).filter (·∈I)=I := by
      ext k
      exact ⟨fun hk => (mem_filter.mp hk).2,fun hk => mem_filter.mpr ⟨sub hk,hk⟩⟩
    rw [filt]
    simp
  have below : (∑ k ∈ range (198*u), W (u+k))≤energy f K := by
    rw [energy_eq_sum]
    change _≤∑ i ∈ range K, W i
    rw [show K=u+198*u by dsimp [K]; omega,sum_range_add]
    omega
  rw [←sum_mul,full,sum_add_distrib,←mul_sum,debit] at total
  exact total.trans (Nat.add_le_add_right (Nat.mul_le_mul_left R below) _)

private theorem near_energy {E H T m h M d : ℕ} (hd : 0<d) (hh : 0<h)
    (peak : (9*d-1)*H≤9*d*m^2) (forward : 65536*d*h≤H) (last : 65536*d*M≤2*h)
    (cap : h^2*(35*E+204*T*m^2)≤204*T*(H+h)*(h*M+h^2)) :
    1000*d*E≤649*T*H := by
  let a := 65536*d
  have ha : 0<a := by dsimp [a]; positivity
  have after : h*(35*E+204*T*m^2)≤204*T*(H+h)*(M+h) := by
    have scaled : h*(h*(35*E+204*T*m^2)) ≤ h*(204*T*(H+h)*(M+h)) := by
      convert cap using 1 <;> ring
    exact Nat.le_of_mul_le_mul_left scaled hh
  change a*h≤H at forward
  change a*M≤2*h at last
  have first : a*(H+h)≤(a+1)*H := by nlinarith only [forward]
  have second : a*(M+h)≤(a+2)*h := by nlinarith only [last]
  have coeff : (a+1)*(a+2)≤a*(a+4) := by dsimp [a]; nlinarith only [hd]
  have lift : (a*h)*(a*(35*E+204*T*m^2))≤(a*h)*(204*T*(a+4)*H) := by
    nlinarith only [Nat.mul_le_mul_left (a^2) after,
      Nat.mul_le_mul_left (204*T) (Nat.mul_le_mul first second),
      Nat.mul_le_mul_right (204*T*H*h) coeff]
  have budget := Nat.le_of_mul_le_mul_left lift (Nat.mul_pos ha hh)
  have ss : 9*d-1+1=9*d := by omega
  have low : 9*d*H≤9*d*m^2+H := by nlinarith only [peak,congrArg (·*H) ss]
  dsimp [a] at budget
  nlinarith only [budget,Nat.mul_le_mul_left (204*65536*T) low,Nat.zero_le (T*H)]

private theorem growth {n : ℕ} (hn : 24≤n) : 131072*n≤2^n := by
  obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le hn
  induction u with
  | zero => decide
  | succ u ih => rw [Nat.add_succ,pow_succ]; omega

/-- Strictly more than a fiftieth of all 792n tested cutoffs are thin.
The hypotheses on `n` give a logarithmic starting exponent in `d`. -/
theorem nine_d_thin_card {S : Finset ℕ} (sid : IsSidon (S:Set ℕ)) (pos : 0∉S)
    {j n d : ℕ} (scale : n=j/800) (hd : 0<d) (hn : 100≤n) (size : 65536*d≤2^n)
    (peak : (9*d-1)*2^j≤9*d*(marks S j 0)^2) :
    792*n < 50*(thinOffsets S j n d).card := by
  let u := 4*n
  let K := 199*u
  let H := (2:ℕ)^j
  let T := (2:ℕ)^K
  let h := (2:ℕ)^(j-n)
  let t := (2:ℕ)^n
  let m := marks S j 0
  let M := marks S j K
  let E := energy (excess S j) K
  let I := thinOffsets S j n d
  have lower : 800*n≤j := by omega
  have upper : j≤808*n := by omega
  have hH : 0<H := by dsimp [H]; positivity
  have hT : 0<T := by dsimp [T]; positivity
  have hh : 0<h := by dsimp [h]; positivity
  have capH : 65536*d*h≤H := by
    have exactPower : t*h=H := by dsimp [t,h,H]; rw [←pow_add]; congr 1; omega
    exact (Nat.mul_le_mul_right h size).trans_eq exactPower
  have capM : 65536*d*M≤2*h := by
    have bound := count_sq sid pos (show 0<(2:ℕ)^(j+K) by positivity)
    change M^2≤4*(2:ℕ)^(j+K) at bound
    have powers : t^2*(2:ℕ)^(j+K)≤h^2 := by
      dsimp only [t,K,u,h]
      rw [←pow_mul,←pow_add,←pow_mul]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    apply (Nat.mul_le_mul_right M size).trans
    change t*M ≤ 2*h
    by_contra! hi
    have sq := Nat.pow_le_pow_left (Nat.succ_le_of_lt hi) 2
    nlinarith only [sq,powers,Nat.mul_le_mul_left (t^2) bound,Nat.zero_le h]
  have budget : 1000*d*E≤649*T*H := near_energy hd hh peak capH capM
    (cumulative_rational sid pos j K h hh)
  have sub : I ⊆ range (198*u) := filter_subset _ _
  have base : m^2≤4*H := by simpa only [m,marks,Nat.add_zero] using count_sq sid pos hH
  have charge (k : ℕ) (hk : k<198*u) (outside : k∉I) :
      99*H*2^(u+k+1) ≤ 100*d*(j+(u+k+1))*(excess S j (u+k+1))^2 := by
    let i := u+k+1
    let c := marks S j i
    let b := excess S j i
    have thick : 2^(j+i)<d*c^2*(j+i) := by
      by_contra! contrary
      exact outside (mem_filter.mpr ⟨mem_range.mpr hk,contrary⟩)
    rw [pow_add] at thick
    change H*2^i<d*c^2*(j+i) at thick
    have big : 1000*m<c := by
      by_contra! low
      have upperCount : c^2≤4000000*H := by nlinarith only [Nat.pow_le_pow_left low 2,base]
      have endpoint : j+i≤1604*n := by dsimp [u] at hk; dsimp [i,u]; omega
      have factor := Nat.mul_le_mul size (growth (show 24≤n by omega))
      have powers : t*t≤(2:ℕ)^i := by dsimp [t]; rw [←pow_add]; apply Nat.pow_le_pow_right (by decide); dsimp [i,u]; omega
      have high := Nat.mul_le_mul_right H (factor.trans powers)
      nlinarith only [thick,Nat.mul_le_mul (Nat.mul_le_mul_left d upperCount) endpoint,high,
        Nat.zero_le (H*d*n)]
    have eq : b+m=c := Nat.sub_add_cancel (show m≤c by omega)
    have slope : 999*c≤1000*b := by omega
    have ratio : 99*c^2≤100*b^2 := by nlinarith only [Nat.pow_le_pow_left slope 2,Nat.zero_le (c^2)]
    change 99*H*2^i≤100*d*(j+i)*b^2
    nlinarith only [thick,Nat.mul_le_mul_right (d*(j+i)) ratio]
  have raw := harmonic_with_exceptions (excess S j) I (by dsimp [u]; omega)
    (show j≤202*u by dsimp [u]; omega) sub charge
  change (u*679448)*(99*(H*T)) ≤ (100*d*1000000*u)*E+I.card*(5000*(99*(H*T))) at raw
  change 792*n<50*I.card
  by_contra! few
  have small : 50*I.card≤198*u := by dsimp [u]; omega
  nlinarith only [raw,Nat.mul_le_mul_left (100000*u) budget,
    Nat.mul_le_mul_right (5000*(99*(H*T))) small,Nat.mul_pos (show 0<u by dsimp [u]; omega) (Nat.mul_pos hH hT)]

end W96PeakNine
