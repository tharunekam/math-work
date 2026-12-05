import W96PeakDyadic

/-! # An attainable integer Sidon threshold through sixty

The canonical small_attainable theorem in connoranderson's PR 18715 covers
b ≤ 12. This finite consequence of the dyadic energy certificate does not
assume an attainable threshold to begin with. -/

namespace W96PeakAttainable

open Finset W96PeakQuad W96PeakDyadic

/-- Sum a function of the integer block index over equal-length blocks. -/
theorem sum_constant_blocks (f : ℕ → ℕ) {u : ℕ} (hu : 0<u) (k : ℕ) :
    (∑ i ∈ range (k*u), f (i/u)) = u*∑ i ∈ range k, f i := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.succ_mul,sum_range_add,ih,sum_range_succ,Nat.mul_add]
    apply congrArg (u*(∑ i ∈ range k, f i)+·)
    calc
      _ = ∑ _i ∈ range u, f k := by
        apply sum_congr rfl
        intro i hi
        rw [Nat.add_comm (k*u) i,Nat.add_mul_div_right _ _ hu,
          Nat.div_eq_of_lt (mem_range.mp hi),Nat.zero_add]
      _ = _ := by simp

private theorem floor_sum : (∑ i ∈ range 198, 1000000/(202+i))=684331 := by
  decide +kernel

/-- Every member of each of the 198 consecutive blocks spends an explicit
integer amount of the same dyadic energy. The reciprocal sum uses floors. -/
theorem harmonic_charge (f : ℕ → ℕ) {u j K : ℕ} (hu : 0<u) (hj : j=200*u)
    (hK : K=199*u)
    (thick : ∀ i, u ≤ i → i<K →
      4999*512*2^(j+(i+1)) ≤ 5000*60*(j+(i+1))*f (i+1)^2) :
    (4999*512*684331)*(2^j*2^K) ≤ (5000*60*1000000)*energy f K := by
  let W (i : ℕ) := 2^(K-(i+1))*f (i+1)^2
  let a (k : ℕ) := 1000000/(202+k/u)
  let L := 4999*512*(2^j*2^K)
  let R := 5000*60*1000000*u
  have point (k : ℕ) (hk : k<198*u) : a k*L ≤ R*W (u+k) := by
    let i := u+k
    let s := j+(i+1)
    let v := 202+k/u
    have bound : s≤u*v := by
      have modLt := Nat.mod_lt k hu
      have eq := Nat.mod_add_div k u
      dsimp [s,v,i]
      rw [Nat.mul_add]
      omega
    have unit : a k*v≤1000000 := Nat.div_mul_le_self _ _
    have scale : a k*s≤1000000*u := by
      nlinarith only [Nat.mul_le_mul_left (a k) bound,Nat.mul_le_mul_right u unit]
    have up : i+1≤K := by dsimp [i]; omega
    have label : 2^(K-(i+1)) * (2:ℕ)^(i+1) = 2^K := by
      rw [←pow_add,Nat.sub_add_cancel up]
    have cost := thick i (by dsimp [i]; omega) (by omega)
    rw [pow_add] at cost
    have scaled := Nat.mul_le_mul_left (a k*2^(K-(i+1))) cost
    have maxcost := Nat.mul_le_mul_right (5000*60*W i) scale
    change a k*(4999*512*(2^j*2^K))≤(5000*60*1000000*u)*W i
    rw [←label]
    dsimp only [W,s] at scaled maxcost ⊢
    nlinarith only [scaled,maxcost]
  have total := sum_le_sum (s := range (198*u)) (fun k hk => point k (mem_range.mp hk))
  rw [←sum_mul,←mul_sum] at total
  have weight : (∑ k ∈ range (198*u), a k)=u*684331 := by
    simpa only [a,floor_sum] using sum_constant_blocks (fun i => 1000000/(202+i)) hu 198
  have sub : (∑ k ∈ range (198*u), W (u+k)) ≤ energy f K := by
    rw [energy_eq_sum]
    change _≤∑ i ∈ range K, W i
    rw [show K=u+198*u by omega,sum_range_add]
    omega
  rw [weight] at total
  have result := total.trans (Nat.mul_le_mul_left R sub)
  have scaled : u*((4999*512*684331)*(2^j*2^K)) ≤
      u*((5000*60*1000000)*energy f K) := by
    dsimp only [L,R] at result
    nlinarith only [result]
  exact Nat.le_of_mul_le_mul_left scaled hu

private theorem excess_cap {E T H h M m : ℕ} (hh : 0<h)
    (hw : 32768*h≤H) (hm : 32768*M≤h)
    (cap : h^2*(35*E+204*T*m^2)≤204*T*(H+h)*(h*M+h^2)) :
    100*E≤583*T*H := by
  have after : h*(35*E)≤204*T*(H+h)*(M+h) := by
    have scaled : h*(h*(35*E))≤h*(204*T*(H+h)*(M+h)) := by
      nlinarith only [cap,Nat.zero_le (h^2*(T*m^2))]
    exact Nat.le_of_mul_le_mul_left scaled hh
  have w : 32768*(H+h)≤32769*H := by omega
  have t : 32768*(M+h)≤32769*h := by omega
  have scaled : h*(100*E)≤h*(583*T*H) := by
    nlinarith only [Nat.mul_le_mul_left (32768^2) after,
      Nat.mul_le_mul_left (204*T) (Nat.mul_le_mul w t),Nat.zero_le (T*H*h)]
  exact Nat.le_of_mul_le_mul_left scaled hh

private theorem mark_growth {n : ℕ} (hn : 16≤n) : 100000000000*n ≤ 2^(4*n) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hn
  induction k with
  | zero => decide
  | succ k ih =>
    rw [show 4*(16+(k+1))=4*(16+k)+4 by omega,pow_add]
    norm_num only [show (2:ℕ)^4=16 by decide]
    omega

/-- Every positive finite Sidon set has a dyadic scale satisfying threshold
60, throughout a window depending only on its starting index. -/
theorem scale_sixty {S : Finset ℕ} (sid : IsSidon (S:Set ℕ)) (pos : 0∉S)
    {n : ℕ} (hn : 16≤n) :
    ∃ s ∈ Ioc (804*n) (1596*n), 60*count S (2^s)^2*s ≤ 512*2^s := by
  let j := 800*n
  let K := 796*n
  let H := (2:ℕ)^j
  let T := (2:ℕ)^K
  let h := (2:ℕ)^(799*n)
  let m := marks S j 0
  let M := marks S j K
  let E := energy (excess S j) K
  have hH : 0<H := by dsimp [H]; positivity
  have hT : 0<T := by dsimp [T]; positivity
  have hh : 0<h := by dsimp [h]; positivity
  have size : 65536 ≤ (2 : ℕ)^n := by
    change (2 : ℕ)^16 ≤ 2^n
    exact Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) hn
  have cutoff : j+K=1596*n := by dsimp [j,K]; omega
  have base : m^2≤4*H := by simpa [m,H,marks] using count_sq sid pos hH
  have terminal : M≤2*(2:ℕ)^(798*n) := by
    have v := count_sq sid pos (show 0<(2:ℕ)^(j+K) by positivity)
    change M^2≤4*(2:ℕ)^(j+K) at v
    rw [cutoff,show 1596*n=(798*n)*2 by omega,pow_mul] at v
    by_contra! high
    nlinarith only [v,Nat.pow_le_pow_left (show 2*2^(798*n)+1≤M by omega) 2,
      Nat.zero_le ((2:ℕ)^(798*n))]
  have hw : 32768*h≤H := by
    have v := Nat.mul_le_mul_right h (show 32768≤(2:ℕ)^n by omega)
    have e : 2^n*h=H := by
      dsimp [h,H,j]
      rw [←pow_add,show n+799*n=800*n by omega]
    simpa only [e] using v
  have hm : 32768*M≤h := by
    have e : (2:ℕ)^n*2^(798*n)=h := by
      dsimp [h]
      rw [←pow_add,show n+798*n=799*n by omega]
    have v := Nat.mul_le_mul_right ((2:ℕ)^(798*n)) size
    rw [e] at v
    nlinarith only [v,Nat.mul_le_mul_left 32768 terminal]
  have budget : 100*E≤583*T*H := excess_cap hh hw hm (cumulative_rational sid pos j K h hh)
  by_contra! fail
  have cost (i : ℕ) (il : 4*n ≤ i) (iu : i<K) :
      4999*512*2^(j+(i+1)) ≤ 5000*60*(j+(i+1))*(excess S j (i+1))^2 := by
    let c := marks S j (i+1)
    let b := excess S j (i+1)
    have js : j+(i+1)≤1596*n := by dsimp [K] at iu; dsimp [j]; omega
    have thick := fail (j+(i+1)) (mem_Ioc.mpr ⟨by dsimp [j]; omega,js⟩)
    change 512*2^(j+(i+1)) < 60*c^2*(j+(i+1)) at thick
    rw [pow_add] at thick ⊢
    change 512*(H*2^(i+1))<60*c^2*(j+(i+1)) at thick
    have big : 10000*m<c := by
      by_contra! low
      have sq : c^2≤400000000*H := by nlinarith only [Nat.pow_le_pow_left low 2,base]
      have pw := Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (show 4*n ≤ i+1 by omega)
      have lower := Nat.mul_le_mul_left H ((mark_growth hn).trans pw)
      nlinarith only [thick,Nat.mul_le_mul (Nat.mul_le_mul_left 60 sq) js,lower,Nat.zero_le (H*n)]
    have eq : b+m=c := Nat.sub_add_cancel (show m≤c by omega)
    have slope : 9999*c≤10000*b := by omega
    have sq : 4999*c^2≤5000*b^2 := by
      nlinarith only [Nat.pow_le_pow_left slope 2,Nat.zero_le (c^2)]
    change 4999*512*(H*2^(i+1))≤5000*60*(j+(i+1))*b^2
    nlinarith only [thick,Nat.mul_le_mul_right (60*(j+(i+1))) sq]
  have low := harmonic_charge (excess S j) (u:=4*n) (by omega)
    (show j=200*(4*n) by dsimp [j]; omega)
    (show K=199*(4*n) by dsimp [K]; omega) cost
  change (4999*512*684331)*(H*T)≤(5000*60*1000000)*E at low
  nlinarith only [low,budget,Nat.mul_pos hH hT]

/-- The exact registered attainability predicate, now for b ≤ 60. -/
theorem small_attainable_sixty (b : ℕ) (hb : b≤60) :
    ∀ J : ℕ, ∃ K ≥ J, ∀ S : Finset ℕ,
      (S:Set ℕ) ⊆ Set.Icc 1 (2^K) → IsSidon (S:Set ℕ) →
      ∃ s ∈ Icc J K, b*(S.filter (·≤2^s)).card^2*s ≤ 512*2^s := by
  intro J
  let n := max 16 J
  have start : J≤n := le_max_right _ _
  refine ⟨1596*n,by omega,?_⟩
  intro S inside sid
  have pos : 0∉S := fun hz => by have hx := (inside hz).1; omega
  obtain ⟨s,hs,cost⟩ := scale_sixty sid pos (show 16≤n from le_max_left _ _)
  obtain ⟨low,high⟩ := mem_Ioc.mp hs
  refine ⟨s,mem_Icc.mpr ⟨by omega,high⟩,?_⟩
  exact (Nat.mul_le_mul_right s (Nat.mul_le_mul_right ((count S (2^s))^2) hb)).trans cost

end W96PeakAttainable
