import Converse

/-! A fixed power of a logarithm above linear growth for the two actual
Jacobsthal functions. The base-two floor is convenient for integer grids.
Multiplicative constants can be absorbed into one additional logarithm. -/
namespace WheelPrimeCompression

def PolylogOverLinear (f : ℕ → ℕ) : Prop :=
  ∃ A K : ℕ, ∀ k ≥ K, f k ≤ k*(k.log2+1)^A

private theorem log2_bound {v e : ℕ} (pos : 0<v) (bound : v≤2^e) : v.log2≤e := by
  by_contra! bad
  have high : 2^(e+1)≤v := (Nat.le_log2 pos.ne').mp bad
  have strict : 2^e<2^(e+1) := Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self e)
  omega

/-- The least power above k has at most one grid-base factor of overshoot.
The numerical constraints allow both the grid exponent and its base to grow. -/
theorem logarithmic_grid {k n D : ℕ} (pos : 0<k) (size : k≤2^n)
    (large : 100≤n) (degree : 4≤D) (bounded : D≤n) :
    ∃ r : ℕ, k≤(n^D)^r ∧ (n^D)^r≤k*n^D ∧ 8*(r+6)<n^D ∧
      ((n^D)^(r+6)).log2+1≤n^4 := by
  let t := n^D
  have np : 0<n := by omega
  have n2 : n^2≤t := Nat.pow_le_pow_right np (by omega : 2≤D)
  have nle : n≤t := by
    calc n = n^1 := (pow_one n).symm
         _ ≤ t := Nat.pow_le_pow_right np (by omega : 1≤D)
  have tp : 0<t := by omega
  have kn : k≤t^n := size.trans (Nat.pow_le_pow_left (by omega : 2≤t) n)
  have possible : ∃ r : ℕ,k≤t^r := ⟨n,kn⟩
  let r := Nat.find possible
  have fits : k≤t^r := Nat.find_spec possible
  have rn : r≤n := Nat.find_min' possible kn
  have tight : t^r≤k*t := by
    by_cases zero : r=0
    · rw [zero,pow_zero]
      exact Nat.mul_pos pos tp
    · have prior : t^(r-1)<k :=
        Nat.lt_of_not_ge (Nat.find_min possible (show r-1<r by omega))
      calc t^r=t^(r-1)*t := by rw [←pow_succ,show r-1+1=r by omega]
           _≤k*t := Nat.mul_le_mul_right _ prior.le
  have many : 8*(r+6)<t := by
    have step : 16*n≤n^2 := by
      simpa only [pow_two] using Nat.mul_le_mul_right n (show 16≤n by omega)
    omega
  have exponent : n*D*(r+6) ≤ n*n*(2*n) :=
    Nat.mul_le_mul (Nat.mul_le_mul_left n bounded) (by omega)
  have three : 1≤n^3 := Nat.pow_pos np
  have headroom : n*n*(2*n)+1≤n^4 := by
    calc n*n*(2*n)+1≤n^3*3 := by nlinarith only [three]
         _≤n^3*n := Nat.mul_le_mul_left _ (by omega : 3≤n)
         _=n^4 := by ring
  have powBound : t^(r+6) ≤ 2^(n*D*(r+6)) := by
    calc (n^D)^(r+6) ≤ ((2^n)^D)^(r+6) :=
           Nat.pow_le_pow_left (Nat.pow_le_pow_left (show n≤2^n from Nat.lt_two_pow_self.le) D) (r+6)
         _=2^(n*D*(r+6)) := by simp only [←pow_mul,Nat.mul_assoc]
  have baseLog := log2_bound (Nat.pow_pos tp) powBound
  exact ⟨r,fits,tight,many,by omega⟩

theorem polylog_jacobsthal_of_polylog_Y (hyp : PolylogOverLinear Erdos687.Y) :
    PolylogOverLinear Erdos970.jacobsthalFunction := by
  obtain ⟨A,K,old⟩ := hyp
  let D := 4*(A+1)
  let M := max 100 D
  refine ⟨D*8+1,max K (2^M),?_⟩
  intro k hk
  let n := k.log2+1
  let t := n^D
  have oldCut : K≤k := (le_max_left _ _).trans hk
  have threshold : 2^M≤k := (le_max_right _ _).trans hk
  have kp : 0<k := (Nat.pow_pos (by decide : 0<2)).trans_le threshold
  have Mn : M≤k.log2 := (Nat.le_log2 kp.ne').mpr threshold
  have big : 100≤n := (le_max_left 100 D).trans (Mn.trans (by dsimp [n]; omega))
  have boundD : D≤n := (le_max_right 100 D).trans (Mn.trans (by dsimp [n]; omega))
  have deg : 4≤D := by dsimp [D]; omega
  have np : 0<n := by omega
  have tp : 0<t := Nat.pow_pos np
  obtain ⟨r,fit,tight,large,digits⟩ := logarithmic_grid kp
    (show k≤2^n from Nat.lt_log2_self.le) big deg boundD
  let z := t^(r+6)
  have enough : k≤z := fit.trans (Nat.pow_le_pow_right tp (by omega : r≤r+6))
  have price : (z.log2+1)^A≤t := by
    calc _≤(n^4)^A := Nat.pow_le_pow_left digits _
         _=n^(4*A) := (pow_mul n 4 A).symm
         _≤t := Nat.pow_le_pow_right np (by dsimp [D]; omega : 4*A≤D)
  have y : Erdos687.Y (t^(r+6))≤t^(r+7) := by
    calc Erdos687.Y z≤z*(z.log2+1)^A := old z (oldCut.trans enough)
         _≤z*t := Nat.mul_le_mul_left _ price
         _=t^(r+7) := (pow_succ t (r+6)).symm
  have main := jacobsthal_on_power_grid t r k large fit y
  change Erdos970.jacobsthalFunction k ≤ k*n^(D*8+1)
  calc
    _ ≤ t^(r+7)+1 := main
    _ ≤ (k*t)*t^7+1 := by rw [pow_add]; exact Nat.add_le_add_right (Nat.mul_le_mul_right _ tight) 1
    _ = k*t^8+1 := by ring
    _ = k*n^(D*8)+1 := by rw [show t^8=n^(D*8) from (pow_mul n D 8).symm]
    _ ≤ (k*n^(D*8))*n := by
      have positive : 0<k*n^(D*8) := Nat.mul_pos kp (Nat.pow_pos np)
      have twice := Nat.mul_le_mul_left (k*n^(D*8)) (show 2≤n by omega)
      omega
    _ = k*n^(D*8+1) := by rw [pow_succ]; ring

theorem polylog_Y_iff_polylog_jacobsthal :
    PolylogOverLinear Erdos687.Y ↔ PolylogOverLinear Erdos970.jacobsthalFunction := by
  refine ⟨polylog_jacobsthal_of_polylog_Y,?_⟩
  rintro ⟨A,K,bound⟩
  refine ⟨A,K,fun k hk => ?_⟩
  have count : k.primesLE.card≤k := by
    rw [Nat.primesLE_eq_filter_Ioc_zero]
    simpa using (Finset.card_filter_le (Finset.Ioc 0 k) Nat.Prime)
  exact (Y_lt_jacobsthal count).le.trans (bound k hk)

#print axioms logarithmic_grid
#print axioms polylog_jacobsthal_of_polylog_Y
#print axioms polylog_Y_iff_polylog_jacobsthal
end WheelPrimeCompression
