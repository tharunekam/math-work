import IntervalDefect

/-! The exact fixed-period gcd formula used to generate attainable ratios. -/
namespace JSP550Periodic
open Finset JSP550Defect

private theorem interval_nz (n k : ℕ) : lcmInterval n k ≠ 0 := by
  apply Finset.lcm_ne_zero_iff.mpr
  intro a ha
  have h := (mem_Ioc.mp ha).1
  exact Nat.ne_of_gt (by change 0<a; omega)

private theorem initial_mono {j k : ℕ} (hjk : j ≤ k) : lcmInterval 0 j ∣ lcmInterval 0 k := by
  apply Finset.lcm_mono
  intro a ha
  exact mem_Ioc.mpr ⟨(mem_Ioc.mp ha).1,(mem_Ioc.mp ha).2.trans (by omega)⟩

theorem initial_dvd_window (n k : ℕ) : lcmInterval 0 k ∣ lcmInterval n k := by
  apply Finset.lcm_dvd
  intro a ha
  obtain ⟨ha,hak⟩ := mem_Ioc.mp ha
  have hp : 0 < a := ha
  let u := a*(n/a+1)
  have hu : n < u := Nat.lt_mul_div_succ n hp
  have hv : u ≤ n+k := by
    dsimp [u]
    rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm a (n/a)]
    have := Nat.div_mul_le_self n a
    omega
  exact (Nat.dvd_mul_right a (n/a+1)).trans (Finset.dvd_lcm (f := id) (mem_Ioc.mpr ⟨hu,hv⟩))

private theorem next_window (n k : ℕ) :
    lcmInterval n (k+1) = (n+k+1).lcm (lcmInterval n k) := by
  have h : Ioc n (n+(k+1)) = insert (n+k+1) (Ioc n (n+k)) := by
    ext j; simp only [mem_Ioc, mem_insert]; omega
  unfold lcmInterval
  rw [h,lcm_insert]; rfl

private theorem gcd_lcm {t a b : ℕ} (ht : t ≠ 0) (ha : a ≠ 0) (hb : b ≠ 0) :
    t.gcd (a.lcm b) = (t.gcd a).lcm (t.gcd b) := by
  have hta := Nat.gcd_ne_zero_left (n := a) ht
  have htb := Nat.gcd_ne_zero_left (n := b) ht
  apply Nat.eq_of_factorization_eq' (Nat.gcd_ne_zero_left ht) (Nat.lcm_ne_zero hta htb)
  rw [Nat.factorization_gcd ht (Nat.lcm_ne_zero ha hb), Nat.factorization_lcm ha hb,
    Nat.factorization_lcm hta htb, Nat.factorization_gcd ht ha, Nat.factorization_gcd ht hb]
  ext p
  change min _ (max _ _) = max (min _ _) (min _ _)
  omega

def clippedProduct (T n : ℕ) : ℕ → ℕ
  | 0 => 1
  | k+1 => T.gcd (n+k+1) * clippedProduct T n k

theorem clipped_eq (T n k : ℕ) (hT : T ≠ 0) (hperiod : lcmInterval 0 k ∣ T) :
    clippedProduct T n k = blockDefect n k * T.gcd (lcmInterval n k) := by
  induction k with
  | zero => simp [clippedProduct, blockDefect, lcmInterval]
  | succ j ih =>
    have hj : lcmInterval 0 j ∣ T := (initial_mono (Nat.le_succ _)).trans hperiod
    let x := n+j+1
    let v := lcmInterval n j
    let g := x.gcd v
    have hx : x ≠ 0 := by dsimp [x]; omega
    have hv : v ≠ 0 := interval_nz _ _
    have hgT : g ∣ T := by
      change (n+j+1).gcd (lcmInterval n j) ∣ T
      rw [endpoint_gcd]
      exact (Nat.gcd_dvd_right _ _).trans hj
    have hcommon : (T.gcd x).gcd (T.gcd v) = g := by
      apply Nat.dvd_antisymm
      · exact Nat.dvd_gcd ((Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_right _ _))
          ((Nat.gcd_dvd_right _ _).trans (Nat.gcd_dvd_right _ _))
      · exact Nat.dvd_gcd (Nat.dvd_gcd hgT (Nat.gcd_dvd_left _ _))
          (Nat.dvd_gcd hgT (Nat.gcd_dvd_right _ _))
    have hstep : T.gcd x * T.gcd v = g * T.gcd (x.lcm v) := by
      rw [← Nat.gcd_mul_lcm (T.gcd x) (T.gcd v), hcommon, gcd_lcm hT hx hv]
    rw [clippedProduct, blockDefect, ih hj, next_window, ← endpoint_gcd]
    change T.gcd x * (blockDefect n j * T.gcd v) = (g * blockDefect n j) * T.gcd (x.lcm v)
    calc
      _ = (T.gcd x * T.gcd v) * blockDefect n j := by ac_rfl
      _ = _ := by rw [hstep]; ac_rfl

/-- The fixed period T=lcm(1,...,k) suffices for computing the exact defect
at any start by multiplying gcds of the k terms with T and dividing by T. -/
theorem fixed_gcd_product (n k : ℕ) :
    clippedProduct (lcmInterval 0 k) n k = blockDefect n k * lcmInterval 0 k := by
  rw [clipped_eq _ _ _ (interval_nz _ _) dvd_rfl, Nat.gcd_eq_left (initial_dvd_window n k)]

theorem defect_from_period (n k : ℕ) :
    blockDefect n k = clippedProduct (lcmInterval 0 k) n k / lcmInterval 0 k := by
  rw [fixed_gcd_product, Nat.mul_div_cancel _ (Nat.pos_of_ne_zero (interval_nz _ _))]

private theorem shift_clipped (T n k : ℕ) :
    clippedProduct T (n+T) k = clippedProduct T n k := by
  induction k with
  | zero => rfl
  | succ j ih =>
    rw [clippedProduct, clippedProduct, ih, show n+T+j+1 = n+j+1+T by omega]
    rw [Nat.gcd_add_self_right]

theorem defect_periodic (n k : ℕ) :
    blockDefect (n+lcmInterval 0 k) k = blockDefect n k := by
  rw [defect_from_period (n+lcmInterval 0 k) k, shift_clipped, ← defect_from_period]

#print axioms initial_dvd_window
#print axioms fixed_gcd_product
#print axioms defect_from_period
#print axioms defect_periodic
end JSP550Periodic
