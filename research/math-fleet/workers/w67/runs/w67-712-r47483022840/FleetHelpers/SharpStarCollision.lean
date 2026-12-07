import FleetHelpers.StarPartitions

namespace FleetHelpers.SharpStarCollision
open Finset FleetHelpers.StarIncidence FleetHelpers.StarPartitions FleetHelpers.AllRankStars

theorem desc_mono {d m : ℕ} (hd : d≤m) (j : ℕ) : d.descFactorial j≤m.descFactorial j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Nat.descFactorial_succ,Nat.descFactorial_succ]
    exact Nat.mul_le_mul (Nat.sub_le_sub_right hd _) ih

/-- A positive number of different successful leaves costs at least one successful first leaf. -/
theorem first_leaf {d m : ℕ} (hd : d≤m) (j : ℕ) :
    m*d.descFactorial (j+1) ≤ d*m.descFactorial (j+1) := by
  cases d with
  | zero => simp [Nat.zero_descFactorial_succ]
  | succ d =>
    cases m with
    | zero => omega
    | succ m =>
      have h := Nat.mul_le_mul_left ((m+1)*(d+1)) (desc_mono (Nat.le_of_succ_le_succ hd) j)
      simpa [Nat.succ_descFactorial_succ,Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using h

/-- The contribution of every repeated-leaf pattern is bounded by its first-leaf marginal.
This is the finite-population correction retaining the exact chance of distinct leaves. -/
theorem sharp {d m k : ℕ} (hd : d≤m) (hk : 0<k) :
    m*d^k+d*m.descFactorial k ≤ m*d.descFactorial k+d*m^k := by
  have truncated (a : ℕ) :
      a^k = (∑ j∈range k,Nat.stirlingSecond k j*a.descFactorial j)+a.descFactorial k := by
    rw [raw,Finset.sum_range_succ,Nat.stirlingSecond_self,one_mul]
  have point (j : ℕ) (_ : j∈range k) :
      m*(Nat.stirlingSecond k j*d.descFactorial j)≤
      d*(Nat.stirlingSecond k j*m.descFactorial j) := by
    cases j with
    | zero =>
      obtain ⟨t,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
      simp
    | succ j =>
      have h := Nat.mul_le_mul_left (Nat.stirlingSecond k (j+1)) (first_leaf hd j)
      simpa only [Nat.mul_left_comm,Nat.mul_assoc,Nat.mul_comm] using h
  have h := Finset.sum_le_sum point
  rw [← Finset.mul_sum,← Finset.mul_sum] at h
  rw [truncated d,truncated m,Nat.mul_add,Nat.mul_add]
  omega

/-- Integer form of the sharp collision correction on an actual uniform edge family. -/
theorem physical {n r k : ℕ} (hk : 0<k) (F : Finset (Finset (Fin n))) (hu : ∀ e∈F,e.card=r+1) :
    (n-r)*(∑ C∈univ.powersetCard r,(leaves F C).card^k)+
      (n-r).descFactorial k*((r+1)*F.card) ≤
    (n-r)*k.factorial*(∑ T∈univ.powersetCard (r+k),(centres F T r k).card)+
      (n-r)^k*((r+1)*F.card) := by
  classical
  let I := (univ : Finset (Fin n)).powersetCard r
  let d := fun C : Finset (Fin n) => (leaves F C).card
  have point (C : Finset (Fin n)) (hc : C∈I) :
      (n-r)*(d C)^k+(n-r).descFactorial k*d C ≤
      (n-r)*k.factorial*(d C).choose k+(n-r)^k*d C := by
    have h : d C≤n-r := by simpa [d] using link_le r F (mem_powersetCard.mp hc).2
    simpa only [Nat.descFactorial_eq_factorial_mul_choose,Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm]
      using sharp h hk
  have h := Finset.sum_le_sum point
  simp only [sum_add_distrib,← Finset.mul_sum] at h
  have deg : (∑ C∈I,d C)=(r+1)*F.card := sum_links r F hu
  have incidence' : (∑ C∈I,(d C).choose k) = ∑ T∈univ.powersetCard (r+k),(centres F T r k).card :=
    (incidence F r k).symm
  rwa [deg,incidence'] at h

end FleetHelpers.SharpStarCollision
