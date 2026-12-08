import LogCriticalBudget
import ConcretePrimeCode

/-! Binary volumes of the actual prime moduli in the mixed-radix Sidon construction. -/

namespace DenseSidon.MixedRadix.ActualVolume

open Critical (rate rate_bounds loss_transfer)
open LogCritical (width width_small width_cap)

noncomputable def mass (k : ℕ) : ℕ := (moduli primeModulus 0 k).prod
noncomputable def volume (k : ℕ) : ℕ := (mass k).log2

theorem mass_succ (k : ℕ) : mass (k+1) = primeModulus k * mass k := by
  simp [mass,moduli]

theorem mass_pos (k : ℕ) : 0 < mass k := by
  induction k with
  | zero => simp [mass,moduli]
  | succ k ih => rw [mass_succ]; exact Nat.mul_pos (primeModulus_spec k).1.pos ih

theorem volume_floor (k : ℕ) :
    2^(volume k) ≤ mass k ∧ mass k < 2^(volume k+1) :=
  ⟨Nat.log2_self_le (mass_pos k).ne',Nat.lt_log2_self⟩

theorem volume_step (k : ℕ) :
    volume k+(2*k+1) ≤ volume (k+1) ∧ volume (k+1) ≤ volume k+(2*k+2) := by
  obtain ⟨_,lo,hi⟩ := primeModulus_spec k
  have left := Nat.mul_le_mul (volume_floor k).1 lo.le
  have right := Nat.mul_lt_mul_of_pos_right (volume_floor k).2 (primeModulus_spec k).1.pos
  have cap := Nat.mul_le_mul_left (2^(volume k+1)) hi
  have upper : mass (k+1) < 2^(volume k+(2*k+2)+1) := by
    rw [show volume k+(2*k+2)+1=(volume k+1)+(2*k+2) by omega,Nat.pow_add,mass_succ,Nat.mul_comm (primeModulus k)]
    exact right.trans_le cap
  have lower : 2^(volume k+(2*k+1)) ≤ mass (k+1) := by
    rw [Nat.pow_add,mass_succ,Nat.mul_comm (primeModulus k)]
    exact left
  exact ⟨(Nat.le_log2 (mass_pos _).ne').mpr lower,
    Nat.le_of_lt_succ ((Nat.log2_lt (mass_pos _).ne').mpr upper)⟩

theorem volume_bounds (k : ℕ) : k*k ≤ volume k ∧ volume k ≤ k*k+k := by
  induction k with
  | zero => norm_num [volume,mass,moduli]
  | succ k ih =>
    obtain ⟨lo,hi⟩ := volume_step k
    have e : (k+1)*(k+1)=k*k+(2*k+1) := by ring
    rw [e]
    omega

theorem split_mass (s n : ℕ) :
    (moduli primeModulus s n).prod * mass s = mass (s+n) := by
  induction n with
  | zero => simp [moduli]
  | succ n ih =>
    rw [Nat.add_succ,mass_succ]
    simpa only [moduli,List.prod_cons,Nat.mul_assoc] using congrArg (fun x => primeModulus (s+n)*x) ih

noncomputable def labels (k : ℕ) : ℕ := ⌊rate*(volume k:ℝ)-8*(width k:ℝ)⌋₊
noncomputable def deletions (k : ℕ) : ℕ := ⌊rate*(volume k:ℝ)-24*(width k:ℝ)⌋₊

theorem volume_real (k : ℕ) : (k:ℝ)^2 ≤ (volume k:ℝ) := by
  rw [pow_two]
  exact_mod_cast (volume_bounds k).1

theorem cap_nonneg {k : ℕ} (hk : 32 ≤ k) : 0 ≤ rate*(volume k:ℝ)-8*(width k:ℝ) := by
  have lo := mul_le_mul_of_nonneg_left (volume_real k) (show 0≤rate by linarith [rate_bounds.1])
  linarith only [lo,LogCritical.cap_nonneg hk]

theorem collision_exponent {k s : ℕ} (hk : 32≤k) (hs : 32≤s)
    (overlap : volume s ≤ labels k+labels s) :
    2*(labels k+labels s) ≤ volume k+deletions k := by
  have a : (labels k:ℝ) ≤ rate*(volume k:ℝ)-8*(width k:ℝ) := Nat.floor_le (cap_nonneg hk)
  have b : (labels s:ℝ) ≤ rate*(volume s:ℝ)-8*(width s:ℝ) := Nat.floor_le (cap_nonneg hs)
  have cr : (volume s:ℝ) ≤ (labels k:ℝ)+labels s := by exact_mod_cast overlap
  have transfer := loss_transfer a b cr
  have penalty := mul_nonneg (show 0≤rate by linarith [rate_bounds.1])
    (show (0:ℝ)≤8*(width k:ℝ)+8*(width s:ℝ) by positivity)
  have f : rate*(volume k:ℝ)-24*(width k:ℝ) < (deletions k:ℝ)+1 := Nat.lt_floor_add_one _
  have rr : 2*((labels k:ℝ)+(labels s:ℝ)) < (volume k:ℝ)+(deletions k:ℝ)+1 := by
    nlinarith only [transfer,penalty,f,show (0:ℝ)≤width s by positivity]
  have nn : 2*(labels k+labels s)<volume k+deletions k+1 := by exact_mod_cast rr
  omega

/-- The actual unsigned interval volumes bound the full signed collision list. -/
theorem list_size {q r A B k s : ℕ} (xs : List ℕ) (nxs : xs.length ≤ B)
    (hk : 32≤k) (hs : 32≤s) (lowMass : mass s ≤ q) (hit : q ≤ A*B)
    (combined : mass k ≤ q*r) (high : A ≤ 2^(labels k)) (low : B ≤ 2^(labels s)) :
    (collisionList q r (A*B/q) (A/r) xs).length ≤ 2^(2+deletions k) := by
  have cap := (volume_floor s).1.trans (lowMass.trans (hit.trans (Nat.mul_le_mul high low)))
  rw [←Nat.pow_add] at cap
  have heights : volume s ≤ labels k+labels s := by
    by_contra! h
    exact (Nat.not_lt_of_ge cap) (Nat.pow_lt_pow_right (by decide : 1<2) h)
  have ex := collision_exponent hk hs heights
  let count := (collisionList q r (A*B/q) (A/r) xs).length
  have start := Nat.mul_le_mul_left count ((volume_floor k).1.trans combined)
  have vol := collisionList_volume q r A B xs nxs
  have top := Nat.mul_le_mul_left 4 (Nat.mul_le_mul (Nat.mul_le_mul high high) (Nat.mul_le_mul low low))
  have form : 4*((2^(labels k)*2^(labels k))*(2^(labels s)*2^(labels s))) =
      2^(2+((labels k+labels k)+(labels s+labels s))) := by simp only [Nat.pow_add]
  have last := Nat.pow_le_pow_right (by decide : 0<2) (show
    2+((labels k+labels k)+(labels s+labels s)) ≤ (2+deletions k)+volume k by omega)
  rw [←form,Nat.pow_add] at last
  exact Nat.le_of_mul_le_mul_right (start.trans (vol.trans (top.trans last))) (Nat.pow_pos (by decide : 0<2))

/-- A word of height k has 4^k times the actual modulus product as its mixed-radix capacity. -/
noncomputable def cutoff (k : ℕ) : ℕ := 2^(2*k)*mass k

theorem endpoint_exponent (k : ℕ) : cutoff k < 2^(volume k+2*k+1) := by
  rw [cutoff,show volume k+2*k+1=2*k+(volume k+1) by omega,Nat.pow_add]
  exact Nat.mul_lt_mul_of_pos_left (volume_floor k).2 (Nat.pow_pos (by decide : 0<2))

theorem next_endpoint_exponent (k : ℕ) : cutoff (k+1) < 2^(volume k+4*k+5) := by
  apply (endpoint_exponent (k+1)).trans_le
  exact Nat.pow_le_pow_right (by decide : 0<2) (by have bound := (volume_step k).2; omega)

end DenseSidon.MixedRadix.ActualVolume

#print axioms DenseSidon.MixedRadix.ActualVolume.volume_step
#print axioms DenseSidon.MixedRadix.ActualVolume.list_size
#print axioms DenseSidon.MixedRadix.ActualVolume.next_endpoint_exponent
