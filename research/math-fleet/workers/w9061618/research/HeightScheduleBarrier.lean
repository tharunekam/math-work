import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

/-! A limitation of the digit-height estimate based on the next volume increment. -/

namespace DenseSidon.MixedRadix.HeightSchedule

noncomputable def potential (v : ℕ → ℝ) (k : ℕ) : ℝ := v k/((k:ℝ)*((k:ℝ)+1))

private theorem step {v : ℕ → ℝ} {a : ℝ} {k : ℕ} (hk : 0<k) (nonneg : 0≤v k)
    (small : v (k+1)-v k+2*(k:ℝ) ≤ a*Real.sqrt (v k)) :
    potential v (k+1)+(2-a^2/8)*(k:ℝ)/(((k:ℝ)+1)*((k:ℝ)+2)) ≤ potential v k := by
  have kr : (0:ℝ)<k := by exact_mod_cast hk
  have raw := mul_le_mul_of_nonneg_right small kr.le
  have sq := sq_nonneg (4*Real.sqrt (v k)-a*(k:ℝ))
  have scalar : (k:ℝ)*v (k+1)+(2-a^2/8)*(k:ℝ)^2 ≤ ((k:ℝ)+2)*v k := by
    nlinarith only [raw,sq,Real.sq_sqrt nonneg]
  unfold potential
  push_cast
  rw [show (k:ℝ)+1+1=(k:ℝ)+2 by ring,←add_div]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).2
  calc
    (v (k+1)+(2-a^2/8)*(k:ℝ))*((k:ℝ)*((k:ℝ)+1)) =
      ((k:ℝ)*v (k+1)+(2-a^2/8)*(k:ℝ)^2)*((k:ℝ)+1) := by ring
    _ ≤ (((k:ℝ)+2)*v k)*((k:ℝ)+1) :=
      mul_le_mul_of_nonneg_right scalar (by positivity)
    _ = v k*(((k:ℝ)+1)*((k:ℝ)+2)) := by ring

private theorem decrease_on_block {v : ℕ → ℝ} {a : ℝ} {K : ℕ}
    (hK : 0<K) (ha : 0≤2-a^2/8) (hv : ∀ k, 0≤v k)
    (small : ∀ k, K≤k → k<2*K → v (k+1)-v k+2*(k:ℝ) ≤ a*Real.sqrt (v k)) :
    potential v (2*K)+(2-a^2/8)/6 ≤ potential v K := by
  let d := 2-a^2/8
  let b := d/(6*(K:ℝ))
  have Kpos : (0:ℝ)<K := by exact_mod_cast hK
  have one (k : ℕ) (lo : K≤k) (hi : k<2*K) :
      potential v (k+1)+b ≤ potential v k := by
    have kpos : 0<k := hK.trans_le lo
    have kp : (0:ℝ)<k := by exact_mod_cast kpos
    have u : (k:ℝ)+1 ≤ 2*(K:ℝ) := by exact_mod_cast (show k+1≤2*K by omega)
    have w : (k:ℝ)+2 ≤ 3*(k:ℝ) := by exact_mod_cast (show k+2≤3*k by omega)
    have cross := mul_le_mul u w (by positivity) (by positivity)
    have denom : ((k:ℝ)+1)*((k:ℝ)+2) ≤ (k:ℝ)*(6*(K:ℝ)) := by nlinarith only [cross]
    have amount : b ≤ d*(k:ℝ)/(((k:ℝ)+1)*((k:ℝ)+2)) := by
      dsimp only [b]
      apply (div_le_div_iff₀ (by positivity) (by positivity)).2
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_left denom (show 0≤d from ha)
    have z:=step kpos (hv k) (small k lo hi)
    change potential v (k+1)+d*(k:ℝ)/(((k:ℝ)+1)*((k:ℝ)+2))≤potential v k at z
    linarith only [amount,z]
  have blockSum (j : ℕ) (bound : j≤K) : potential v (K+j)+(j:ℝ)*b ≤ potential v K := by
    induction j with
    | zero => simp
    | succ j ih =>
      have prev := ih (by omega)
      have next := one (K+j) (by omega) (by omega)
      push_cast
      rw [show K+(j+1)=K+j+1 by omega]
      linarith only [prev,next]
  have endp := blockSum K le_rfl
  have total : (K:ℝ)*b=d/6 := by
    dsimp only [b]
    field_simp [ne_of_gt Kpos] <;> ring
  rw [total,←two_mul] at endp
  exact endp

/-- Any nonnegative volume schedule has arbitrarily late stages with excess
exceeding a sqrt(v_k) for every nonnegative a below four. -/
theorem coefficient_barrier (v : ℕ → ℝ) (hv : ∀ k, 0≤v k) {a : ℝ}
    (ha : 0≤a) (four : a<4) (N : ℕ) :
    ∃ k : ℕ, N≤k ∧ a*Real.sqrt (v k) < v (k+1)-v k+2*(k:ℝ) := by
  by_contra! small
  let K := max 1 N
  let d := 2-a^2/8
  have dpos : 0<d := by
    dsimp only [d]
    nlinarith only [mul_pos (show 0<4-a by linarith) (show 0<4+a by linarith)]
  have base : 0<K := lt_of_lt_of_le (by decide : 0<1) (le_max_left _ _)
  have after : N≤K := le_max_right _ _
  have descend (j : ℕ) : potential v (2^j*K)+(j:ℝ)*(d/6) ≤ potential v K := by
    induction j with
    | zero => simp
    | succ j ih =>
      have kpos := Nat.mul_pos (Nat.pow_pos (by decide : 0<2) : 0<2^j) base
      have nk : N≤2^j*K := after.trans (by
        simpa only [Nat.one_mul] using Nat.mul_le_mul_right K
          (show 1≤2^j from Nat.pow_pos (by decide : 0<2)))
      have z := decrease_on_block (a:=a) kpos dpos.le hv (fun k lo _ => small k (nk.trans lo))
      rw [show 2^(j+1)*K=2*(2^j*K) by rw [pow_succ]; ring]
      push_cast
      change potential v (2*(2^j*K))+d/6 ≤ _ at z
      linarith only [z,ih]
  obtain ⟨n,hn⟩ := exists_nat_gt (potential v K/(d/6))
  have beyond := (div_lt_iff₀ (by positivity : 0<d/6)).mp hn
  have nonneg : 0≤potential v (2^n*K) := div_nonneg (hv _) (by positivity)
  linarith only [beyond,descend n,nonneg]

/-- Quadratic volumes attain the limiting coefficient four. -/
theorem quadratic_attainment {ε : ℝ} (positive : 0<ε) :
    ∃ K : ℕ, ∀ k : ℕ, K≤k →
      ((k:ℝ)+1)^2-(k:ℝ)^2+2*(k:ℝ) ≤ (4+ε)*Real.sqrt ((k:ℝ)^2) := by
  obtain ⟨K,bound⟩ := exists_nat_gt (1/ε)
  refine ⟨K,fun k hk => ?_⟩
  have kr : (K:ℝ)≤k := by exact_mod_cast hk
  have room := (div_lt_iff₀ positive).mp (bound.trans_le kr)
  rw [Real.sqrt_sq (by positivity : (0:ℝ)≤k)]
  nlinarith only [room]

end DenseSidon.MixedRadix.HeightSchedule

#print axioms DenseSidon.MixedRadix.HeightSchedule.coefficient_barrier
#print axioms DenseSidon.MixedRadix.HeightSchedule.quadratic_attainment
