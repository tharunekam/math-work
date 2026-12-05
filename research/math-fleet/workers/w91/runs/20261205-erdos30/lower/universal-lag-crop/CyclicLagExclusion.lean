import CyclicLagCrop

/-! Division-free crop criteria and excluded prime powers around a deficient interval. -/

namespace W91.CyclicLagCrop

/-- For a target of H+1 marks, the integer crop endpoint is equivalent to
a strict cross-multiplied budget at every positive interval length. -/
theorem endpoint_le_iff {k M H N : ℕ} (hk : 0<k) (hN : 0<N) :
    endpoint k M (H+1) ≤ N ↔ 2*H*M < 2*k*N+k*(k-1) := by
  unfold endpoint
  rw [Nat.add_sub_cancel,Nat.succ_le_iff,Nat.div_lt_iff_lt_mul (Nat.mul_pos (by decide : 0<2) hk),
    Nat.mul_comm (2*k) N]
  have hpos : 0<N*(2*k) := Nat.mul_pos hN (Nat.mul_pos (by decide) hk)
  omega

/-- Direct application to an actual modular Sidon set, with no division in
the input inequality. -/
theorem of_modular_budget {k M H N : ℕ} [NeZero M] (S : Finset (ZMod M))
    (hs : IsSidon (S : Set (ZMod M))) (hc : S.card=k) (hh : H<k) (hN : 0<N)
    (hfit : 2*H*M < 2*k*N+k*(k-1)) :
    H+1 ≤ Finset.maxSidonSubsetCard (Finset.Icc 1 N) := by
  have h := of_modular S hs hc (H+1) (by omega) hh
  exact h.trans (W38.PrimePowerIntervals.max_interval_mono ((endpoint_le_iff (by omega) hN).2 hfit))

/-- The Bose modulus q²−1 gives the exact final equality case, including for
q=2. The assumption that the ruler contains H+1 marks gives H<q. -/
theorem bose_endpoint_le_iff {q H N : ℕ} (hH : 0<H) (hsize : H<q) (hN : 0<N) :
    endpoint q (q^2-1) (H+1) ≤ N ↔
      (2*H-1)*q < 2*N ∨ ((2*H-1)*q = 2*N ∧ q<2*H) := by
  rw [endpoint_le_iff (by omega : 0<q) hN]
  have hq : 0<q := by omega
  have hq2 : 0<q^2 := pow_pos hq _
  have hsq : q^2-1+1=q^2 := by omega
  have hq1 : q-1+1=q := by omega
  have hH1 : 2*H-1+1=2*H := by omega
  have h1 : 2*H*(q^2-1)+2*H=2*H*q^2 := calc
    _ = 2*H*((q^2-1)+1) := by ring
    _ = _ := by rw [hsq]
  have h2 : (2*H-1)*(q*q)+q*q=2*H*(q*q) := calc
    _ = ((2*H-1)+1)*(q*q) := by ring
    _ = _ := by rw [hH1]
  have h3 : q*(q-1)+q=q*q := calc
    _ = q*((q-1)+1) := by ring
    _ = _ := by rw [hq1]
  let A := (2*H-1)*q
  have he : (A+1)*q+(2*q*N+q*(q-1)) = (2*N*q+2*H)+2*H*(q^2-1) := by
    dsimp only [A]
    nlinarith only [h1,h2,h3]
  have hre : 2*H*(q^2-1) < 2*q*N+q*(q-1) ↔ (A+1)*q < 2*N*q+2*H := by omega
  rw [hre]
  change (A+1)*q < 2*N*q+2*H ↔ A < 2*N ∨ (A=2*N ∧ q<2*H)
  rcases lt_trichotomy A (2*N) with h | h | h
  · have hle : (A+1)*q ≤ 2*N*q := Nat.mul_le_mul_right q (by omega)
    omega
  · rw [h,Nat.add_mul (2*N) 1 q,Nat.one_mul q]
    omega
  · have hle : (2*N+2)*q ≤ (A+1)*q := Nat.mul_le_mul_right q (by omega)
    rw [Nat.add_mul (2*N) 2 q,Nat.two_mul q] at hle
    omega

/-- A prime power in the division-free Bose range supplies the actual
H+1 marks in the prescribed integer interval. -/
theorem of_prime_power_budget {q H N : ℕ} (hq : IsPrimePow q) (hH : 0<H)
    (hsize : H<q) (hN : 0<N)
    (hfit : (2*H-1)*q < 2*N ∨ ((2*H-1)*q = 2*N ∧ q<2*H)) :
    H+1 ≤ Finset.maxSidonSubsetCard (Finset.Icc 1 N) :=
  (of_prime_power hq (H+1) (by omega) hsize).trans
    (W38.PrimePowerIntervals.max_interval_mono ((bose_endpoint_le_iff hH hsize hN).2 hfit))

/-- In the range q<2H, powers through the inclusive floor are excluded. -/
theorem excludes_through_floor {q H N : ℕ} (hH : 0<H) (hsize : H<q) (hqhalf : q<2*H)
    (hN : 0<N) (hbound : Finset.maxSidonSubsetCard (Finset.Icc 1 N) ≤ H)
    (hupper : q≤(2*N)/(2*H-1)) : ¬ IsPrimePow q := by
  intro hq
  have hfit : (2*H-1)*q ≤ 2*N := by
    have h := (Nat.le_div_iff_mul_le (by omega : 0<2*H-1)).1 hupper
    simpa only [Nat.mul_comm q (2*H-1)] using h
  have hok : (2*H-1)*q < 2*N ∨ ((2*H-1)*q=2*N ∧ q<2*H) := by
    rcases lt_or_eq_of_le hfit with h | h
    · exact Or.inl h
    · exact Or.inr ⟨h,hqhalf⟩
  have hle := of_prime_power_budget hq hH hsize hN hok
  omega

end W91.CyclicLagCrop
