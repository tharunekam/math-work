import lemmas.ProfileHorizonBridgeC022
import lemmas.HorizonPairCapacityC022
import lemmas.HorizonBlockCapacityC022

/-!
# A necessary separation bound for the coarse sufficient test

Session sess-20261210-0111-c022. This is an obstruction to a particular
estimate, not an obstruction to the conclusion about good horizons.
It uses marked-gap consistency (3727), the original-gap transfer of cca8,
and the finite profile test developed from W96, 6b31, e7c4 and polarized-9c42.
-/

namespace CoarseHorizonObstructionC022

open Finset EndpointGapInvolution AssignedProxyWeightCCA8 AssignedHorizonMassCCA8
  WeightedSidonCollisionC022 ProfileHorizonBridgeC022

/-- Rounding up the bin count, including the endpoint 2H-1. -/
theorem bin_covers {H K : ℕ} (hK : 1 ≤ K) :
    H ≤ WeightedSumsetLowerC022.binCount (2*H-1) K * K := by
  let Q := WeightedSumsetLowerC022.binCount (2*H-1) K
  have h : 2*H-1 ≤ Q*(K+1) := by
    have h1 := Nat.mod_lt (2*H-1+K) (show 0 < K+1 by omega)
    have h2 := Nat.mod_add_div (2*H-1+K) (K+1)
    dsimp [Q, WeightedSumsetLowerC022.binCount]
    rw [Nat.mul_comm _ (K+1)]
    omega
  have hq : Q ≤ Q*K := by simpa only [mul_one] using Nat.mul_le_mul_left Q hK
  rw [Nat.mul_add, Nat.mul_one] at h
  change H ≤ Q*K
  omega

/-- Even after discarding the horizon threshold term, a passing test
requires W > 2F. The diagonal n cannot pay for this loss. -/
theorem necessary_slack {H K Q n Z W V M F q X : ℕ}
    (hq : 1 ≤ Q) (hcover : H ≤ Q*K)
    (hZ : Z ≤ n + 2*H) (hW : W^2 ≤ V + 2*H*M^2)
    (htest : Q * (q * ((n + 2*K)*V + 2*(n+K)*K*M^2 + 4*K*(W*F)) + X)
      < q * (W^2 * Z)) : 2*F < W := by
  by_contra h
  have hsmall : W ≤ 2*F := Nat.le_of_not_gt h
  have hV : V ≤ Q*V := by simpa only [one_mul] using Nat.mul_le_mul_right V hq
  have hW' : W^2 ≤ Q*V + 2*(Q*K)*M^2 :=
    hW.trans (Nat.add_le_add hV
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hcover)))
  have aux : W^2 * Z ≤ Q * ((n + 2*K)*V + 2*(n+K)*K*M^2 + 4*K*(W*F)) := by
    calc
      W^2 * Z ≤ W^2 * (n+2*H) := Nat.mul_le_mul_left _ hZ
      _ = W^2 * n + 2*H*(W*W) := by ring
      _ ≤ (Q*V + 2*(Q*K)*M^2) * n + 2*(Q*K)*(W*(2*F)) :=
        Nat.add_le_add (Nat.mul_le_mul_right _ hW')
          (Nat.mul_le_mul (Nat.mul_le_mul_left _ hcover) (Nat.mul_le_mul_left _ hsmall))
      _ = Q * (n*V + 2*n*K*M^2 + 4*K*(W*F)) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.add_le_add
        (Nat.mul_le_mul_right _ (Nat.le_add_right _ _))
        (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
          (Nat.mul_le_mul_left _ (Nat.le_add_right _ _))))) _)
  apply (Nat.not_le_of_gt htest)
  apply (Nat.mul_le_mul_left q aux).trans
  rw [Nat.mul_left_comm q]
  exact Nat.mul_le_mul_left Q (Nat.le_add_right _ _)

/-- If T·D < W, the quadratic moment cap bounds T independently of D. -/
theorem remove_scale {D W T U J : ℕ} (hT : 1 ≤ T)
    (hslack : T * D < W) (hW : W^2 ≤ D*W + 8*D^2*U*(J+1)) :
    T*(T-1) < 8*U*(J+1) := by
  have hge : D ≤ T * D := by simpa only [one_mul] using Nat.mul_le_mul_right D hT
  have hstep : (T-1)*D < W-D := by
    rw [Nat.sub_mul, one_mul]
    omega
  have hpos : 0 < W := by omega
  apply Nat.lt_of_mul_lt_mul_right
    (a := D^2)
  calc
    T*(T-1) * D^2 = (T*D) * ((T-1)*D) := by ring
    _ ≤ W * ((T-1)*D) := Nat.mul_le_mul_right _ hslack.le
    _ < W * (W-D) := Nat.mul_lt_mul_of_pos_left hstep hpos
    _ ≤ 8*D^2*U*(J+1) := by
      rw [Nat.mul_sub, Nat.mul_comm W D, ← Nat.pow_two]
      omega
    _ = 8*U*(J+1) * D^2 := by ring

/-- Necessary condition on *any* proposed allowance F. No condition on
the full endpoint means or the assumed prefix profile is needed here. -/
theorem test_requires_weight {b : ℕ → ℕ} (code : Consistent b)
    (I P : Finset ℕ) (R : ℕ → Finset ℕ) (B : ℕ → ℕ)
    (H K D J m F p q U r : ℕ)
    (hH : 0 < H) (hK : 0 < K) (hm : 0 < m)
    (hP : ∀ a ∈ P, Mark b a) (hPb : ∀ a ∈ P, m ≤ a ∧ a ≤ H)
    (hR : ∀ i ∈ I, ∀ x ∈ R i, Mark b x)
    (hRb : ∀ i ∈ I, ∀ x ∈ R i, B i < x ∧ x ≤ B i + H)
    (hdis : ∀ i ∈ I, ∀ k ∈ I, ∀ x ∈ R i, x ∈ R k → i = k)
    (htest : test I P R H K D J m F p q U r) :
    2*F < ∑ a ∈ P, proxyWeight D a := by
  have hQ : 1 ≤ WeightedSumsetLowerC022.binCount (2*H-1) K := by
    apply Nat.div_pos <;> omega
  have hZ := HorizonBlockCapacityC022.block_second_moment_le code I R B H hR hRb hdis
  have hW : (∑ a ∈ P, proxyWeight D a)^2 ≤
      (∑ a ∈ P, proxyWeight D a ^ 2) + 2*H*proxyWeight D m^2 := by
    rw [HorizonPairCapacityC022.sum_square_eq]
    exact Nat.add_le_add_left
      (HorizonBlockCapacityC022.low_pair_mass_le code P (proxyWeight D) H
        (proxyWeight D m) hP (fun a ha => (hPb a ha).2)
        (fun a ha => proxy_cap D hm (hPb a ha).1)) _
  exact necessary_slack hQ (bin_covers hK) hZ hW htest

/-- For the profile-free fallback, the shell separation parameter must
obey a quadratic bound. In particular it cannot grow linearly with J
along an unbounded sequence with uniformly bounded U. -/
theorem coarse_test_obstruction {b : ℕ → ℕ} (code : Consistent b)
    (I P : Finset ℕ) (R : ℕ → Finset ℕ) (B : ℕ → ℕ)
    (H K D J m s p q U r : ℕ)
    (hH : 0 < H) (hK : 0 < K) (hm : 0 < m)
    (hP : ∀ a ∈ P, Mark b a) (hPb : ∀ a ∈ P, m ≤ a ∧ a ≤ H)
    (hR : ∀ i ∈ I, ∀ x ∈ R i, Mark b x)
    (hRb : ∀ i ∈ I, ∀ x ∈ R i, B i < x ∧ x ≤ B i + H)
    (hdis : ∀ i ∈ I, ∀ k ∈ I, ∀ x ∈ R i, x ∈ R k → i = k)
    (hHJ : H ≤ 4^J) (hmean : ∀ j ≤ J, endpointMass b (4^j) ≤ U * 4^j)
    (htest : test I P R H K D J m (4*(s+1)*D) p q U r) :
    8*(s+1)*(8*(s+1)-1) < 8*U*(J+1) := by
  have hW := HorizonPairCapacityC022.proxy_square_capacity code P D J U hP
    (fun a ha => (hPb a ha).2.trans hHJ) hmean
  have hslack := test_requires_weight code I P R B H K D J m (4*(s+1)*D) p q U r
    hH hK hm hP hPb hR hRb hdis htest
  rw [show 2*(4*(s+1)*D) = 8*(s+1)*D by ring] at hslack
  exact remove_scale (by omega) hslack hW

end CoarseHorizonObstructionC022

#print axioms CoarseHorizonObstructionC022.bin_covers
#print axioms CoarseHorizonObstructionC022.necessary_slack
#print axioms CoarseHorizonObstructionC022.remove_scale
#print axioms CoarseHorizonObstructionC022.test_requires_weight
#print axioms CoarseHorizonObstructionC022.coarse_test_obstruction

