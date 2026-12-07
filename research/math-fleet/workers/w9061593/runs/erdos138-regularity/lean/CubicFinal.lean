import CubicActualRow
import CubicStructured
import CubicScale
import FromInverse

namespace E138Regularity.Cubic

open Finset E138Regularity E138Regularity.Straightening OMA.E138Regularity

private theorem balanced_cyclic_zero {P M : ℕ} (hM : 0 < M) (inside : M < P+1)
    (χ : ℕ → Fin 2) : (∑ a : ZMod (P+1), balanced χ M a.val) = 0 := by
  rw [show (∑ a : ZMod (P+1), balanced χ M a.val) = ∑ j ∈ range (P+1), balanced χ M j
    from Fin.sum_univ_eq_sum_range (balanced χ M) (P+1)]
  have sub : Icc 1 M ⊆ range (P+1) := fun j hj => mem_range.mpr ((mem_Icc.mp hj).2.trans_lt inside)
  rw [← sum_subset sub (fun j _ hj => by simp only [balanced,if_neg (fun h => hj (mem_Icc.mpr h))])]
  have red : (∑ j ∈ Icc 1 M, balanced χ M j) =
      ∑ j ∈ Icc 1 M, ((if χ j=0 then 1 else 0:ℝ)-density χ M) :=
    sum_congr rfl (fun j hj => by rw [balanced,if_pos (mem_Icc.mp hj)])
  rw [red,sum_sub_distrib,sum_boole,sum_const,nsmul_eq_mul,Nat.card_Icc]
  rw [show M+1-1 = M by omega]
  unfold density
  rw [mul_comm,div_mul_cancel₀ _ (by exact_mod_cast hM.ne'),sub_self]

/-- Failure of the cubic uniformity bound for either registered order-three
parameter produces an actual subprogression with the registered length
floor and density gain. -/
theorem cubic_step {k P M : ℕ} (hk : k=4 ∨ k=5) (χ : ℕ → Fin 2)
    (prime : (P+1).Prime) (hM : 0 < M) (inside : 2*M < P+1)
    (res : (stepGain k)⁻¹ ≤ stepGain k*(M:ℝ)^stepGain k)
    (failure : ¬cyclicMass (order k) P M χ <
      ((P+1:ℕ):ℝ)^(order k+1)*tolerance k^(2^order k)) :
    ∃ V : Window M, stepGain k*(M:ℝ)^stepGain k ≤ (V.len:ℝ) ∧
      density χ M+stepGain k ≤ density (V.colour χ) V.len := by
  classical
  by_contra none
  let θ := stepGain k
  let X := (M:ℝ)^θ
  let η := Real.exp (-((2:ℝ)^280))
  have hk4 : 4 ≤ k := by omega
  have hθ : 0 < θ := by dsimp [θ,stepGain]; positivity
  have hη : 0 < η := Real.exp_pos _
  have hη1 : η ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (pow_nonneg (by norm_num) 280))
  have pay : 64*θ ≤ η := gain_pays_cubic_bias hk4
  have half : θ ≤ 1/2 := by linarith
  have M1 : (1:ℝ) ≤ M := by exact_mod_cast hM
  have pM : (M:ℝ) ≤ ((P+1:ℕ):ℝ) := by exact_mod_cast (show M ≤ P+1 by omega)
  obtain ⟨scale,host⟩ := admissible_cubic_scales hk4 M1 pM res
  have multiple : 64 ≤ η*X := by
    have hyp : 64/η ≤ X := by simpa only [η,X,θ,Real.exp_neg,div_inv_eq_mul] using host
    linarith [(div_le_iff₀ hη).mp hyp]
  have enough : 2/(η/8) ≤ X := (div_le_iff₀ (by positivity)).mpr (by nlinarith)
  obtain ⟨L,q,A,B,hq,large,leP,corr⟩ := structured_orbit hk prime χ scale failure
  have p1 := M1.trans pM
  have L1 : (1:ℝ) ≤ L := (Real.one_le_rpow p1 (by positivity)).trans large
  have Lpos : 0 < L := by exact_mod_cast L1
  have largeM : (M:ℝ)^(1/(2:ℝ)^280) ≤ (L:ℝ) :=
    (Real.rpow_le_rpow (by positivity) pM (by positivity)).trans large
  have length : X ≤ (L:ℝ)^(1/(4*(2:ℝ)^64)) := cubic_window_scale hk4 M1 largeM
  have quarter : X ≤ (L:ℝ)^(1/4:ℝ) := length.trans (Real.rpow_le_rpow_of_exponent_le L1 (by
    have h : (1:ℝ) ≤ 2^64 := one_le_pow₀ (by norm_num)
    exact one_div_le_one_div_of_le (by norm_num) (by linarith)))
  have spare : 48 ≤ η*(L:ℝ)^(1/4:ℝ) := by linarith [mul_le_mul_of_nonneg_left quarter hη.le]
  let W := Nat.sqrt L
  have wpos : 0 < W := Nat.sqrt_pos.mpr Lpos
  have grid : L < (W+1)^2 := Nat.sqrt_lt'.mp (Nat.lt_succ_self W)
  have wReal : (W:ℝ) ≤ (L:ℝ)^(1/2:ℝ) := Real.nat_sqrt_le_real_sqrt.trans (Real.sqrt_eq_rpow _).le
  obtain ⟨r,hr,hrW,t,d,eqn,small⟩ := short_residue q.val (P+1) W (Nat.succ_pos _) wpos
  have rp : r < P+1 := hrW.trans_lt ((Nat.sqrt_le_sqrt leP).trans_lt (Nat.sqrt_lt_self prime.one_lt))
  have hd := residue_ne_zero prime ⟨hr,rp⟩ ⟨Nat.pos_of_ne_zero ((ZMod.val_ne_zero q).mpr hq),q.val_lt⟩ eqn
  let F (a : ZMod (P+1)) := balanced χ M a.val
  let Z (a : ZMod (P+1)) := ∑ j ∈ range L, (F (a+j • q):ℂ)*localPhase (A a) (B a) j
  apply contradiction_of_rows F L (fun j => j • q) Z hη Lpos (balanced_cyclic_zero hM (by omega) χ)
  · simpa only [ZMod.card, Z, F, η, localPhase, CubicFreezing.phase,
      OMA.AP4Counting.quadraticPhase] using corr
  · intro a
    have row := cyclic_row_bound χ hθ half (Real.rpow_nonneg (by positivity : (0:ℝ) ≤ M) θ) res none hd
      (by exact_mod_cast (Nat.succ_pos P)) (by exact_mod_cast (show M < P+1 by omega)) (A a) (B a)
      hη hη1 hr wpos hrW grid (a:=(a.val:ℤ)) eqn small L1 wReal spare pay enough length
    have same (j : ℕ) : orbitDiscrepancy χ M (a.val:ℤ) q.val (P+1:ℕ) j = F (a+j • q) := by
      have val := cyclic_val a q j
      rw [nsmul_eq_mul]
      unfold orbitDiscrepancy F
      rw [← val,Int.toNat_natCast]
    simpa only [same] using row

/-- The all-colour regular progression conclusion is unconditional for both
orders four and five. -/
theorem uniform_cubic {k : ℕ} (hk : k=4 ∨ k=5) (χ : ℕ → Fin 2) :
    ∃ W : Window (2^(2^(2^(2^(2^(k+9)))))), Good k (W.colour χ) W.len := by
  have hk3 : 3 ≤ k := by omega
  apply uniform_window_of_steps (T := lastStage k) (θ := stepGain k)
    (lengths := fun i => lengthAt (stageLevel k i)) χ
    (le_trans (by omega : lengthAt (stageLevel k 0) ≤ 2*lengthAt (stageLevel k 0))
      stage_zero_twice_le_host) (lastStage_gain k)
  intro i hi M hM ψ
  have hbig := (le_max_right (2^500) (1024*k*2^k)).trans ((stage_large_floor hk3 hi.le).trans hM)
  have hpos : 0 < M := lt_of_lt_of_le (by positivity : 0 < 1024*k*2^k) hbig
  obtain ⟨p,hp,lo,hi4⟩ := Nat.exists_prime_lt_and_le_two_mul (2*M) (by omega)
  obtain ⟨P,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne_zero
  by_cases h : cyclicMass (order k) P M ψ <
      ((P+1:ℕ):ℝ)^(order k+1) * tolerance k^(2^order k)
  · exact Or.inl ⟨P,hp,lo,by omega,by omega,h⟩
  · obtain ⟨V,hlen,hgain⟩ := cubic_step hk ψ hp hpos lo (stage_reciprocal_reserve hk3 hi hM) h
    exact Or.inr ⟨V,stage_step hk3 hi hM hlen,hgain⟩

end E138Regularity.Cubic
