import PairedOriginalWeylGaps
import SharpWeylInverse

namespace E138Regularity.Higher
open Finset

/-- Positive density of actual return times yields an amplified short
rational relation. Its accuracy gains the full separation factor K,
and the denominator t is fixed by two originally observed hits. -/
theorem amplify_original_weyl_hits (S : Finset ℕ) (N B K : ℕ) (β ε : ℝ)
    (bounded : ∀ x ∈ S, x<N) (bp : 0<B) (kp : 0<K)
    (blocks : N/B+1<S.card) (residues : B*K<S.card)
    (ep : 0≤ε) (noWrap : (N:ℝ)*(2*ε)<1/2)
    (hits : ∀ h ∈ S, ∃ m : ℤ, |(h:ℝ)*β-(m:ℝ)|≤ε) :
    ∃ t : ℕ, ∃ z : ℤ, 0<t ∧ t≤B ∧ |(t:ℝ)*β-(z:ℝ)|≤2*ε/(K:ℝ) := by
  classical
  obtain ⟨t,k,x,h,a,b,tp,small,large,cap,hx,hh,atShort,ha,hb,atLong⟩ :=
    paired_original_weyl_gaps S N B K bounded bp kp blocks residues
  obtain ⟨z₀,h₀⟩ := hits x hx
  obtain ⟨z₁,h₁⟩ := hits h hh
  obtain ⟨w₀,g₀⟩ := hits a ha
  obtain ⟨w₁,g₁⟩ := hits b hb
  let θ := (t:ℝ)*β
  have near : |θ-((z₁-z₀:ℤ):ℝ)|≤2*ε := calc
    _ = |((h:ℝ)*β-(z₁:ℝ))-((x:ℝ)*β-(z₀:ℝ))| := by
      rw [atShort,Nat.cast_add,Int.cast_sub]
      dsimp only [θ]
      congr 1
      ring
    _ ≤ |(h:ℝ)*β-(z₁:ℝ)|+|(x:ℝ)*β-(z₀:ℝ)| := abs_sub _ _
    _ ≤ 2*ε := by linarith only [h₀,h₁]
  have far : |(k:ℝ)*θ-((w₁-w₀:ℤ):ℝ)|≤2*ε := calc
    _ = |((b:ℝ)*β-(w₁:ℝ))-((a:ℝ)*β-(w₀:ℝ))| := by
      rw [atLong,Nat.cast_add,Nat.cast_mul,Int.cast_sub]
      dsimp only [θ]
      congr 1
      ring
    _ ≤ |(b:ℝ)*β-(w₁:ℝ)|+|(a:ℝ)*β-(w₀:ℝ)| := abs_sub _ _
    _ ≤ 2*ε := by linarith only [g₀,g₁]
  have kpos : 0<k := kp.trans_le large
  have one : 1≤(N:ℝ) := by exact_mod_cast (show 1≤N by omega)
  have top : (k:ℝ)≤N := by exact_mod_cast cap
  have epos : 0≤2*ε := by positivity
  have unitErr : 2*ε≤(N:ℝ)*(2*ε) := by simpa only [one_mul] using mul_le_mul_of_nonneg_right one epos
  have smallErr : 2*ε<1/2 := unitErr.trans_lt noWrap
  have accuracy : |(k:ℝ)*(θ-((z₁-z₀:ℤ):ℝ))|<1/2 := by
    rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
    exact (mul_le_mul top near (abs_nonneg _) (Nat.cast_nonneg _)).trans_lt noWrap
  have boundedError := (far_hits_multiply_without_wrap k (z₁-z₀) (w₁-w₀) θ (2*ε) accuracy far smallErr).2
  refine ⟨t,z₁-z₀,tp,small,(le_div_iff₀ (by exact_mod_cast kp : 0<(K:ℝ))).mpr ?_⟩
  have lower : (K:ℝ)≤k := by exact_mod_cast large
  calc
    _ = (K:ℝ)*|θ-((z₁-z₀:ℤ):ℝ)| := mul_comm _ _
    _ ≤ (k:ℝ)*|θ-((z₁-z₀:ℤ):ℝ)| := mul_le_mul_of_nonneg_right lower (abs_nonneg _)
    _ ≤ 2*ε := boundedError

end E138Regularity.Higher
