import CountFromCorrelations
import RectangleModes
import RectangleSetup
import RectangleExtraction
import CountingBudget
import LocalColour
import Cube

namespace OMA.E138Counting

open Finset Erdos138Rectangle Erdos138TwoColour E138.Modulated

/-- Uniformity of the balanced colour implies a positive count on the translated rectangle. -/
theorem local_counting {k M P : ℕ} (hk : 3 ≤ k) (hp : (P + 1).Prime)
    (lo : 2*M < P+1) (hi : P+1 ≤ 4*M) (big : 1024*k*2^k ≤ P+1)
    (χ : ℕ → Fin 2) (δ : ℝ) (hδ : 0 ≤ δ) (hδ' : δ ≤ 1)
    (raw : let s := uniformityOrder k
           let F := localField P M χ δ
           (∑ x : Fin (P+1), ∑ h : Fin s → Fin (P+1),
             ∏ J : Finset (Fin s), F (x + ∑ j ∈ J, h j)) <
             ((P+1 : ℕ) : ℝ)^(s+1) * tolerance k ^ (2^s)) :
    ∃ b d : ℕ, 0 < d ∧ ∀ j < k,
      (1 ≤ b + j*d ∧ b+j*d ≤ M) ∧ χ (b+j*d) = χ b := by
  classical
  let N := P+1
  haveI : NeZero N := ⟨by dsimp [N]; omega⟩
  haveI : Fact N.Prime := ⟨hp⟩
  let u : ZMod N → ℝ := localField P M χ δ
  let s := uniformityOrder k
  let A := M/4
  let B := A/k
  have hn : 0 < (N : ℝ) := by exact_mod_cast (Nat.zero_lt_succ P)
  have hpow : 1 ≤ 2^k := Nat.one_le_pow k 2 (by omega)
  have hkN : k ≤ N := by
    have q := Nat.le_mul_of_pos_right (1024*k) hpow
    dsimp [N]
    omega
  have hCu : cube s u < tolerance k ^ (2^s) := by
    unfold cube
    apply (inv_mul_lt_iff₀ (pow_pos hn _)).mpr
    exact (cube_vertex_transport (P := P) (s := s) (localField P M χ δ)).trans_lt raw
  obtain ⟨ap,bp,aN,bN,budget,masslo⟩ := certified_windows (P := N) hk lo hi big
  let w (x r : ZMod N) := triangle A x * triangle B r
  let L : (ZMod N × ZMod N → ℝ) →ₗ[ℝ] ℝ := weightedGrid (((N : ℝ)^2)⁻¹) w
  have convert (f : ZMod N × ZMod N → ℝ) :
      L f = weightedMean A B (fun x r => f (x,r)) := by
    rw [show L f = _ from weightedGrid_apply _ _ f]
    rfl
  have hmass : 1 / (400*(k : ℝ)) ≤ L (fun _ => 1) := by
    rw [convert]
    simpa [weightedMean] using masslo
  have hb : ∀ (i : Fin k) (S : Finset (Fin k)), i ∉ S → S.card = uniformityOrder k →
      ∀ g : Fin k → ZMod N → ℝ, (∀ j ∈ S, ∀ z, |g j z| ≤ 1) →
        |L (fun a => u (a.1 + (i.val : ZMod N)*a.2) *
          ∏ j ∈ S, g j (a.1+(j.val : ZMod N)*a.2))| ≤ 4*tolerance k := by
    intro i S hiS hcard g hg
    rw [convert]
    apply weightedMean_bound A B aN bN ap bp
    intro a b
    have hs : 2 ≤ S.card := hcard.symm ▸ le_max_left _ _
    have hu : cube S.card u < tolerance k ^ (2^S.card) := by
      simpa only [hcard] using hCu
    exact support_bound hkN i S hiS hs u (tolerance_pos k).le hu g hg a b
  let F (a : ZMod N × ZMod N) (j : Fin k) := u (a.1 + (j.val : ZMod N)*a.2)
  have estimate := count_from_correlations hk L δ (4*tolerance k) ⟨hδ,hδ'⟩
    (mul_nonneg (by norm_num) (tolerance_pos k).le) u (extended_red_bounds P M χ hδ hδ') hb
  change |L (fun a => colourCount δ (F a) - _)| ≤ _ at estimate
  rw [centered_mean, mul_comm (δ ^ k + (1 - δ) ^ k)] at estimate
  have countpos := count_positive (by omega : 0 < k) hδ hδ' hmass estimate
  let red (z : ZMod N) := δ + u z
  have score (a : ZMod N × ZMod N) : colourCount δ (F a) = monoScore k red a.1 a.2 := by
    unfold colourCount monoScore
    congr 1
    apply prod_congr rfl
    intro j _
    dsimp [red,F]
    ring
  simp_rw [score] at countpos
  rw [convert] at countpos
  change 0 < ((N : ℝ)^2)⁻¹ * ∑ x : ZMod N, ∑ r : ZMod N,
    triangle A x * triangle B r * monoScore k red x r at countpos
  have positive_sum := pos_of_mul_pos_right countpos (by positivity)
  apply exists_mono_of_rectangle (P := N) (L := A) (H := B) (by omega) budget χ red _ positive_sum
  intro n hn₁ hnM
  exact extended_red_at_nat (by omega : M < P+1) hn₁ hnM χ δ

end OMA.E138Counting
