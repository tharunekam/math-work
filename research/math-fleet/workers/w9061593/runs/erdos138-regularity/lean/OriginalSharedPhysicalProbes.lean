import NormalizedOriginalProbeRow

open scoped BigOperators
open Finset Classical

namespace E138Regularity.PhysicalProbeSampling

open E138Regularity.OriginalMixedMark E138Regularity.OriginalWeightedNeighborhood

/-- The same 4096 physical heights work across a quantified family of original
directions. Every chosen hidden output has genuine empirical mass ≥e/16.
The positive right mass and small bad-pair moment use these very same samples. -/
theorem original_shared_physical_probes {G Z V : Type*} {m : ℕ}
    [AddCommGroup G] [Fintype G] [DecidableEq G] [AddCommGroup Z] [Fintype Z]
    [DecidableEq Z] [AddCommGroup V] [Fintype V] [DecidableEq V] (hm : 0 < m)
    (A : Finset ((Fin m → G) × Z)) (F : (Fin m → G) → Z → V) {d : ℝ} (hd : 0 < d)
    (density : d ≤ 𝔼 z : Z, 𝔼 w : Fin m → G, if (w,z) ∈ A then (1:ℝ) else 0)
    (horizontal : ∀ z i w, IsAddFreimanHom 2 {u | (Function.update w i u,z) ∈ A}
      Set.univ (fun u => F (Function.update w i u) z))
    (vertical : ∀ w, IsAddFreimanHom 2 {z | (w,z) ∈ A} Set.univ (F w)) :
    let μ₀ := d^(2^m)
    let α := μ₀/4
    let η := (α/(m:ℝ))^m
    let e := α^4*η^4
    let δ := e^2/32
    ∃ (a : Fin 4096 → Z) (B : Finset (Fin m → G)),
      (δ^8192/4)*(μ₀/2)*(Fintype.card (Fin m → G):ℝ) ≤ B.card ∧
      ∀ h ∈ B, ∃ w : Fin 4096 → V, goodRawProbe (originalMarkWeight A F h) e (zipProbe a w) ∧
        (∀ j, e/16 ≤ originalMarkWeight A F h (a j,w j)) ∧
        δ*(Fintype.card Z:ℝ) ≤ ∑ i : Z × V, probeLeft (originalMarkWeight A F h) (e/16) i ∧
        δ*(Fintype.card Z:ℝ) ≤ ∑ i : Z × V, (originalMarkWeight A F h i)^2 := by
  classical
  intro μ₀ α η e δ
  let p := (Fintype.card Z:ℝ)
  have pp : 0 < p := by exact_mod_cast Fintype.card_pos
  have rowCap (z : Z) : (𝔼 w : Fin m → G, if (w,z) ∈ A then (1:ℝ) else 0) ≤ 1 := by
    simpa only [Fintype.expect_const] using Finset.expect_le_expect (s := univ)
      (fun (w : Fin m → G) _ => (by split_ifs <;> norm_num : (if (w,z) ∈ A then (1:ℝ) else 0) ≤ 1))
  have d1 : d ≤ 1 := density.trans (by
    simpa only [Fintype.expect_const] using Finset.expect_le_expect (s := univ) (fun z _ => rowCap z))
  have muPos : 0 < μ₀ := pow_pos hd _
  have muOne : μ₀ ≤ 1 := by simpa using pow_le_pow_left₀ hd.le d1 (2^m)
  have ap : 0 < α := div_pos muPos (by norm_num)
  have a1 : α ≤ 1 := by dsimp only [α]; linarith
  have mp : (1:ℝ) ≤ (m:ℝ) := by exact_mod_cast hm
  have mp' : 0 < (m:ℝ) := zero_lt_one.trans_le mp
  have etaPos : 0 < η := pow_pos (div_pos ap mp') _
  have etaOne : η ≤ 1 := by
    have an : α/(m:ℝ) ≤ 1 := (div_le_iff₀ mp').mpr (by simpa using a1.trans mp)
    simpa using pow_le_pow_left₀ (div_nonneg ap.le mp'.le) an m
  have ep : 0 < e := mul_pos (pow_pos ap _) (pow_pos etaPos _)
  have e1 : e ≤ 1 := by
    simpa using mul_le_mul (pow_le_pow_left₀ ap.le a1 4) (pow_le_pow_left₀ etaPos.le etaOne 4)
      (pow_nonneg etaPos.le 4) (by norm_num : (0:ℝ)≤1^4)
  have dp : 0 < δ := div_pos (pow_pos ep _) (by norm_num)
  obtain ⟨T,total,visible⟩ := original_visible_probe_neighborhood hm A F hd density horizontal vertical
  let μ := originalMarkWeight A F
  let P (h : Fin m → G) := probWeight (probeLeft (μ h) (e/16))
  have obs (h : Fin m → G) (hh : h ∈ T) := observable_row_shares_actual_probes (μ h) ep e1
    (fun i => ((original_weight_caps A F h).1 i).1) (fun i => ((original_weight_caps A F h).1 i).2)
    (original_weight_marginal_le_one A F h) (original_weight_caps A F h).2 (visible h hh)
  have pos (h : Fin m → G) (i : Z × V) : 0 ≤ P h i := by
    have nl (k : Z × V) : 0 ≤ probeLeft (μ h) (e/16) k := by
      dsimp only [probeLeft]
      split_ifs <;> first | exact ((original_weight_caps A F h).1 k).1 | norm_num
    exact div_nonneg (nl i) (sum_nonneg (fun k _ => nl k))
  obtain ⟨a,B,sub,count,lift⟩ := common_physical_probe_projection T 4096 P
    (fun h s => goodRawProbe (μ h) e s) (show 0 ≤ 1/(δ*p) by positivity) pos
    (fun h hh => (obs h hh).2.1) (fun h hh => (obs h hh).2.2)
  have cancel : δ^4096*((1/(δ*p))^4096*p^4096)=1 := by
    have unit : δ*((1/(δ*p))*p)=1 := by field_simp [dp.ne',pp.ne']
    calc
      _ = (δ*((1/(δ*p))*p))^4096 := by simp only [mul_pow]
      _ = _ := by rw [unit,one_pow]
  have bound : (δ^8192/4)*(T.card:ℝ) ≤ B.card := by
    calc
      _ = δ^4096*((δ^4096/4)*(T.card:ℝ)) := by rw [show (8192:ℕ)=4096+4096 by decide,pow_add]; ring
      _ ≤ δ^4096*((1/(δ*p))^4096*p^4096*(B.card:ℝ)) :=
        mul_le_mul_of_nonneg_left count (pow_nonneg dp.le _)
      _ = _ := by rw [←mul_assoc,cancel,one_mul]
  refine ⟨a,B,?_,?_⟩
  · calc
      _ = (δ^8192/4)*((μ₀/2)*(Fintype.card (Fin m → G):ℝ)) := by ring
      _ ≤ (δ^8192/4)*(T.card:ℝ) := mul_le_mul_of_nonneg_left total (by positivity)
      _ ≤ _ := bound
  · intro h hh
    obtain ⟨w,g,alive⟩ := lift h hh
    have marg := original_weight_caps A F h
    have raw := observable_row_raw_masses (μ h) ep e1
      (fun i => (marg.1 i).1) (fun i => (marg.1 i).2) marg.2 (visible h (sub hh))
    exact ⟨w,g,all_probe_marks_authentic (μ h) (e/16) (zipProbe a w) alive,raw⟩

end E138Regularity.PhysicalProbeSampling
