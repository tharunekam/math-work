import YSharpStaircase
import TernaryTail

/-! The one-element repair preserves density-one exactness of the staircase. -/

open AdditiveCombinatorics Finset Filter
open scoped Classical Topology

namespace Erdos66Certificates.BaseFour

private theorem repaired_stable {n : ℕ} (h4 : n≠4) (h : ∀ x ∈ S, 2+x≠n) :
    sumRep repaired n = sumRep S n := by
  simp only [sumRep_def]
  apply congrArg Finset.card
  ext ⟨a,b⟩
  simp only [Finset.mem_filter,Finset.HasAntidiagonal.mem_antidiagonal]
  constructor
  · rintro ⟨hs,(ha | ha),(hb | hb)⟩
    · change a=2 at ha
      change b=2 at hb
      omega
    · change a=2 at ha
      exact (h b hb (by omega)).elim
    · change b=2 at hb
      exact (h a ha (by omega)).elim
    · exact ⟨hs,ha,hb⟩
  · rintro ⟨hs,ha,hb⟩
    exact ⟨hs,Or.inr ha,Or.inr hb⟩

noncomputable def repairedExceptionalCount (N : ℕ) : ℕ :=
  ((range N).filter fun n => sumRep repaired n ≠ 2*(Nat.log 4 n+1)).card

/-- Every changed row is 4 or 2+x for x in S. The old exceptional diagonal
at 2*x charges each such x injectively. -/
theorem repaired_exceptional_bound (N : ℕ) :
    repairedExceptionalCount N ≤ exceptionalCount N + exceptionalCount (2*N) + 1 := by
  classical
  let old (k : ℕ) := (range k).filter fun n => sumRep S n ≠ 2*(Nat.log 4 n+1)
  let F := (range N).filter fun a => a ∈ S
  let changed := F.image (fun a => 2+a)
  have diagonal : F.image (fun a => 2*a) ⊆ old (2*N) := by
    intro n hn
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hn
    obtain ⟨hr,hs⟩ := Finset.mem_filter.mp ha
    have haN := Finset.mem_range.mp hr
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),
      double_mem_forces_exception S a (Nat.log 4 (2*a)+1) hs⟩
  have hf : F.card ≤ (old (2*N)).card := by
    have hinj : Function.Injective (fun a : ℕ => 2*a) := by
      intro x y he
      change 2*x=2*y at he
      omega
    simpa only [Finset.card_image_of_injective F hinj] using Finset.card_le_card diagonal
  have hcover : ((range N).filter fun n => sumRep repaired n ≠ 2*(Nat.log 4 n+1)) ⊆
      (old N ∪ changed) ∪ {4} := by
    intro n hn
    obtain ⟨hnR,hnBad⟩ := Finset.mem_filter.mp hn
    have hnN := Finset.mem_range.mp hnR
    by_cases h4 : n=4
    · exact Finset.mem_union_right _ (Finset.mem_singleton.mpr h4)
    apply Finset.mem_union_left
    by_cases already : sumRep S n ≠ 2*(Nat.log 4 n+1)
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hnR,already⟩)
    apply Finset.mem_union_right
    by_contra hnone
    have hfixed : ∀ x ∈ S, 2+x≠n := by
      intro x hx he
      apply hnone
      exact Finset.mem_image.mpr ⟨x,Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (by omega),hx⟩,he⟩
    exact already (fun he => hnBad ((repaired_stable h4 hfixed).trans he))
  have hc₁ := Finset.card_le_card hcover
  have hc₂ := Finset.card_union_le (old N ∪ changed) ({4} : Finset ℕ)
  have hc₃ := Finset.card_union_le (old N) changed
  have hc₄ : changed.card ≤ F.card := Finset.card_image_le
  rw [Finset.card_singleton] at hc₂
  change ((range N).filter fun n => sumRep repaired n ≠ 2*(Nat.log 4 n+1)).card ≤
    (old N).card + (old (2*N)).card + 1
  omega

theorem repaired_exceptional_density_zero :
    Tendsto (fun N : ℕ => (repairedExceptionalCount N : ℝ)/N) atTop (𝓝 0) := by
  have hindex : Tendsto (fun N : ℕ => 2*N) atTop atTop := by
    apply tendsto_atTop.mpr
    intro k
    exact (eventually_ge_atTop k).mono fun n hn => by change k≤2*n; omega
  have hd : Tendsto (fun N : ℕ => (exceptionalCount (2*N) : ℝ)/N) atTop (𝓝 0) := by
    have hh := (tendsto_const_nhds (x := (2:ℝ))).mul (exceptional_density_zero.comp hindex)
    apply (show Tendsto (fun N : ℕ => 2*((exceptionalCount (2*N):ℝ)/(2*N:ℕ))) atTop
      (𝓝 0) from by simpa only [Function.comp_apply,mul_zero] using hh).congr'
    apply Eventually.of_forall
    intro N
    change 2*((exceptionalCount (2*N):ℝ)/((2*N:ℕ):ℝ)) = (exceptionalCount (2*N):ℝ)/N
    push_cast
    by_cases hz : (N:ℝ)=0
    · simp [hz]
    · field_simp <;> ring
  have hone : Tendsto (fun N : ℕ => (1:ℝ)/N) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hbound : Tendsto (fun N : ℕ =>
      (exceptionalCount N:ℝ)/N+(exceptionalCount (2*N):ℝ)/N+1/N) atTop (𝓝 0) := by
    simpa only [add_zero] using (exceptional_density_zero.add hd).add hone
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbound
  · exact Eventually.of_forall fun _ => by positivity
  · apply Eventually.of_forall
    intro N
    rw [← add_div,← add_div]
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact_mod_cast repaired_exceptional_bound N

end Erdos66Certificates.BaseFour

#print axioms Erdos66Certificates.BaseFour.repaired_exceptional_bound
#print axioms Erdos66Certificates.BaseFour.repaired_exceptional_density_zero
