import W96QuarterInitialization
import W96QuarterAvailability
import W96ScheduleCounts
import W96DiagonalDelay

/-! A perfect difference set retaining the prescribed selector's relative densities. -/

namespace W96QuarterOverlap

open Set Filter W96QuarterArcs W96QuarterAvailability W96QuarterCompletion
open W96QuarterInitialization W96PermanentLimit W96ScheduleCounts W96DiagonalDelay W96SparseEdits
open scoped Topology

/-- The selected marks of the source Sidon set. -/
def selected (α : ℝ) (S : Set ℕ) : Set ℕ := {x | x ∈ S ∧ nearParity α 1 x}

/-- Positive cutoff counts of any infinite set of natural numbers diverge. -/
theorem count_diverges {X : Set ℕ} (hinf : X.Infinite) : Tendsto (count X) atTop atTop := by
  have hpos := hinf.sdiff (Set.finite_singleton (0 : ℕ))
  rw [Filter.tendsto_atTop]
  intro n
  obtain ⟨V,sub,size⟩ := hpos.exists_subset_card_eq n
  filter_upwards [Filter.eventually_ge_atTop (V.sup id)] with x hx
  have cover : (V : Set ℕ) ⊆ X ∩ Icc 1 x := by
    intro z hz
    obtain ⟨hzX,hn⟩ := sub hz
    have nonzero : z ≠ 0 := fun he => hn (by simpa only [Set.mem_singleton_iff] using he)
    have hmax : z ≤ V.sup id := Finset.le_sup (f := id) hz
    exact ⟨hzX,by omega,hmax.trans hx⟩
  have fin : (X ∩ Icc 1 x).Finite := (Set.finite_Icc 1 x).subset Set.inter_subset_right
  have h := Set.ncard_le_ncard cover fin
  rwa [Set.ncard_coe_finset,size] at h

private theorem hits_infinite {α : ℝ} {S : Set ℕ} (hits : Hits α S) : S.Infinite := by
  intro fin
  obtain ⟨L,hL⟩ := fin.bddAbove
  obtain ⟨x,hx,hlarge,_⟩ := hits 0 1 (by norm_num) L
  exact (not_le_of_gt hlarge) (hL hx)

/-- Under dense phase visits, a perfect difference extension of the prescribed
prefix differs from the selected source on negligibly many marks for every
one of countably many divergent counting gauges. -/
theorem perfect_negligible_edits {α : ℝ} {S : Set ℕ} (F : Finset ℕ) (B : ℕ)
    (hS : IsSidon S) (hF : IsSidon (F : Set ℕ)) (bound : ∀ f ∈ F, f ≤ B)
    (phaseF : ∀ f ∈ F, nearParity α 0 f) (irr : Irrational α) (hits : Hits α S)
    (W : ℕ → ℕ → ℕ) (diverges : ∀ i, Tendsto (W i) atTop atTop) :
    ∃ A : Set ℕ, IsSidon A ∧ (∀ g : ℕ, 0 < g → ∃! a, a ∈ A ∧ a+g ∈ A) ∧
      (∀ z ≤ B, z ∈ A ↔ z ∈ F) ∧ ∀ i,
        Tendsto (fun x => (count (edits A (selected α S)) x : ℝ)/(W i x : ℝ)) atTop (𝓝 0) := by
  let T := selected α S
  have hT : IsSidon T := fun a ha b hb c hc d hd => hS a ha.1 b hb.1 c hc.1 d hd.1
  have phaseT (z : ℕ) (hz : z ∈ T) : nearParity α 1 z := hz.2
  obtain ⟨initial,_,hcut,_,hseg⟩ := initial_state F B hF hT bound phaseF phaseT
  obtain ⟨delay,k,mono,grows,freeze,lots⟩ := diagonal_delay W diverges
  obtain ⟨u,_,steps,hs,hp,initialSeg⟩ := complete phaseT (available irr hits) initial delay
  let A := survivors (fun n => fixed (u n)) (fun n => tail (u n))
  obtain ⟨C,cardBound⟩ := quadratic_stage_bound (fun n => (steps n).2)
  have budget : ∀ᶠ x in atTop, |(count (edits A T) x : ℝ)| ≤ (C : ℝ)*((k x : ℝ)+1)^2 := by
    apply Filter.Eventually.of_forall
    intro x
    have h := (count_edits_at_freeze mono steps (freeze x)).trans (cardBound (k x))
    rw [abs_of_nonneg (Nat.cast_nonneg _)]
    exact_mod_cast h
  refine ⟨A,hs,hp,fun z hz => (initialSeg z (hcut.symm ▸ hz)).trans (hseg z hz),?_⟩
  intro i
  apply quadratic_edits_zero (W := fun x => (W i x : ℝ)) grows budget
  filter_upwards [lots i] with x hx
  exact_mod_cast hx

/-- If the selector occupies one quarter of the source and of each specified
test set, a single perfect difference set with the exact prefix has the same
quarter-density counts, including counts of actual common marks. -/
theorem quarter_overlap {α : ℝ} {S : Set ℕ} (F : Finset ℕ) (B : ℕ)
    (hS : IsSidon S) (hF : IsSidon (F : Set ℕ)) (bound : ∀ f ∈ F, f ≤ B)
    (phaseF : ∀ f ∈ F, nearParity α 0 f) (irr : Irrational α) (hits : Hits α S)
    (P : ℕ → Set ℕ) (testInfinite : ∀ i, (P i).Infinite)
    (sourceDensity : Tendsto (fun x => (count (selected α S) x : ℝ)/(count S x : ℝ)) atTop (𝓝 (1/4)))
    (testDensity : ∀ i, Tendsto (fun x => (count (selected α S ∩ P i) x : ℝ)/(count (P i) x : ℝ))
      atTop (𝓝 (1/4))) :
    ∃ A : Set ℕ, IsSidon A ∧ (∀ g : ℕ, 0 < g → ∃! a, a ∈ A ∧ a+g ∈ A) ∧
      (∀ z ≤ B, z ∈ A ↔ z ∈ F) ∧
      Tendsto (fun x => (count A x : ℝ)/(count S x : ℝ)) atTop (𝓝 (1/4)) ∧
      Tendsto (fun x => (count (A ∩ S) x : ℝ)/(count S x : ℝ)) atTop (𝓝 (1/4)) ∧
      ∀ i, Tendsto (fun x => (count (A ∩ P i) x : ℝ)/(count (P i) x : ℝ)) atTop (𝓝 (1/4)) := by
  let W : ℕ → ℕ → ℕ := Nat.rec (count S) (fun i _ => count (P i))
  have grows (i : ℕ) : Tendsto (W i) atTop atTop := by
    cases i with
    | zero => exact count_diverges (hits_infinite hits)
    | succ i => exact count_diverges (testInfinite i)
  obtain ⟨A,hs,hp,hseg,small⟩ := perfect_negligible_edits F B hS hF bound phaseF irr hits W grows
  have nonneg (X : Set ℕ) : ∀ᶠ x in atTop, (0 : ℝ) ≤ count X x :=
    Filter.Eventually.of_forall (fun x => Nat.cast_nonneg _)
  have src := small 0
  change Tendsto (fun x => (count (edits A (selected α S)) x : ℝ)/(count S x : ℝ)) atTop (𝓝 0) at src
  have full : Tendsto (fun x => (count (A ∩ univ) x : ℝ)/(count S x : ℝ)) atTop (𝓝 (1/4)) :=
    transfer_density (nonneg S) src (by simpa only [Set.inter_univ] using sourceDensity)
  have sel : selected α S ∩ S = selected α S := Set.inter_eq_left.mpr (fun _ h => h.1)
  have common : Tendsto (fun x => (count (A ∩ S) x : ℝ)/(count S x : ℝ)) atTop (𝓝 (1/4)) :=
    transfer_density (nonneg S) src (by simpa only [sel] using sourceDensity)
  exact ⟨A,hs,hp,hseg,by simpa only [Set.inter_univ] using full,common,
    fun i => transfer_density (nonneg (P i)) (small (i+1)) (testDensity i)⟩

end W96QuarterOverlap
