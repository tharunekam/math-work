import CubeBranchOutmap
import WeightedSinkProfile

/-! Conventions for the weighted separating-outmap objective. -/

noncomputable section

namespace MathFleet.W58.CubeBranchSinkBridge

open MathFleet.W58.CubeBranchOutmap
open MathFleet.W58.WeightedFoldedWalk
open MathFleet.W58.EscapeTranscripts

theorem separates_iff_sink {n : ℕ} (F : Cube n → Cube n) :
    Separates F ↔ SinkOutmap.Separates F := by
  classical
  constructor
  · intro h x y hxy
    by_contra hnone
    apply hxy
    apply h
    intro i
    by_cases hi : x i = y i
    · exact Or.inl hi
    · right
      by_contra hf
      exact hnone ⟨i, hi, hf⟩
  · intro h x y hi
    by_contra hn
    obtain ⟨i, hx, hy⟩ := h hn
    exact (hi i).elim hx hy

private def ones : List Bool → ℕ
  | [] => 0
  | b :: bs => (if b then 1 else 0) + ones bs

private theorem ones_sum (bs : List Bool) :
    ones bs = (bs.map fun b => if b then 1 else 0).sum := by
  induction bs with
  | nil => rfl
  | cons b bs ih => exact congrArg ((if b then 1 else 0) + ·) ih

private theorem word_ones {n : ℕ} (x : Cube n) : ones (List.ofFn x) = SinkOutmap.weight x := by
  rw [ones_sum, ← List.ofFn_comp', Fin.sum_ofFn]
  change (∑ i, if x i then 1 else 0) = (Finset.univ.filter (fun i => x i = true)).card
  rw [Finset.card_filter]

private theorem parity_count (bs : List Bool) :
    (if boolParity bs then (1 : ℕ) else 0) = ones bs % 2 := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    cases b <;> cases hb : boolParity bs <;>
      simp_all [boolParity, ones, toggle] <;> omega

theorem parity_false_iff_even {n : ℕ} (x : Cube n) :
    cubeParity x = false ↔ Even (SinkOutmap.weight x) := by
  have hc := parity_count (List.ofFn x)
  change (if cubeParity x then (1 : ℕ) else 0) = _ at hc
  rw [word_ones] at hc
  constructor
  · intro he
    rw [he] at hc
    refine ⟨SinkOutmap.weight x / 2, ?_⟩
    change 0 = SinkOutmap.weight x % 2 at hc
    omega
  · rintro ⟨k, hk⟩
    cases hb : cubeParity x with
    | false => rfl
    | true =>
      rw [hb] at hc
      change 1 = SinkOutmap.weight x % 2 at hc
      omega

theorem signedScore_eq_neg_score {n : ℕ} (w : Fin n → ℝ) (x : Cube n) :
    signedScore w x = -WeightedSinkProfile.score w x := by
  unfold signedScore WeightedSinkProfile.score
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  cases h : x i <;> simp [WeightedSinkProfile.bitSign, h]

private theorem letters_of_signed {ws : List ℝ} {s : ℝ} (h : SignedSum ws s) :
    ∃ as : List FoldedDrift.Letter, as.map FoldedDrift.Letter.weight = ws ∧
      FoldedDrift.drift as = s := by
  induction h with
  | nil => exact ⟨[], rfl, rfl⟩
  | plus w _ ih =>
    obtain ⟨as, hw, hd⟩ := ih
    refine ⟨⟨w, false⟩ :: as, congrArg (w :: ·) hw, ?_⟩
    change w + FoldedDrift.drift as = _
    rw [hd, add_comm]
  | minus w _ ih =>
    obtain ⟨as, hw, hd⟩ := ih
    refine ⟨⟨w, true⟩ :: as, congrArg (w :: ·) hw, ?_⟩
    change -w + FoldedDrift.drift as = _
    rw [hd]
    ring

private theorem vector_of_length {α : Type*} (as : List α) {n : ℕ} (h : as.length = n) :
    ∃ a : Fin n → α, List.ofFn a = as := by
  subst n
  exact ⟨as.get, List.ofFn_get as⟩

theorem signedSum_iff_score {n : ℕ} (w : Fin n → ℝ) (s : ℝ) :
    SignedSum (List.ofFn w) s ↔ ∃ x : Cube n, signedScore w x = s := by
  constructor
  · intro h
    obtain ⟨as, hw, hd⟩ := letters_of_signed h
    have hl := congrArg List.length hw
    obtain ⟨a, ha⟩ := vector_of_length as (n := n) (by
      simpa only [List.length_map, List.length_ofFn] using hl)
    have hweights : List.ofFn (fun i => (a i).weight) = List.ofFn w :=
      (List.ofFn_comp' a FoldedDrift.Letter.weight).trans
        ((congrArg (List.map FoldedDrift.Letter.weight) ha).trans hw)
    have hv := List.ofFn_injective hweights
    let x : Cube n := fun i => (a i).negative
    have hword : word w x = as := by
      refine Eq.trans ?_ ha
      apply congrArg List.ofFn
      funext i
      have hi := congrFun hv i
      change (⟨w i, (a i).negative⟩ : FoldedDrift.Letter) = a i
      rw [← hi]
    refine ⟨x, ?_⟩
    rw [← word_drift, hword, hd]
  · rintro ⟨x, hx⟩
    have h := CyclicBranchParity.drift_signed (word w x)
    rwa [word_weights, word_drift, hx] at h

theorem generic_of_scores_ne_zero {n : ℕ} (w : Fin n → ℝ)
    (h : ∀ y, WeightedSinkProfile.score w y ≠ 0) : Generic w := by
  intro hs
  obtain ⟨x, hx⟩ := (signedSum_iff_score w 0).1 hs
  rw [signedScore_eq_neg_score, neg_eq_zero] at hx
  exact h x hx

#print axioms separates_iff_sink
#print axioms parity_false_iff_even
#print axioms signedScore_eq_neg_score
#print axioms signedSum_iff_score
#print axioms generic_of_scores_ne_zero

end MathFleet.W58.CubeBranchSinkBridge
