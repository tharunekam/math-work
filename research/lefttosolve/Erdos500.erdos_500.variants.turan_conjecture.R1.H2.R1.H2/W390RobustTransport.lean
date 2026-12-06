import W390RobustAverage
import W390EncodedQuartets

namespace W390RobustTransport

open W251Order W251Encode W251Six W251Flags W251Density W251ScoreExpectation
open W251Symmetry W251Complement W390RobustAverage W390Clone W390BlowupCounts

private theorem complement_bit_on_slots {n : ℕ} (G : Finset (Finset (Fin n)))
    (s : Fin 6 → Fin n) (i j k : Fin 6) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    complementBit G (s i) (s j) (s k) = hostEdge (complement (pull s G)) i j k := by
  have hthree : ({i,j,k} : Finset (Fin 6)).card = 3 := by simp [hij, hik, hjk]
  have hin : ({i,j,k} : Finset (Fin 6)) ∈ Finset.univ.powersetCard 3 :=
    Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hthree⟩
  have hp : ({i,j,k} : Finset (Fin 6)) ∈ pull s G ↔ ({s i,s j,s k} : Finset (Fin n)) ∈ G := by
    rw [mem_pull, hthree]
    simp only [true_and, Finset.image_insert, Finset.image_singleton]
  have hc : ({i,j,k} : Finset (Fin 6)) ∈ complement (pull s G) ↔
      ({s i,s j,s k} : Finset (Fin n)) ∉ G := by
    simp only [complement, Finset.mem_sdiff, hin, true_and, hp]
  simp only [complementBit, hostEdge, hc]
  by_cases hg : ({s i,s j,s k} : Finset (Fin n)) ∈ G <;> simp [hg]

private theorem score_congr {a b : ℕ → ℕ → ℕ → ℕ}
    (h : ∀ i j k, i < j → j < k → k < 6 → a i j k = b i j k) :
    scoreOf a = scoreOf b := by
  simp (disch := decide) only [scoreOf, rootType, extension, h]

/-- A permutation uses three distinct slots at every flag entry, even if their
images in the host coincide. -/
theorem sample_score_pull {n : ℕ} (G : Finset (Finset (Fin n))) (s : Fin 6 → Fin n)
    (σ : Equiv.Perm (Fin 6)) :
    sampleScore (complementBit G) (s ∘ σ) =
      sampleScore (hostEdge (complement (pull s G))) (σ : Fin 6 → Fin 6) := by
  apply score_congr
  intro a b c hab hbc hc
  have ha : a < 6 := by omega
  have hb : b < 6 := by omega
  let i : Fin 6 := ⟨a,ha⟩
  let j : Fin 6 := ⟨b,hb⟩
  let k : Fin 6 := ⟨c,hc⟩
  simp only [sampleEdge, Function.comp_apply, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb,
    Nat.mod_eq_of_lt hc]
  exact complement_bit_on_slots G s (σ i) (σ j) (σ k)
    (σ.injective.ne (ne_of_lt (show i < j from hab)))
    (σ.injective.ne (ne_of_lt (show i < k from hab.trans hbc)))
    (σ.injective.ne (ne_of_lt (show j < k from hbc)))

private theorem symmetrize_pull {n : ℕ} (G : Finset (Finset (Fin n))) (s : Fin 6 → Fin n) :
    symmetrize (fun u => (sampleScore (complementBit G) u : ℝ)) s =
      symmetrize (fun u => (sampleScore (hostEdge (complement (pull s G))) u : ℝ))
        (id : Fin 6 → Fin 6) := by
  unfold symmetrize
  congr 1
  apply Finset.sum_congr rfl
  intro σ _
  exact congrArg (fun z : ℤ => (z : ℝ)) (sample_score_pull G s σ)

private theorem undo_image (f g : Fin 6 → Fin 6) (inv : ∀ x, g (f x) = x)
    (Q : Finset (Fin 6)) : (Q.image f).image g = Q := by
  have comp : g ∘ f = id := funext inv
  rw [Finset.image_image, comp, Finset.image_id]

/-- Relabeling all six slots preserves the number of one-edge quartets. -/
theorem single_card_perm (X : Finset (Finset (Fin 6))) (hX : X ⊆ Finset.univ.powersetCard 3)
    (σ : Equiv.Perm (Fin 6)) : (W390.singleFour (pull σ X)).card = (W390.singleFour X).card := by
  classical
  have inj : Function.Injective (fun Q : Finset (Fin 6) => Q.image σ) := by
    intro A B h
    have eq := congrArg (fun Q : Finset (Fin 6) => Q.image σ.symm) h
    simpa only [undo_image σ σ.symm σ.symm_apply_apply] using eq
  have images : (W390.singleFour (pull σ X)).image (fun Q => Q.image σ) = W390.singleFour X := by
    ext Q
    constructor
    · intro hQ
      obtain ⟨T, hT, rfl⟩ := Finset.mem_image.mp hQ
      exact ((mem_single_pull σ X hX T).mp hT).2
    · intro hQ
      have back := undo_image σ.symm σ σ.apply_symm_apply Q
      exact Finset.mem_image.mpr ⟨Q.image σ.symm,
        (mem_single_pull σ X hX _).mpr ⟨σ.injective.injOn, back.symm ▸ hQ⟩, back⟩
  calc
    _ = ((W390.singleFour (pull σ X)).image (fun Q => Q.image σ)).card :=
      (Finset.card_image_of_injective _ inj).symm
    _ = _ := congrArg Finset.card images

theorem pattern_complement (X : Finset (Finset (Fin 6))) (σ : Equiv.Perm (Fin 6)) :
    pattern (complement X) (σ : Fin 6 → Fin 6) = complement (pull σ X) := by
  ext Q
  have hcard := Finset.card_image_of_injective Q σ.injective
  simp only [mem_pattern, complement, Finset.mem_sdiff, Finset.mem_powersetCard,
    Finset.subset_univ, true_and, mem_pull, hcard]
  tauto

/-- Unrestricted six-slot sampling transports the finite penalty for a
permutation-minimal mask to the host's averaged score. -/
theorem local_penalty
    (table : ∀ {m : ℕ}, m < 2^20 → W390FlagPenalty.nonemptyQuads m = true →
      (∀ p : List ℕ, p.Perm (List.range 6) → m ≤ relabel m (inducedBits p)) →
      (-10224 : ℤ) * (W390FlagPenalty.threeQuartets m : ℤ) ≤ totalScore m)
    {n : ℕ} (G : Finset (Finset (Fin n))) (hG : G ⊆ Finset.univ.powersetCard 3)
    (hf : ¬ G.ContainsCompleteHypergraph 3 4) (s : Fin 6 → Fin n) :
    (-10224 : ℝ) * ((W390.singleFour (pull s G)).card : ℝ) ≤
      720 * symmetrize (fun u => (sampleScore (complementBit G) u : ℝ)) s := by
  classical
  let X := pull s G
  let H := complement X
  let c (σ : Equiv.Perm (Fin 6)) := encode (pattern H (σ : Fin 6 → Fin 6))
  obtain ⟨σ, _, minimal⟩ := Finset.univ.exists_min_image c Finset.univ_nonempty
  let u := (σ : Fin 6 → Fin 6)
  let m := encode (pattern H u)
  let Y := pull σ X
  have hX : X ⊆ Finset.univ.powersetCard 3 := pull_uniform s G
  have hY : Y ⊆ Finset.univ.powersetCard 3 := pull_uniform σ X
  have hfree : ¬ Y.ContainsCompleteHypergraph 3 4 := free_pull σ X hX (free_pull s G hG hf)
  have hm : m = encode (complement Y) := congrArg encode (pattern_complement X σ)
  have nonempty : W390FlagPenalty.nonemptyQuads m = true := by
    rw [hm]
    exact W390EncodedQuartets.nonempty_complement Y hfree
  have defects : W390FlagPenalty.threeQuartets m = (W390.singleFour X).card := by
    rw [hm, W390EncodedQuartets.three_complement Y hY]
    exact single_card_perm X hX σ
  have least : ∀ p : List ℕ, p.Perm (List.range 6) → m ≤ relabel m (inducedBits p) := by
    intro p hp
    obtain ⟨τ, rfl⟩ := exists_orderList hp
    rw [← W251Relabel.encode_relabel H u τ]
    exact minimal (τ.trans σ) (Finset.mem_univ _)
  have hsum : (∑ τ : Equiv.Perm (Fin 6), sampleScore (hostEdge H) (u ∘ τ)) = totalScore m := by
    calc
      _ = ∑ τ : Equiv.Perm (Fin 6), slotScore m (orderList τ) :=
        Finset.sum_congr rfl fun τ _ => W251Canonical.sample_score_eq_slot H u τ
      _ = _ := sum_orderList (slotScore m)
  have score := table (encode_lt (pattern H u)) nonempty least
  rw [defects, ← hsum] at score
  have realScore : (-10224 : ℝ) * ((W390.singleFour X).card : ℝ) ≤
      ((∑ τ : Equiv.Perm (Fin 6), sampleScore (hostEdge H) (u ∘ τ) : ℤ) : ℝ) := by
    exact_mod_cast score
  have hr : (-10224 : ℝ) * ((W390.singleFour X).card : ℝ) ≤
      ∑ τ : Equiv.Perm (Fin 6), (sampleScore (hostEdge H) (u ∘ τ) : ℝ) := by
    simpa only [Int.cast_sum] using realScore
  rw [symmetrize_pull G s, ← symmetrize_relabel (fun t => (sampleScore (hostEdge H) t : ℝ))
    (id : Fin 6 → Fin 6) σ]
  change (-10224 : ℝ) * ((W390.singleFour X).card : ℝ) ≤
    720 * ((∑ τ : Equiv.Perm (Fin 6), (sampleScore (hostEdge H) (u ∘ τ) : ℝ)) /
      ((6 : ℕ).factorial : ℝ))
  rw [show ((6 : ℕ).factorial : ℝ) = 720 by norm_num [Nat.factorial]]
  linarith only [hr]

end W390RobustTransport
