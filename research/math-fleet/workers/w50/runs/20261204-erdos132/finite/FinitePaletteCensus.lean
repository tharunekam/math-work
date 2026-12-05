import IndexedOctalEncoding

namespace Erdos132.ExtensionCensus

open Finset
open Erdos132.ThirteenCuts (Vertex colour)
open OMA.S_erdos_132 (rareDistances)
open scoped Classical

/-- A finite injectively numbered real palette extends to the label map required
by the canonical Encoding. The unused entries are placed above the entire palette. -/
theorem extend_finite_lengths {k : ℕ} (length : Fin k ↪ ℝ) :
    ∃ full : ℕ ↪ ℝ, ∀ i : Fin k, full i.val = length i := by
  classical
  let ceiling : ℝ := ∑ i : Fin k, |length i|
  have bound (i : Fin k) : length i ≤ ceiling :=
    (le_abs_self _).trans (single_le_sum (fun (j : Fin k) _ => abs_nonneg (length j)) (mem_univ i))
  let value (n : ℕ) : ℝ :=
    if h : n < k then length ⟨n,h⟩ else ceiling + (n : ℝ) + 1
  have inside (n : ℕ) (h : n < k) : value n = length ⟨n,h⟩ := by simp [value,h]
  have outside (n : ℕ) (h : ¬ n < k) : value n = ceiling + (n : ℝ) + 1 := by simp [value,h]
  have injective : Function.Injective value := by
    intro m n eq
    by_cases hm : m < k
    · by_cases hn : n < k
      · rw [inside m hm,inside n hn] at eq
        exact congrArg Fin.val (length.injective eq)
      · rw [inside m hm,outside n hn] at eq
        have lim := bound ⟨m,hm⟩
        have pos : (0:ℝ) ≤ (n:ℝ) := Nat.cast_nonneg _
        linarith
    · by_cases hn : n < k
      · rw [outside m hm,inside n hn] at eq
        have lim := bound ⟨n,hn⟩
        have pos : (0:ℝ) ≤ (m:ℝ) := Nat.cast_nonneg _
        linarith
      · rw [outside m hm,outside n hn] at eq
        have casts : (m:ℝ) = (n:ℝ) := by linarith
        exact_mod_cast casts
  exact ⟨⟨value,injective⟩,fun i => inside i.val i.isLt⟩

/-- A finite palette gives the directed-count encoding even when no lengths
have been assigned to the unused natural numbers. -/
theorem finite_palette_encoding_for {word k : ℕ} (reported : ℕ)
    (f : Vertex ↪ Plane) (length : Fin k ↪ ℝ)
    (metric : ∀ i j : Vertex, i < j → ∃ c : Fin k,
      colour word i j = c.val ∧ dist (f i) (f j) = length c) :
    Nonempty (Encoding (univ.map f) 13 reported word) := by
  obtain ⟨full,agree⟩ := extend_finite_lengths length
  refine ⟨ofRealization word reported f full ?_⟩
  intro i j lt
  obtain ⟨c,tag,distance⟩ := metric i j lt
  rw [tag,agree,distance]

theorem finite_palette_encoding {word k : ℕ} (f : Vertex ↪ Plane) (length : Fin k ↪ ℝ)
    (metric : ∀ i j : Vertex, i < j → ∃ c : Fin k,
      colour word i j = c.val ∧ dist (f i) (f j) = length c) :
    Nonempty (Encoding (univ.map f) 13 k word) :=
  finite_palette_encoding_for k f length metric

/-- A candidate may physically use six or seven labels. The count certificate
can uniformly use all seven possible labels in either case. -/
theorem three_rare_of_finite_labels {word k : ℕ} (f : Vertex ↪ Plane) (length : Fin k ↪ ℝ)
    (metric : ∀ i j : Vertex, i < j → ∃ c : Fin k,
      colour word i j = c.val ∧ dist (f i) (f j) = length c)
    (certificate : 3 ≤ rareCount 13 7 word) : 3 ≤ (rareDistances (univ.map f)).card := by
  obtain ⟨encoding⟩ := finite_palette_encoding_for 7 f length metric
  exact certificate.trans (frequency_transport encoding)

/-- The seven physical lengths and the certified frequency lower bound
suffice for the official geometric conclusion. -/
theorem three_rare_of_seven_labels {word : ℕ} (f : Vertex ↪ Plane) (length : Fin 7 ↪ ℝ)
    (metric : ∀ i j : Vertex, i < j → ∃ c : Fin 7,
      colour word i j = c.val ∧ dist (f i) (f j) = length c)
    (certificate : 3 ≤ rareCount 13 7 word) : 3 ≤ (rareDistances (univ.map f)).card := by
  exact three_rare_of_finite_labels f length metric certificate

/-- The customary dependent formulation uses one range check on the physical
label of each edge and one length equality at that label. -/
theorem three_rare_of_bounded_labels {word : ℕ} (f : Vertex ↪ Plane) (length : Fin 7 ↪ ℝ)
    (bounds : ∀ i j : Vertex, i < j → colour word i j < 7)
    (metric : ∀ i j : Vertex, ∀ h : i < j,
      dist (f i) (f j) = length ⟨colour word i j,bounds i j h⟩)
    (certificate : 3 ≤ rareCount 13 7 word) : 3 ≤ (rareDistances (univ.map f)).card :=
  three_rare_of_seven_labels f length
    (fun i j h => ⟨⟨colour word i j,bounds i j h⟩,rfl,metric i j h⟩) certificate

/-- A nested candidate inventory with a proved count certificate transfers
to the actual point set using its physically assigned finite palette. -/
theorem three_rare_of_candidate {word k : ℕ} (census : List (List (List ℕ)))
    (valid : ∀ {w : ℕ}, (∃ group ∈ census, ∃ piece ∈ group, w ∈ piece) → 3 ≤ rareCount 13 7 w)
    (member : ∃ group ∈ census, ∃ piece ∈ group, word ∈ piece)
    (f : Vertex ↪ Plane) (length : Fin k ↪ ℝ)
    (metric : ∀ i j : Vertex, i < j → ∃ c : Fin k,
      colour word i j = c.val ∧ dist (f i) (f j) = length c) :
    3 ≤ (rareDistances (univ.map f)).card :=
  three_rare_of_finite_labels f length metric (valid member)

end Erdos132.ExtensionCensus
#print axioms Erdos132.ExtensionCensus.extend_finite_lengths
#print axioms Erdos132.ExtensionCensus.finite_palette_encoding_for
#print axioms Erdos132.ExtensionCensus.finite_palette_encoding
#print axioms Erdos132.ExtensionCensus.three_rare_of_finite_labels
#print axioms Erdos132.ExtensionCensus.three_rare_of_seven_labels
#print axioms Erdos132.ExtensionCensus.three_rare_of_bounded_labels

#print axioms Erdos132.ExtensionCensus.three_rare_of_candidate
