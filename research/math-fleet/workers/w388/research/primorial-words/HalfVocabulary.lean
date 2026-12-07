import WordCountBounds
import AdmissibleIncrement

namespace PrimorialWords

/-- A word whose actual first unit has the requested early phase. -/
def AtPhase (P Q r : ℕ) (S : Finset ℕ) : Prop :=
  ∃ a b : ℕ, a % Q = r ∧ 0 < a ∧ a + b < P ∧ a.Coprime P ∧ b ∈ S ∧
    S = (Finset.Icc 1 b).filter (fun d => (a + d).Coprime P)

noncomputable def phaseWords (P Q D r k : ℕ) : Finset (Finset ℕ) := by
  classical
  exact ((eligible Q D r).powersetCard k).filter (AtPhase P Q r)

/-- If the capacity of the left part is exceeded, a physically realized word goes past it. -/
theorem long_offset_of_capacity {P Q D r k t : ℕ}
    (exceeds : (eligible Q t r).card.choose k < (phaseWords P Q D r k).card) :
    ∃ S ∈ phaseWords P Q D r k, ∃ d ∈ S, t < d := by
  classical
  by_contra none
  have sub : phaseWords P Q D r k ⊆ (eligible Q t r).powersetCard k := by
    intro S hs
    obtain ⟨hphase, _⟩ := Finset.mem_filter.mp hs
    obtain ⟨inside, size⟩ := Finset.mem_powersetCard.mp hphase
    refine Finset.mem_powersetCard.mpr ⟨?_, size⟩
    intro d hd
    obtain ⟨hD, unit⟩ := Finset.mem_filter.mp (inside hd)
    have cap : d ≤ t := Nat.le_of_not_gt (fun big => none ⟨S, hs, d, hd, big⟩)
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hD).1, cap⟩, unit⟩
  have limited := Finset.card_le_card sub
  rw [Finset.card_powersetCard] at limited
  exact (Nat.not_lt_of_ge limited) exceeds

/-- Patch every internal unit with one fresh prime and cover the original open span. -/
theorem close_actual_word {x z : ℕ} {S : Finset ℕ} {labels : Finset ℕ}
    (word : IsWord (primorial x) S) (xz : x ≤ z)
    (prime : ∀ p ∈ labels, x < p ∧ p ≤ z ∧ p.Prime)
    (budget : S.card - 1 ≤ labels.card) :
    ∀ d ∈ S, d - 1 ≤ Erdos687.Y z := by
  classical
  obtain ⟨a, b, _, _, _, hb, sites⟩ := word
  let M := (a + b + 1) * primorial x
  let c := M - a
  have positive := primorial_pos x
  have large : a + b + 1 ≤ M := by
    have q := Nat.mul_le_mul_left (a + b + 1) (show 1 ≤ primorial x from positive)
    simpa [M] using q
  have sub : WheelAdmissible.residual (fun _ => c) x 0 (b - 1) ⊆ S.erase b := by
    intro n hn
    obtain ⟨lo, hi, missed⟩ := WheelAdmissible.mem_residual.mp hn
    have unit : (a+n).Coprime (primorial x) := by
      by_contra nonunit
      obtain ⟨p, pp, divides, period⟩ := Nat.Prime.not_coprime_iff_dvd.mp nonunit
      have dividesM : p ∣ M := Nat.dvd_mul_left_of_dvd period _
      have below : n ≤ c := by dsimp [c]; omega
      have subtract : c - n = M - (a+n) := by dsimp [c]; omega
      apply missed
      exact ⟨p, pp.dvd_primorial_iff.mp period, pp,
        (Nat.modEq_iff_dvd' below).mpr (subtract ▸ Nat.dvd_sub dividesM divides)⟩
    apply Finset.mem_erase.mpr
    refine ⟨by omega, ?_⟩
    rw [sites]
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, unit⟩
  have enough : (WheelAdmissible.residual (fun _ => c) x 0 (b-1)).card ≤ labels.card := by
    calc
      _ ≤ (S.erase b).card := Finset.card_le_card sub
      _ = S.card - 1 := Finset.card_erase_of_mem hb
      _ ≤ labels.card := budget
  obtain ⟨f, _, h⟩ := WheelAdmissible.patch (N := 0) (L := b-1) xz
    (fun n hn => by obtain ⟨h1,h0⟩ := Finset.mem_Icc.mp hn; omega) prime enough
  have cover : Green46.IsCoveredByResidues z (b-1) := by
    refine ⟨f, ?_⟩
    simpa only [Nat.zero_add] using h
  have bound : b-1 ≤ Erdos687.Y z :=
    le_csSup (s := {n : ℕ | Green46.IsCoveredByResidues z n})
      ⟨primorial z, fun _ hcov => (Erdos687.lt_primorial_of_isCoveredByResidues hcov).le⟩ cover
  intro d hd
  rw [sites] at hd
  have db := (Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1).2
  omega

/-- A finite comparison with the genuine canonical Y from the number of observed phase words. -/
theorem phase_capacity_le_canonical_Y {x z Q D r k t : ℕ} {labels : Finset ℕ}
    (exceeds : (eligible Q t r).card.choose k < (phaseWords (primorial x) Q D r k).card)
    (xz : x ≤ z) (prime : ∀ p ∈ labels, x < p ∧ p ≤ z ∧ p.Prime)
    (budget : k - 1 ≤ labels.card) : t ≤ Erdos687.Y z := by
  classical
  obtain ⟨S, hs, d, hd, past⟩ := long_offset_of_capacity exceeds
  obtain ⟨hpower, hp⟩ := Finset.mem_filter.mp hs
  have size := (Finset.mem_powersetCard.mp hpower).2
  obtain ⟨a, b, _, start, stop, unit, hb, sites⟩ := hp
  have word : IsWord (primorial x) S := ⟨a,b,start,stop,unit,hb,sites⟩
  have span := close_actual_word word xz prime (by simpa only [size] using budget) d hd
  omega

#print axioms long_offset_of_capacity
#print axioms close_actual_word
#print axioms phase_capacity_le_canonical_Y

end PrimorialWords
