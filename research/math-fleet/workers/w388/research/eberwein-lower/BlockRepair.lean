import AdmissibleIncrement

/-!
# Complete one translated subinterval with fresh prime rows

Start with a cover of all but a finite set of positions in an interval. Partition a
prefix into consecutive blocks of the same length. A block with few enough
survivors can be translated to start at one and repaired by the fresh primes.
-/

namespace W388BlockRepair

open WheelAdmissible

def block (S : Finset ℕ) (w i : ℕ) : Finset ℕ :=
  S.filter fun j => i * w < j ∧ j ≤ (i + 1) * w

/-- Fewer than `T*(r+1)` exceptions leave a block with at most `r` exceptions. -/
theorem sparse_block (S : Finset ℕ) (T w r : ℕ) (h : S.card < T * (r + 1)) :
    ∃ i < T, (block S w i).card ≤ r := by
  classical
  induction T generalizing S with
  | zero => simp at h
  | succ t ih =>
    by_cases last : (block S w t).card ≤ r
    · exact ⟨t, Nat.lt_succ_self t, last⟩
    · have sub : block S w t ⊆ S := Finset.filter_subset _ _
      have cards := Finset.card_sdiff_add_card_eq_card sub
      have small : (S \ block S w t).card < t * (r + 1) := by
        rw [Nat.succ_mul] at h
        omega
      obtain ⟨i, hi, hc⟩ := ih (S \ block S w t) small
      have before : (i + 1) * w ≤ t * w := Nat.mul_le_mul_right w (Nat.succ_le_of_lt hi)
      have eq : block S w i = block (S \ block S w t) w i := by
        ext j
        simp only [block, Finset.mem_filter, Finset.mem_sdiff]
        constructor
        · rintro ⟨hj, hlo, hhi⟩
          exact ⟨⟨hj, fun bad => (not_lt_of_ge (hhi.trans before)) bad.2.1⟩, hlo, hhi⟩
        · rintro ⟨⟨hj, _⟩, hlo, hhi⟩
          exact ⟨hj, hlo, hhi⟩
      refine ⟨i, Nat.lt_succ_of_lt hi, ?_⟩
      rw [eq]
      exact hc

/-- Translate every old residue so hits in the original subinterval become hits from one. -/
theorem shift_hits (a : ℕ → ℕ) (c : ℕ) :
    ∃ b : ℕ → ℕ, ∀ u j : ℕ, Hits a u (j + c) → Hits b u j := by
  let b (p : ℕ) : ℕ := (((a p : ℤ) - (c : ℤ)) % (p : ℤ)).toNat
  refine ⟨b, ?_⟩
  rintro u j ⟨p, hp, prime, con⟩
  have lift := Int.modEq_iff_dvd.mp (Int.natCast_modEq_iff.mpr con)
  have translated : (j : ℤ) ≡ (a p : ℤ) - (c : ℤ) [ZMOD (p : ℤ)] := by
    apply Int.modEq_iff_dvd.mpr
    have e : (a p : ℤ) - ((j + c : ℕ) : ℤ) = ((a p : ℤ) - (c : ℤ)) - j := by
      push_cast
      ring
    rw [← e]
    exact lift
  have nonneg : 0 ≤ ((a p : ℤ) - (c : ℤ)) % (p : ℤ) :=
    Int.emod_nonneg _ (by exact_mod_cast prime.ne_zero)
  refine ⟨p, hp, prime, Int.natCast_modEq_iff.mp ?_⟩
  change (j : ℤ) % (p : ℤ) = (b p : ℤ) % (p : ℤ)
  simpa only [b, Int.toNat_of_nonneg nonneg, Int.emod_emod] using
    (show (j : ℤ) % (p : ℤ) = ((a p : ℤ) - (c : ℤ)) % (p : ℤ) from translated)

/-- `T` admissible blocks and `P.card` available new rows give a genuine lower bound for `Y z`. -/
theorem complete_block {H u z T w : ℕ} {a : ℕ → ℕ} {S P : Finset ℕ}
    (uz : u ≤ z) (fits : T * w ≤ H)
    (outside : ∀ j ∈ Finset.Icc 1 H, j ∉ S → Hits a u j)
    (fresh : ∀ p ∈ P, u < p ∧ p ≤ z ∧ p.Prime)
    (few : S.card < T * (P.card + 1)) :
    w ≤ Erdos687.Y z := by
  classical
  obtain ⟨i, hi, small⟩ := sparse_block S T w P.card few
  obtain ⟨b, shift⟩ := shift_hits a (i*w)
  have right : (i+1)*w ≤ H := (Nat.mul_le_mul_right w (Nat.succ_le_of_lt hi)).trans fits
  let U := residual b u 0 w
  have member (j : U) : j.1 + i*w ∈ block S w i := by
    obtain ⟨positive, bounded, missed⟩ := mem_residual.mp j.2
    simp only [Nat.zero_add] at bounded
    have hiw : i*w < j.1 + i*w := by omega
    have endw : j.1 + i*w ≤ (i+1)*w := by
      rw [Nat.add_mul, Nat.one_mul]
      omega
    refine Finset.mem_filter.mpr ⟨?_, hiw, endw⟩
    by_contra missing
    have pos : 1 ≤ j.1 + i*w := by omega
    exact missed (shift u j.1 (outside _ (Finset.mem_Icc.mpr ⟨pos, endw.trans right⟩) missing))
  let f (j : U) : block S w i := ⟨j.1 + i*w, member j⟩
  have inj : Function.Injective f := by
    intro j k h
    apply Subtype.ext
    exact Nat.add_right_cancel (congrArg Subtype.val h)
  have count : U.card ≤ (block S w i).card := by
    simpa only [Fintype.card_coe] using Fintype.card_le_of_injective f inj
  have empty : ∀ j ∈ Finset.Icc 1 0, Hits b u j := by simp
  obtain ⟨newRows, _, all⟩ := patch (N := 0) (L := w) uz empty fresh (count.trans small)
  change w ≤ sSup {n : ℕ | Green46.IsCoveredByResidues z n}
  refine le_csSup ⟨primorial z, fun _ h => (Erdos687.lt_primorial_of_isCoveredByResidues h).le⟩ ?_
  exact ⟨newRows, by simpa only [Nat.zero_add] using all⟩

#print axioms sparse_block
#print axioms shift_hits
#print axioms complete_block

end W388BlockRepair
