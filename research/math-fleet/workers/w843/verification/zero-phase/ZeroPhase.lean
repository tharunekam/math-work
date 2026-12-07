prelude
import FastGuard

namespace Fleet687.PackedRows

open Fleet687.Weighted

private theorem weight_le_bucket_of_member {site : Nat × Nat} (samples : Samples)
    (p r : Nat) (member : site ∈ samples) (hit : site.1 % p = r) :
    site.2 ≤ mass samples p r := by
  induction samples with
  | nil => cases member
  | cons first rest ih =>
    change site.2 ≤ (if first.1 % p = r then first.2 else 0) + mass rest p r
    rcases List.mem_cons.mp member with same | later
    · subst first
      rw [if_pos hit]
      omega
    · have bound := ih later
      omega

private theorem encoding_of_shifts (bits : Nat) (samples : Samples) :
    shiftedSites bits samples = encoded (2^bits) 0 samples := by
  induction samples with
  | nil => rfl
  | cons first rest ih =>
    change (first.2 <<< (bits * first.1)) + shiftedSites bits rest =
      first.2 * (2^bits)^(first.1 % 0) + encoded (2^bits) 0 rest
    rw [Nat.shiftLeft_eq, Nat.mod_zero, Nat.pow_mul, ih]

/-- The exact digit of the cyclically folded integer at one forbidden residue. -/
def residueDigit (bits full p r : Nat) : Nat :=
  full % ((1 <<< (bits*p))-1) / (1 <<< (bits*r)) % (1 <<< bits)

theorem residue_digit_eq_mass (bits full p r : Nat) (samples : Samples)
    (encoding : full = shiftedSites bits samples) (positive : 0 < p)
    (small : weight samples + 1 < 2^bits) :
    residueDigit bits full p r = mass samples p r := by
  unfold residueDigit
  simp only [Nat.one_shiftLeft, Nat.pow_mul]
  rw [encoding, encoding_of_shifts, cyclic_eq_encoded _ _ _ small positive]
  exact digit_eq_mass _ _ _ _ (by omega)

/-- The positivity of every site weight makes an empty residue digit exclude every site. -/
theorem avoids_of_zero_digit {bits full p r : Nat} (samples : Samples)
    (encoding : full = shiftedSites bits samples) (positive : 0 < p)
    (small : weight samples + 1 < 2^bits) (zero : residueDigit bits full p r = 0)
    (site : Nat × Nat) (member : site ∈ samples) (nonzero : 0 < site.2) :
    site.1 % p ≠ r := by
  intro hits
  have upper := weight_le_bucket_of_member samples p r member hits
  rw [← residue_digit_eq_mass bits full p r samples encoding positive small, zero] at upper
  omega

/-- Verify phase exclusions once per prime alongside the original packed cap checks. -/
def zeroPhaseOK (k full : Nat) (spec : Spec) (phase samples caps : Profile) : Bool :=
  decide (
    (∀ s ∈ samples, (1 ≤ s.1 ∧ s.1 ≤ spec.length) ∧ 0 < s.2) ∧
    (∀ z ∈ phase, 0 < z.1 ∧ residueDigit (k+1) full z.1 z.2 = 0) ∧
    full = shiftedSites (k+1) samples ∧
    (∀ c ∈ caps, 0 < c.1 ∧ shiftedGuard k c.2 c.1 full = true) ∧
    weight caps < weight samples ∧ weight samples + 1 < 2^(k+1))

theorem leaf_of_zero_phase {k full : Nat} {spec : Spec} (phase samples caps : Profile)
    (coverage : ∀ p ∈ spec.primes, p ∈ phase.map Prod.fst ∨ p ∈ caps.map Prod.fst)
    (checked : zeroPhaseOK k full spec phase samples caps = true) :
    LeafOK spec phase samples caps = true := by
  obtain ⟨sites, forbidden, encoding, rows, gap, small⟩ := of_decide_eq_true checked
  apply leaf_of_fast_cyclic (k := k) (full := full)
  apply decide_eq_true
  refine ⟨?_, ?_, encoding, rows, gap, small⟩
  · intro s member
    obtain ⟨inside, nonzero⟩ := sites s member
    refine ⟨inside, ?_⟩
    intro z hz
    obtain ⟨positive, zero⟩ := forbidden z hz
    exact avoids_of_zero_digit samples encoding positive small zero s member nonzero
  · intro p hp
    rcases coverage p hp with fixed | remaining
    · exact Or.inl (List.mem_map.mp fixed)
    · exact Or.inr (List.mem_map.mp remaining)

#print axioms residue_digit_eq_mass
#print axioms avoids_of_zero_digit
#print axioms leaf_of_zero_phase
end Fleet687.PackedRows
