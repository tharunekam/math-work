import JointBand
import ShearedLattice

/-! One seventh-power progression covering eight complete diagonals and a further
full-rank coset of index 82,140 in the nonnegative exponent quadrant. -/

namespace Erdos203Work.JointLattice
set_option maxRecDepth 30000
set_option maxHeartbeats 0

def modulus : ℕ := JointBand.modulus * (1481*1777)
def seed : ℕ := JointBand.seed + JointBand.modulus * 2512563
def multiplier : ℕ := seed ^ 7

theorem band (k l : ℕ) (hk : k ≤ l+4) (hl : l ≤ k+3) :
    Protected modulus multiplier (2 ^ k * 3 ^ l) :=
  (JointBand.band k l hk hl).transfer (by decide) (by decide) (by decide)

theorem lattice (u l : ℕ) (hl : l ≡ 7+444*u [MOD 2220]) :
    Protected modulus multiplier (2 ^ (1+37*u) * 3 ^ l) :=
  ShearedLattice.protected_lattice modulus multiplier (by decide) (by decide)
    (by decide) (by decide) (by decide) u l hl

theorem finite_band_and_lattice (cs : List ℕ) (hc : ∀ c ∈ cs, 0 < c) :
    ∃ y : ℕ, 2 ≤ y ∧ (y ^ 7).Coprime 6 ∧
      (∀ c ∈ cs, ¬ (c * y ^ 7 + 1).Prime) ∧
      (∀ k l : ℕ,
        ((k ≤ l + 4 ∧ l ≤ k + 3) ∨ (∃ u, k = 1+37*u ∧ l ≡ 7+444*u [MOD 2220]) ∨ (7 ∣ k ∧ 7 ∣ l) ∨
          1 < Nat.gcd (2 ^ k * 3 ^ l * multiplier + 1) modulus) →
        ¬ (2 ^ k * 3 ^ l * y ^ 7 + 1).Prime) := by
  obtain ⟨y, B, hy0, hyc, hB, _, hf⟩ :=
    finite_extension 7 (by decide) cs modulus seed (by decide) (by decide) hc
  have h2 : 2 ≤ y := (show 2 ≤ seed by decide).trans hy0
  have hcon : y ^ 7 ≡ multiplier [MOD modulus] := hyc.pow 7
  have hle : multiplier ≤ y ^ 7 := Nat.pow_le_pow_left hy0 7
  have hr : y ^ 7 % 6 = 1 :=
    (Nat.ModEq.of_dvd (by decide : 6 ∣ modulus) hcon).trans (by decide : multiplier ≡ 1 [MOD 6])
  have hcop : (y ^ 7).Coprime 6 := by
    rw [Nat.coprime_iff_gcd_eq_one, Nat.gcd_comm, Nat.gcd_rec, hr]
    decide
  refine ⟨y, h2, hcop, fun c h => (hf c h).nonprime (hc c h), ?_⟩
  intro k l h
  rcases h with ⟨hk,hl⟩ | ⟨u,rfl,hl⟩ | ⟨hk,hl⟩ | h
  · exact ((band k l hk hl).transfer hB hle hcon).nonprime (by positivity)
  · exact ((lattice u l hl).transfer hB hle hcon).nonprime (by positivity)
  · exact seventh_grid y h2 k l hk hl
  · exact FourthCover.nonprime_of_shared_gcd (by decide : 0 < modulus) (by positivity)
      ((show modulus ≤ multiplier by decide).trans hle) hcon h

end Erdos203Work.JointLattice
