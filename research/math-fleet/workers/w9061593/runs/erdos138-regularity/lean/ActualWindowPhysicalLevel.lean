import AllOrderActualPhysicalLifts

namespace E138Regularity.Higher
open E138Regularity.Straightening

/-- The lifted affine map of an actual original window, with the true
ambient modulus, true frozen-vertex translation and true positive stride. -/
noncomputable def originalPositivePhysicalLevel {p : ℕ} [Fact p.Prime] (K : ℕ) (a q : ZMod p)
    (drift : 8*K*q.val≤p) : PositivePhysicalLevel where
  primeSize := p
  translation := a.val
  stride := q.val
  width := K
  modulus_pos := by exact_mod_cast (Fact.out : p.Prime).pos
  translation_range := ⟨by positivity,by exact_mod_cast a.val_lt⟩
  stride_nonnegative := by positivity
  drift := by
    have whole : 8*(K*q.val)≤p := by simpa only [Nat.mul_assoc] using drift
    have small : K*q.val≤p := by omega
    exact_mod_cast (show q.val*K≤p by simpa only [Nat.mul_comm q.val K] using small)

theorem original_level_cyclic_value {p : ℕ} [Fact p.Prime] (K : ℕ) (a q : ZMod p)
    (drift : 8*K*q.val≤p) (x : ℤ) :
    (originalPositivePhysicalLevel K a q drift).cyclic x=((a+q*(x:ZMod p)).val:ℤ) := by
  change ((a.val:ℤ)+(q.val:ℤ)*x)%(p:ℤ)=_
  rw [←ZMod.val_intCast]
  simp only [Int.cast_add,Int.cast_mul,Int.cast_natCast,ZMod.natCast_zmod_val]

end E138Regularity.Higher
