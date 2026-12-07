import ShiftRoot
import SparseCover
namespace Erdos203Work
theorem translationCongr {A C seed old s fuel : ℕ}
    (hA : A = 6*C) (hc : Nat.Coprime 6 C) (hs : 0 < s)
    (hC6 : C^2 ≡ 1 [MOD 6]) (hs6 : seed ≡ 1 [MOD 6])
    (hf : s < 2^fuel)
    (hx : seed ≡ SparseCover.powAux fuel 6 s C * old [MOD C]) :
    seed ≡ ShiftRoot.translatedRoot C old s [MOD A] := by
  rw [hA]
  apply (Nat.modEq_and_modEq_iff_modEq_mul hc).mp
  refine ⟨hs6.trans (ShiftRoot.root_mod_six hs hC6).symm, ?_⟩
  have hp := SparseCover.powAux_correct fuel 6 s C hf
  have hn := hx.trans (hp.mul_right old).symm
  have hz : C^2 ≡ 0 [MOD C] :=
    Nat.modEq_zero_iff_dvd.mpr (dvd_pow_self _ (by decide))
  have ht : ShiftRoot.translatedRoot C old s ≡ 6^s*old [MOD C] := by
    simpa [ShiftRoot.translatedRoot] using (Nat.ModEq.refl (6^s*old)).add hz
  exact hn.trans ht.symm
end Erdos203Work
