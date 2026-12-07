import DiagonalCover

/-! Transport a modular divisor from a simultaneous exponent translation. -/
namespace Erdos203Work.ShiftRoot

def translatedRoot (core seed s : ℕ) : ℕ := 6^s * seed + core^2

theorem shift_congr (P inv L : ℕ) (hP : 0 < P) (hinv : 7*inv ≡ 1 [MOD P]) :
    L+7*(inv*(49+(P-1)*L)+P) ≡ 49 [MOD P] := by
  let C := 49+(P-1)*L
  have hzero : 7*P ≡ 0 [MOD P] := Nat.modEq_zero_iff_dvd.mpr (dvd_mul_left _ _)
  have hprod : 7*(inv*C+P) ≡ C [MOD P] := by
    calc
      7*(inv*C+P) = 7*inv*C+7*P := by ring
      _ ≡ 1*C+0 [MOD P] := (hinv.mul_right C).add hzero
      _ = C := by simp
  have heq : L+C = 49+P*L := by
    dsimp [C]
    calc
      L+(49+(P-1)*L) = 49+(1+(P-1))*L := by ring
      _ = _ := by rw [show 1+(P-1)=P by omega]
  have h := hprod.add_left L
  rw [heq] at h
  have hpz : P*L ≡ 0 [MOD P] := Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right _ _)
  simpa using h.trans ((Nat.ModEq.refl 49).add hpz)

theorem root_large (core seed s : ℕ) : seed ≤ translatedRoot core seed s := by
  have h := Nat.mul_le_mul_right seed (Nat.one_le_pow s 6 (by decide))
  simp only [one_mul] at h
  unfold translatedRoot
  omega

theorem root_mod_six {core seed s : ℕ} (hs : 0 < s) (hc : core^2 ≡ 1 [MOD 6]) :
    translatedRoot core seed s ≡ 1 [MOD 6] := by
  have h : 6 ∣ 6^s := dvd_pow_self _ hs.ne'
  have h0 : 6^s * seed ≡ 0 [MOD 6] := Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left h _)
  simpa [translatedRoot] using h0.add hc

theorem protect_shift {A core seed k l s : ℕ} (hA : A = 6*core) (hs : 0 < s)
    (h : Protected A (seed^7) (2^(k+7*s)*3^(l+7*s))) :
    Protected A ((translatedRoot core seed s)^7) (2^k*3^l) := by
  obtain ⟨d,hd,hle,hmod,hterm⟩ := h
  let N := 2^(k+7*s)*3^(l+7*s)*seed^7
  have hk : 2 ∣ 2^(k+7*s) := dvd_pow_self _ (by omega)
  have hl : 3 ∣ 3^(l+7*s) := dvd_pow_self _ (by omega)
  have hN : 6 ∣ N := dvd_mul_of_dvd_left (Nat.mul_dvd_mul hk hl) _
  have c6 : (N+1).Coprime 6 := by
    have hm : (N+1)%6 = 1 := by omega
    rw [Nat.coprime_iff_gcd_eq_one, Nat.gcd_comm, Nat.gcd_rec, hm]
    decide
  have cd := c6.coprime_dvd_left hterm
  have dc : d ∣ core := cd.dvd_of_dvd_mul_left (hA ▸ hmod)
  have hz : core^2 ≡ 0 [MOD d] := Nat.modEq_zero_iff_dvd.mpr (dvd_trans dc (dvd_pow_self _ (by decide)))
  have hy : translatedRoot core seed s ≡ 6^s*seed [MOD d] := by
    simpa [translatedRoot] using (Nat.ModEq.refl (6^s*seed)).add hz
  have eq : 2^k*3^l*(6^s*seed)^7 = N := by
    dsimp [N]
    rw [mul_pow, ← pow_mul, show s*7=7*s by omega, show (6:ℕ)=2*3 by decide,
      mul_pow, pow_add, pow_add]
    ring
  have he := ((hy.pow 7).mul_left (2^k*3^l)).add_right 1
  rw [eq] at he
  exact ⟨d,hd,hle.trans (Nat.pow_le_pow_left (root_large core seed s) 7),hmod,
    (Nat.ModEq.dvd_iff he (dvd_refl _)).2 hterm⟩

end Erdos203Work.ShiftRoot
