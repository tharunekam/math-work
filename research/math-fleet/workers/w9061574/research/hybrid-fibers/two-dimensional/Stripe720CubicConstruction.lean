import StripeCertificate

namespace Erdos203Work.CubicStationary720

open PeriodicDiagonal StripeCertificate

abbrev cubeRoot : ℕ := 55750504495657913113
abbrev cubeModulus : ℕ := 443855288470887568110
abbrev cubeSeed : ℕ := 13654359500938109527

def rows : Fin 8 → AffineFiber :=
  ![⟨5, 3, 3, 1, 3, 4⟩,
    ⟨11, 6, 9, 2, 6, 10⟩,
    ⟨17, 3, 14, 1, 2, 16⟩,
    ⟨31, 3, 24, 1, 24, 30⟩,
    ⟨41, 6, 26, 15, 20, 40⟩,
    ⟨1181, 12, 325, 531, 120, 1180⟩,
    ⟨176401, 6, 8331, 79870, 42198, 88200⟩,
    ⟨298801, 12, 32578, 34445, 19516, 49800⟩]

def stride : Fin 8 → ℕ := ![4, 10, 8, 5, 20, 236, 29400, 24900]
def offset : Fin 8 → ℕ := ![1, 4, 7, 1, 10, 4, 58, 22]

private theorem valid (i : Fin 8) : (rows i).Valid cubeModulus cubeSeed := by
  apply valid_of_fast
  fin_cases i <;> decide

private theorem facts : ∀ i : Fin 8,
    (rows i).a * offset i ≡ (rows i).c [MOD (rows i).n] ∧
    (rows i).n ∣ (rows i).a * stride i ∧ (rows i).n ∣ (rows i).b * 720 := by
  decide

private theorem row_protected (i : Fin 8) (n t : ℕ) :
    Protected cubeModulus cubeSeed (2 ^ (offset i + stride i * n) * 3 ^ (720*t)) := by
  obtain ⟨hbase,ha,hb⟩ := facts i
  apply (rows i).protected_of_hit (valid i)
  have a : (rows i).a * stride i ≡ 0 [MOD (rows i).n] := Nat.modEq_zero_iff_dvd.2 ha
  have b : (rows i).b * 720 ≡ 0 [MOD (rows i).n] := Nat.modEq_zero_iff_dvd.2 hb
  change (rows i).a * (offset i + stride i * n) + (rows i).b * (720*t)
    ≡ (rows i).c [MOD (rows i).n]
  rw [show (rows i).a * (offset i + stride i * n) + (rows i).b * (720*t) =
      (rows i).a * offset i + (((rows i).a * stride i)*n + ((rows i).b*720)*t) by ring]
  simpa using hbase.add ((a.mul_right n).add (b.mul_right t))

private theorem progression (j : ℕ) :
    ∃ s, (cubeRoot + cubeModulus*j)^3 = cubeSeed + cubeModulus*s := by
  have hbase : cubeRoot + cubeModulus*j ≡ cubeRoot [MOD cubeModulus] := by
    change (cubeRoot + cubeModulus*j)%cubeModulus = cubeRoot%cubeModulus
    rw [Nat.add_mod, Nat.mul_mod, Nat.mod_self, Nat.zero_mul, Nat.zero_mod,
      Nat.add_zero, Nat.mod_mod]
  have h := hbase.pow 3
  change (cubeRoot+cubeModulus*j)^3%cubeModulus=cubeRoot^3%cubeModulus at h
  have hr : cubeRoot^3%cubeModulus=cubeSeed := by decide
  have hd := Nat.mod_add_div ((cubeRoot+cubeModulus*j)^3) cubeModulus
  rw [h,hr] at hd
  exact ⟨_,hd.symm⟩

private theorem nonprime_of_protected {C : ℕ} (hc : 0<C)
    (h : Protected cubeModulus cubeSeed C) (s : ℕ) :
    ¬ Nat.Prime (C*(cubeSeed+cubeModulus*s)+1) := by
  obtain ⟨p,hp,hle,hA,hs⟩ := h
  have hf : p ∣ C*(cubeModulus*s) := dvd_mul_of_dvd_right (dvd_mul_of_dvd_left hA s) C
  have hall : p ∣ C*(cubeSeed+cubeModulus*s)+1 := by
    rw [Nat.mul_add, add_right_comm (C*cubeSeed) (C*(cubeModulus*s)) 1]
    exact dvd_add hs hf
  have hb : cubeSeed+cubeModulus*s ≤ C*(cubeSeed+cubeModulus*s) := by
    simpa only [one_mul] using Nat.mul_le_mul_right (cubeSeed+cubeModulus*s) (show 1≤C by omega)
  intro hh
  rcases (Nat.dvd_prime hh).mp hall with hh'|hh' <;> omega

/-- Each exponent in the cubic grid or any of the eight displayed horizontal
classes is protected for every vertical parameter and every lift of the CRT root. -/
theorem covered (j k t : ℕ)
    (hk : (∃ s : ℕ, k=3*s) ∨ ∃ i : Fin 8, ∃ n : ℕ, k=offset i+stride i*n) :
    ¬ Nat.Prime (2^k * 3^(720*t) * (cubeRoot+cubeModulus*j)^3 + 1) := by
  rcases hk with ⟨s,rfl⟩ | ⟨i,n,rfl⟩
  · let y := 2^s * 3^(240*t) * (cubeRoot+cubeModulus*j)
    have hroot : 1<cubeRoot+cubeModulus*j := by
      have : 1<cubeRoot := by decide
      omega
    have hp : 0<2^s * 3^(240*t) := by positivity
    have hl : cubeRoot+cubeModulus*j ≤ y := by
      simpa only [y, one_mul] using Nat.mul_le_mul_right (cubeRoot+cubeModulus*j)
        (show 1 ≤ 2^s*3^(240*t) by omega)
    have hy : 1<y := by omega
    have heq : 2^(3*s) * 3^(720*t) * (cubeRoot+cubeModulus*j)^3+1 = y^3+1 := by
      rw [show 3*s=s*3 by omega, show 720*t=(240*t)*3 by omega]
      simp only [y,mul_pow,← pow_mul]
    rw [heq]
    have hd : y+1 ∣ y^3+1 := by
      simpa only [one_pow] using (show Odd (3:ℕ) by decide).nat_add_dvd_pow_add_pow y 1
    have lt : y^1<y^3 := Nat.pow_lt_pow_right hy (by decide : 1<3)
    rw [pow_one] at lt
    intro hh
    rcases (Nat.dvd_prime hh).mp hd with hh'|hh' <;> omega
  · obtain ⟨s,hs⟩ := progression j
    rw [hs]
    exact nonprime_of_protected (by positivity) (row_protected i n t) s

end Erdos203Work.CubicStationary720
