import Init

namespace E1052SimultaneousSubmission

set_option maxRecDepth 4096 in
private theorem both_fermat_gcd (a b : Nat) (ha : a = ((13313 ^ 64 + 1) / 2 : Nat)) (hb : b = ((39937 ^ 64 + 1) / 2 : Nat)) :
    Nat.gcd a ((2 ^ (a - 1) % a) - 1) = 1 ∧
    Nat.gcd b ((2 ^ (b - 1) % b) - 1) = 1 := by
  let residue16 (a m f : Nat) : Nat → Nat :=
    Nat.rec (fun _ => 1 % m)
      (fun _ ih e => ((ih (e / 16)) ^ 16 * a ^ (e % 16)) % m) f
  have correct (a m f e : Nat) (bound : e < 16 ^ f) :
      residue16 a m f e = a ^ e % m := by
    induction f generalizing e with
    | zero =>
      have he : e = 0 := by simpa using bound
      subst e
      rfl
    | succ f ih =>
      have small : e / 16 < 16 ^ f := (Nat.div_lt_iff_lt_mul (by decide)).mpr (by
        simpa only [Nat.pow_succ] using bound)
      rw [show residue16 a m (f+1) e = ((residue16 a m f (e/16))^16 * a^(e%16))%m from rfl, ih _ small]
      have hpow := Nat.pow_mod (a ^ (e / 16)) 16 m
      have he : (e / 16) * 16 + e % 16 = e := by
        rw [Nat.mul_comm]
        exact Nat.div_add_mod e 16
      calc
        ((a ^ (e / 16) % m) ^ 16 * a ^ (e % 16)) % m =
            (((a ^ (e / 16) % m) ^ 16 % m) * a ^ (e % 16)) % m :=
          (Nat.mod_mul_mod _ _ _).symm
        _ = (((a ^ (e / 16)) ^ 16 % m) * a ^ (e % 16)) % m := by rw [← hpow]
        _ = (a ^ ((e / 16) * 16 + e % 16)) % m := by
          rw [Nat.mod_mul_mod, Nat.pow_add, Nat.pow_mul]
        _ = a ^ e % m := by rw [he]
  have finish (m f : Nat) (hlen : m-1 < 16^f)
      (hc : Nat.gcd m (residue16 2 m f (m-1) - 1) = 1) :
      Nat.gcd m (2^(m-1) % m - 1) = 1 :=
    (congrArg (fun r => Nat.gcd m (r-1)) (correct 2 m f (m-1) hlen)).symm.trans hc
  refine ⟨finish a 220 ?_ ?_, finish b 245 ?_ ?_⟩
  · subst a; decide +kernel
  · subst a; dsimp only [residue16]; decide +kernel
  · subst b; decide +kernel
  · subst b; dsimp only [residue16]; decide +kernel

set_option maxRecDepth 2048 in
private theorem no_small_factor (k : Nat) (pos : 1 ≤ k) (hi : k < 4097) :
    ¬ (128*k+1) ∣ ((13313 ^ 64 + 1) / 2 : Nat) ∧ ¬ (128*k+1) ∣ ((39937 ^ 64 + 1) / 2 : Nat) := by
  let prod (h : Nat) : Nat → Nat := Nat.rec (fun j => 128*j+1)
    (fun t ih j => ih j * ih (j+2^t)) h
  have member (h start j : Nat) (lo : start ≤ j) (bound : j < start+2^h) :
      (128*j+1) ∣ prod h start := by
    induction h generalizing start with
    | zero =>
      have eq : j = start := by simp only [Nat.pow_zero] at bound; omega
      subst j
      exact Nat.dvd_refl _
    | succ h ih =>
      change (128*j+1) ∣ prod h start * prod h (start+2^h)
      by_cases left : j < start+2^h
      · exact Nat.dvd_trans (ih start lo left) (Nat.dvd_mul_right _ _)
      · exact Nat.dvd_trans (ih (start+2^h) (by omega) (by rw [Nat.pow_succ] at bound; omega))
          (Nat.dvd_mul_left _ _)
  have cop : Nat.gcd (((13313 ^ 64 + 1) / 2 : Nat) * ((39937 ^ 64 + 1) / 2 : Nat)) (prod 12 1) = 1 := by
    change Nat.gcd (((13313 ^ 64 + 1) / 2 : Nat) * ((39937 ^ 64 + 1) / 2 : Nat))
      (Nat.rec (motive := fun _ => Nat → Nat) (fun j => 128*j+1)
        (fun t ih j => ih j * ih (j+2^t)) 12 1) = 1
    decide +kernel
  have hd := member 12 1 k pos hi
  have cannot (divides : (128*k+1) ∣ ((13313 ^ 64 + 1) / 2 : Nat) * ((39937 ^ 64 + 1) / 2 : Nat)) : False := by
    have both := Nat.dvd_gcd divides hd
    rw [cop] at both
    have eq := Nat.eq_one_of_dvd_one both
    omega
  exact ⟨fun h => cannot (Nat.dvd_trans h (Nat.dvd_mul_right _ _)),
    fun h => cannot (Nat.dvd_trans h (Nat.dvd_mul_left _ _))⟩

#print axioms both_fermat_gcd
#print axioms no_small_factor

end E1052SimultaneousSubmission
