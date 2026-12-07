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

private theorem chunk_0 : Nat.gcd (((13313 ^ 64 + 1) / 2 : Nat) * ((39937 ^ 64 + 1) / 2 : Nat)) (Nat.rec (motive := fun _ => Nat → Nat) (fun j => 128*j+1) (fun t ih j => ih j * ih (j+2^t)) 12 1) = 1 := by decide +kernel

private theorem chunk_1 : Nat.gcd (((13313 ^ 64 + 1) / 2 : Nat) * ((39937 ^ 64 + 1) / 2 : Nat)) (Nat.rec (motive := fun _ => Nat → Nat) (fun j => 128*j+1) (fun t ih j => ih j * ih (j+2^t)) 12 4097) = 1 := by decide +kernel

private theorem chunk_2 : Nat.gcd (((13313 ^ 64 + 1) / 2 : Nat) * ((39937 ^ 64 + 1) / 2 : Nat)) (Nat.rec (motive := fun _ => Nat → Nat) (fun j => 128*j+1) (fun t ih j => ih j * ih (j+2^t)) 12 8193) = 1 := by decide +kernel

private theorem chunk_3 : Nat.gcd (((13313 ^ 64 + 1) / 2 : Nat) * ((39937 ^ 64 + 1) / 2 : Nat)) (Nat.rec (motive := fun _ => Nat → Nat) (fun j => 128*j+1) (fun t ih j => ih j * ih (j+2^t)) 12 12289) = 1 := by decide +kernel

private theorem chunk_4 : Nat.gcd (((13313 ^ 64 + 1) / 2 : Nat) * ((39937 ^ 64 + 1) / 2 : Nat)) (Nat.rec (motive := fun _ => Nat → Nat) (fun j => 128*j+1) (fun t ih j => ih j * ih (j+2^t)) 12 16385) = 1 := by decide +kernel

private theorem chunk_5 : Nat.gcd (((13313 ^ 64 + 1) / 2 : Nat) * ((39937 ^ 64 + 1) / 2 : Nat)) (Nat.rec (motive := fun _ => Nat → Nat) (fun j => 128*j+1) (fun t ih j => ih j * ih (j+2^t)) 12 20481) = 1 := by decide +kernel

private theorem chunk_6 : Nat.gcd (((13313 ^ 64 + 1) / 2 : Nat) * ((39937 ^ 64 + 1) / 2 : Nat)) (Nat.rec (motive := fun _ => Nat → Nat) (fun j => 128*j+1) (fun t ih j => ih j * ih (j+2^t)) 12 24577) = 1 := by decide +kernel

private theorem chunk_7 : Nat.gcd (((13313 ^ 64 + 1) / 2 : Nat) * ((39937 ^ 64 + 1) / 2 : Nat)) (Nat.rec (motive := fun _ => Nat → Nat) (fun j => 128*j+1) (fun t ih j => ih j * ih (j+2^t)) 12 28673) = 1 := by decide +kernel

private theorem chunk_8 : Nat.gcd (((13313 ^ 64 + 1) / 2 : Nat) * ((39937 ^ 64 + 1) / 2 : Nat)) (Nat.rec (motive := fun _ => Nat → Nat) (fun j => 128*j+1) (fun t ih j => ih j * ih (j+2^t)) 12 32769) = 1 := by decide +kernel

private theorem chunk_9 : Nat.gcd (((13313 ^ 64 + 1) / 2 : Nat) * ((39937 ^ 64 + 1) / 2 : Nat)) (Nat.rec (motive := fun _ => Nat → Nat) (fun j => 128*j+1) (fun t ih j => ih j * ih (j+2^t)) 12 36865) = 1 := by decide +kernel

private theorem chunk_10 : Nat.gcd (((13313 ^ 64 + 1) / 2 : Nat) * ((39937 ^ 64 + 1) / 2 : Nat)) (Nat.rec (motive := fun _ => Nat → Nat) (fun j => 128*j+1) (fun t ih j => ih j * ih (j+2^t)) 12 40961) = 1 := by decide +kernel

private theorem chunk_11 : Nat.gcd (((13313 ^ 64 + 1) / 2 : Nat) * ((39937 ^ 64 + 1) / 2 : Nat)) (Nat.rec (motive := fun _ => Nat → Nat) (fun j => 128*j+1) (fun t ih j => ih j * ih (j+2^t)) 12 45057) = 1 := by decide +kernel

private theorem chunk_12 : Nat.gcd (((13313 ^ 64 + 1) / 2 : Nat) * ((39937 ^ 64 + 1) / 2 : Nat)) (Nat.rec (motive := fun _ => Nat → Nat) (fun j => 128*j+1) (fun t ih j => ih j * ih (j+2^t)) 12 49153) = 1 := by decide +kernel

private theorem chunk_13 : Nat.gcd (((13313 ^ 64 + 1) / 2 : Nat) * ((39937 ^ 64 + 1) / 2 : Nat)) (Nat.rec (motive := fun _ => Nat → Nat) (fun j => 128*j+1) (fun t ih j => ih j * ih (j+2^t)) 12 53249) = 1 := by decide +kernel

private theorem chunk_14 : Nat.gcd (((13313 ^ 64 + 1) / 2 : Nat) * ((39937 ^ 64 + 1) / 2 : Nat)) (Nat.rec (motive := fun _ => Nat → Nat) (fun j => 128*j+1) (fun t ih j => ih j * ih (j+2^t)) 12 57345) = 1 := by decide +kernel

private theorem chunk_15 : Nat.gcd (((13313 ^ 64 + 1) / 2 : Nat) * ((39937 ^ 64 + 1) / 2 : Nat)) (Nat.rec (motive := fun _ => Nat → Nat) (fun j => 128*j+1) (fun t ih j => ih j * ih (j+2^t)) 12 61441) = 1 := by decide +kernel

private theorem chunk_16 : Nat.gcd (((13313 ^ 64 + 1) / 2 : Nat) * ((39937 ^ 64 + 1) / 2 : Nat)) (Nat.rec (motive := fun _ => Nat → Nat) (fun j => 128*j+1) (fun t ih j => ih j * ih (j+2^t)) 12 65537) = 1 := by decide +kernel

private theorem chunk_17 : Nat.gcd (((13313 ^ 64 + 1) / 2 : Nat) * ((39937 ^ 64 + 1) / 2 : Nat)) (Nat.rec (motive := fun _ => Nat → Nat) (fun j => 128*j+1) (fun t ih j => ih j * ih (j+2^t)) 12 69633) = 1 := by decide +kernel

private theorem chunk_18 : Nat.gcd (((13313 ^ 64 + 1) / 2 : Nat) * ((39937 ^ 64 + 1) / 2 : Nat)) (Nat.rec (motive := fun _ => Nat → Nat) (fun j => 128*j+1) (fun t ih j => ih j * ih (j+2^t)) 12 73729) = 1 := by decide +kernel

private theorem chunk_19 : Nat.gcd (((13313 ^ 64 + 1) / 2 : Nat) * ((39937 ^ 64 + 1) / 2 : Nat)) (Nat.rec (motive := fun _ => Nat → Nat) (fun j => 128*j+1) (fun t ih j => ih j * ih (j+2^t)) 12 77825) = 1 := by decide +kernel

private theorem chunk_20 : Nat.gcd (((13313 ^ 64 + 1) / 2 : Nat) * ((39937 ^ 64 + 1) / 2 : Nat)) (Nat.rec (motive := fun _ => Nat → Nat) (fun j => 128*j+1) (fun t ih j => ih j * ih (j+2^t)) 12 81921) = 1 := by decide +kernel

private theorem chunk_21 : Nat.gcd (((13313 ^ 64 + 1) / 2 : Nat) * ((39937 ^ 64 + 1) / 2 : Nat)) (Nat.rec (motive := fun _ => Nat → Nat) (fun j => 128*j+1) (fun t ih j => ih j * ih (j+2^t)) 12 86017) = 1 := by decide +kernel

private theorem chunk_22 : Nat.gcd (((13313 ^ 64 + 1) / 2 : Nat) * ((39937 ^ 64 + 1) / 2 : Nat)) (Nat.rec (motive := fun _ => Nat → Nat) (fun j => 128*j+1) (fun t ih j => ih j * ih (j+2^t)) 12 90113) = 1 := by decide +kernel

private theorem chunk_23 : Nat.gcd (((13313 ^ 64 + 1) / 2 : Nat) * ((39937 ^ 64 + 1) / 2 : Nat)) (Nat.rec (motive := fun _ => Nat → Nat) (fun j => 128*j+1) (fun t ih j => ih j * ih (j+2^t)) 12 94209) = 1 := by decide +kernel

set_option maxRecDepth 2048 in
private theorem no_small_factor (k : Nat) (pos : 1 ≤ k) (hi : k < 98305) :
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
  have checked (start : Nat) (lo : start ≤ k) (up : k < start+4096) (cop : Nat.gcd (((13313 ^ 64 + 1) / 2 : Nat) * ((39937 ^ 64 + 1) / 2 : Nat)) (prod 12 start) = 1) :
      ¬ (128*k+1) ∣ ((13313 ^ 64 + 1) / 2 : Nat) ∧ ¬ (128*k+1) ∣ ((39937 ^ 64 + 1) / 2 : Nat) := by
    have hd := member 12 start k lo up
    have cannot (divides : (128*k+1) ∣ ((13313 ^ 64 + 1) / 2 : Nat) * ((39937 ^ 64 + 1) / 2 : Nat)) : False := by
      have both := Nat.dvd_gcd divides hd
      rw [cop] at both
      have eq := Nat.eq_one_of_dvd_one both
      omega
    exact ⟨fun h => cannot (Nat.dvd_trans h (Nat.dvd_mul_right _ _)),
      fun h => cannot (Nat.dvd_trans h (Nat.dvd_mul_left _ _))⟩
  by_cases h0 : k < 4097
  · exact checked 1 (by omega) h0 chunk_0
  by_cases h1 : k < 8193
  · exact checked 4097 (by omega) h1 chunk_1
  by_cases h2 : k < 12289
  · exact checked 8193 (by omega) h2 chunk_2
  by_cases h3 : k < 16385
  · exact checked 12289 (by omega) h3 chunk_3
  by_cases h4 : k < 20481
  · exact checked 16385 (by omega) h4 chunk_4
  by_cases h5 : k < 24577
  · exact checked 20481 (by omega) h5 chunk_5
  by_cases h6 : k < 28673
  · exact checked 24577 (by omega) h6 chunk_6
  by_cases h7 : k < 32769
  · exact checked 28673 (by omega) h7 chunk_7
  by_cases h8 : k < 36865
  · exact checked 32769 (by omega) h8 chunk_8
  by_cases h9 : k < 40961
  · exact checked 36865 (by omega) h9 chunk_9
  by_cases h10 : k < 45057
  · exact checked 40961 (by omega) h10 chunk_10
  by_cases h11 : k < 49153
  · exact checked 45057 (by omega) h11 chunk_11
  by_cases h12 : k < 53249
  · exact checked 49153 (by omega) h12 chunk_12
  by_cases h13 : k < 57345
  · exact checked 53249 (by omega) h13 chunk_13
  by_cases h14 : k < 61441
  · exact checked 57345 (by omega) h14 chunk_14
  by_cases h15 : k < 65537
  · exact checked 61441 (by omega) h15 chunk_15
  by_cases h16 : k < 69633
  · exact checked 65537 (by omega) h16 chunk_16
  by_cases h17 : k < 73729
  · exact checked 69633 (by omega) h17 chunk_17
  by_cases h18 : k < 77825
  · exact checked 73729 (by omega) h18 chunk_18
  by_cases h19 : k < 81921
  · exact checked 77825 (by omega) h19 chunk_19
  by_cases h20 : k < 86017
  · exact checked 81921 (by omega) h20 chunk_20
  by_cases h21 : k < 90113
  · exact checked 86017 (by omega) h21 chunk_21
  by_cases h22 : k < 94209
  · exact checked 90113 (by omega) h22 chunk_22
  exact checked 94209 (by omega) hi chunk_23

#print axioms both_fermat_gcd
#print axioms no_small_factor

end E1052SimultaneousSubmission
