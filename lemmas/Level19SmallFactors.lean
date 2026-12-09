import CofactorArithmetic

namespace Level19Numerics

def candidate (k : Nat) : Nat := 1 + 2 ^ 20 * k

private def testIndex (k : Nat) : Bool :=
  !(squareMod 257 (candidate k) 19 + 1 == candidate k)

private def testBlock (start : Nat) (length : Nat) : Bool :=
  (List.range length).all (fun i => testIndex (start + i))

private theorem testBlock_sound {start length k : Nat}
    (checked : testBlock start length = true)
    (lo : start ≤ k) (hi : k < start + length) : testIndex k = true := by
  have hm : k - start ∈ List.range length := List.mem_range.mpr (by omega)
  have result := List.all_eq_true.mp checked (k - start) hm
  simpa [Nat.add_sub_of_le lo] using result

private theorem square_remainder {a q : Nat} (hq : 1 < q)
    (hd : q ∣ a + 1) : a % q + 1 = q := by
  have h := Nat.dvd_iff_mod_eq_zero.mp hd
  have hlt := Nat.mod_lt a (by omega : 0 < q)
  rw [Nat.add_mod, Nat.mod_eq_of_lt hq] at h
  by_cases heq : a % q + 1 = q
  · exact heq
  have hsmall : a % q + 1 < q := by omega
  rw [Nat.mod_eq_of_lt hsmall] at h
  omega

private theorem residue_of_dvd {b q e : Nat} (hq : 1 < q)
    (hd : q ∣ b ^ (2 ^ e) + 1) : squareMod b q e + 1 = q :=
  (congrArg (fun t : Nat => t + 1) (squareMod_eq b q e)).trans (square_remainder hq hd)

set_option maxRecDepth 8192 in
private theorem block_zero : testBlock 1 256 = true := by decide

theorem exclude_first_256 {k : Nat} (low : 1 ≤ k) (high : k ≤ 256) :
    ¬ candidate k ∣ 257 ^ (2 ^ 19 : Nat) + 1 := by
  have h := testBlock_sound block_zero low (by omega : k < 1 + 256)
  intro hd
  have hq : 1 < candidate k := by dsimp [candidate]; omega
  have heq := residue_of_dvd (b := 257) (e := 19) hq hd
  unfold testIndex at h
  rw [heq] at h
  simp at h

#print axioms exclude_first_256
end Level19Numerics
