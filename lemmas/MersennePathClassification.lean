import UnaryPathRecovery

/-! A unary edge sends an odd child `c` to `2^(g+1) * c - 1`. Every odd
integer at least three has a unique such path from a Mersenne number at least
three. `decodeMersennePath` reads the terminal exponent and path from binary
lengths. Primality of the reconstructed vertices is a separate condition. -/

namespace UnarySupplierPath

/-- The binary lengths of the endpoint and its deficit recover both dimensions
of a chain that starts at a Mersenne number. -/
theorem mersenne_dimensions (jumps : List Nat) {h : Nat} (start : 2 ≤ h) :
    let x := advance (2 ^ h - 1) jumps
    x.log2 + 1 = h + width jumps ∧
      (2 ^ (x.log2 + 1) - x).log2 = width jumps := by
  let x := advance (2 ^ h - 1) jumps
  let w := width jumps
  change x.log2 + 1 = h + w ∧ (2 ^ (x.log2 + 1) - x).log2 = w
  have account : x + (2 ^ w + offsets jumps) = 2 ^ (h + w) :=
    mersenne_bits jumps (by omega)
  have small : offsets jumps < 2 ^ w := offsets_lt_scale jumps
  have pos : 0 < (2 : Nat) ^ w := Nat.pow_pos (by decide)
  have sep : 2 ^ w * 2 ≤ 2 ^ (h + w - 1) := by
    rw [← Nat.pow_succ]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have high : (2 : Nat) ^ (h + w) = 2 ^ (h + w - 1) * 2 := by
    have total : h + w = (h + w - 1) + 1 := by omega
    exact (congrArg (fun j : Nat => 2 ^ j) total).trans (Nat.pow_succ _ _)
  have above : 2 ^ (h + w - 1) < x := by omega
  have below : x < 2 ^ ((h + w - 1) + 1) := by rw [Nat.pow_succ]; omega
  have logX := (Nat.log2_eq_iff (show x ≠ 0 by omega)).2 ⟨Nat.le_of_lt above, below⟩
  have dimension : x.log2 + 1 = h + w := by omega
  refine ⟨dimension, ?_⟩
  rw [dimension]
  have gap : 2 ^ (h + w) - x = 2 ^ w + offsets jumps := by omega
  rw [gap]
  apply (Nat.log2_eq_iff (by omega)).2
  rw [Nat.pow_succ]
  omega

/-- Remove one leading bit of the offset mask per iteration. Its position
is the width of the remaining suffix. -/
private def unpackOffsets : Nat → Nat → Nat → List Nat
  | 0, _, _ => []
  | fuel + 1, total, mask =>
    if mask = 0 then [] else
      let suffix := mask.log2
      (total - suffix - 1) :: unpackOffsets fuel suffix (mask - 2 ^ suffix)

private theorem length_le_width (xs : List Nat) : xs.length ≤ width xs := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons g rest ih =>
    change rest.length + 1 ≤ g + 1 + width rest
    omega

private theorem unpack_exact (xs : List Nat) {fuel : Nat} (enough : xs.length ≤ fuel) :
    unpackOffsets fuel (width xs) (offsets xs) = xs := by
  induction xs generalizing fuel with
  | nil => cases fuel <;> rfl
  | cons g rest ih =>
    cases fuel with
    | zero =>
      change rest.length + 1 ≤ 0 at enough
      omega
    | succ fuel =>
      have enough' : rest.length ≤ fuel := by
        change rest.length + 1 ≤ fuel + 1 at enough
        omega
      have small := offsets_lt_scale rest
      have pos : 0 < (2 : Nat) ^ width rest := Nat.pow_pos (by decide)
      have first : (2 ^ width rest + offsets rest).log2 = width rest := by
        apply (Nat.log2_eq_iff (by omega)).2
        rw [Nat.pow_succ]
        omega
      simp only [width, offsets, unpackOffsets, Nat.ne_of_gt (show 0 < 2 ^ width rest + offsets rest by omega),
        if_false, first, Nat.add_sub_cancel_left]
      have length : g + 1 + width rest - width rest - 1 = g := by omega
      rw [length, ih enough']

/-- Decode an endpoint into its Mersenne exponent and its jumps, in
terminal-to-root order. The validity domain is the odd integers at least three. -/
def decodeMersennePath (x : Nat) : Nat × List Nat :=
  let total := x.log2 + 1
  let deficit := 2 ^ total - x
  let w := deficit.log2
  (total - w, unpackOffsets w w (deficit - 2 ^ w))

/-- The executable decoder is a left inverse on the entire domain of paths. -/
theorem decode_mersenne_advance (xs : List Nat) {h : Nat} (hh : 2 ≤ h) :
    decodeMersennePath (advance (2 ^ h - 1) xs) = (h, xs) := by
  obtain ⟨ht, hw⟩ := mersenne_dimensions xs hh
  have account := mersenne_bits xs (show 0 < h by omega)
  have mask : 2 ^ (h + width xs) - advance (2 ^ h - 1) xs - 2 ^ width xs = offsets xs := by omega
  unfold decodeMersennePath
  dsimp only
  rw [hw, ht, mask, Nat.add_sub_cancel, unpack_exact xs (length_le_width xs)]

/-- A unary path from a Mersenne terminal of exponent at least two is unique
even when the exponent, width, and list of jumps are all unknown. -/
theorem mersenne_path_unique {h k : Nat} {xs ys : List Nat} (hh : 2 ≤ h) (hk : 2 ≤ k)
    (same : advance (2 ^ h - 1) xs = advance (2 ^ k - 1) ys) :
    h = k ∧ xs = ys := by
  obtain ⟨left, leftDeficit⟩ := mersenne_dimensions xs hh
  obtain ⟨right, rightDeficit⟩ := mersenne_dimensions ys hk
  rw [same] at left leftDeficit
  have widths : width xs = width ys := leftDeficit.symm.trans rightDeficit
  have exponents : h = k := by omega
  subst k
  have large : (2 : Nat) ^ 2 ≤ 2 ^ h := Nat.pow_le_pow_right (by decide) hh
  exact ⟨rfl, eq_of_width_advance (by omega) widths same⟩

private theorem split_twos (n : Nat) (positive : 0 < n) :
    ∃ k u : Nat, n = 2 ^ k * u ∧ u % 2 = 1 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases even : n % 2 = 0
    · have smaller : n / 2 < n := by omega
      have half_pos : 0 < n / 2 := by omega
      obtain ⟨k, u, factor, odd⟩ := ih (n / 2) smaller half_pos
      refine ⟨k + 1, u, ?_, odd⟩
      calc
        n = 2 * (n / 2) := by omega
        _ = 2 * (2 ^ k * u) := by rw [factor]
        _ = 2 ^ (k + 1) * u := by rw [Nat.pow_succ]; ac_rfl
    · exact ⟨0, n, by simp, by omega⟩

private theorem advance_snoc (v g : Nat) (jumps : List Nat) :
    advance v (jumps ++ [g]) = 2 ^ (g + 1) * advance v jumps - 1 := by
  induction jumps generalizing v with
  | nil => rfl
  | cons a rest ih => exact ih (2 ^ (a + 1) * v - 1)

/-- Every odd integer at least three occurs on a path beginning at a
Mersenne number with exponent at least two. -/
theorem exists_mersenne_path {x : Nat} (lower : 3 ≤ x) (odd : x % 2 = 1) :
    ∃ (h : Nat) (jumps : List Nat), 2 ≤ h ∧ advance (2 ^ h - 1) jumps = x := by
  induction x using Nat.strongRecOn with
  | ind x ih =>
    obtain ⟨k, u, factor, uodd⟩ := split_twos (x + 1) (by omega)
    cases k with
    | zero => simp at factor; omega
    | succ k =>
      by_cases terminal : u = 1
      · subst u
        rw [Nat.mul_one] at factor
        refine ⟨k + 1, [], ?_, ?_⟩
        · cases k with
          | zero => simp at factor; omega
          | succ k => omega
        · change 2 ^ (k + 1) - 1 = x
          omega
      · have at_least_two : (2 : Nat) ≤ 2 ^ (k + 1) :=
          Nat.pow_le_pow_right (by decide : 0 < (2 : Nat)) (by omega : 1 ≤ k + 1)
        have twice := Nat.mul_le_mul_right u at_least_two
        have smaller : u < x := by omega
        obtain ⟨h, jumps, hh, ending⟩ := ih u smaller (by omega) uodd
        refine ⟨h, jumps ++ [k], hh, ?_⟩
        rw [advance_snoc, ending]
        omega


/-- Decoding an odd endpoint at least three always returns an admissible
Mersenne exponent and a chain that evaluates to the original endpoint. -/
theorem advance_decoded_mersenne {x : Nat} (lower : 3 ≤ x) (odd : x % 2 = 1) :
    let row := decodeMersennePath x
    2 ≤ row.1 ∧ advance (2 ^ row.1 - 1) row.2 = x := by
  obtain ⟨h, jumps, hh, he⟩ := exists_mersenne_path lower odd
  have encoded := decode_mersenne_advance jumps hh
  rw [he] at encoded
  change 2 ≤ (decodeMersennePath x).1 ∧ advance (2 ^ (decodeMersennePath x).1 - 1)
    (decodeMersennePath x).2 = x
  rw [encoded]
  exact ⟨hh, he⟩

end UnarySupplierPath
