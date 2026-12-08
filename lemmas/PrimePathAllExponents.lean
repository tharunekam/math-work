import PrimePathSingleTerminal

/-! A finite residue check at eleven and the odd-divisor obstruction complete
the W154 prime-chain argument for every binary scale exponent L ≥ 3. -/

namespace PrimePathAllExponents

open BranchPathGain BranchPathTail PrimePathBarrier PrimePathCyclotomic PrimePathSingleTerminal

private def smallIndex (l : Nat) : Nat := if l = 4 then 2 else if l = 6 then 1 else 0
private def smallFactor (l : Nat) : Nat :=
  if l = 4 ∨ l = 6 then 11 else if l = 8 then 7 else if l = 10 then 23 else 3

private theorem small_table : ∀ j : Fin 11, 3 ≤ j.val →
    let k := smallIndex j.val
    let d := smallFactor j.val
    let X := 2 ^ j.val
    let v := 2 ^ (k + 1) * (X - 1) + 1
    k + 1 ≤ j.val ∧ 1 < d ∧ d < v ∧ d ∣ v := by decide

/-- Relative depth, counted from the first vertex p = 2X-1. -/
private def depth11 (r : Nat) : Nat :=
  match r with
  | 1 => 4 | 2 => 6 | 3 => 7 | 4 => 2 | 5 => 8
  | 6 => 1 | 7 => 5 | 8 => 3 | _ => 0

private theorem residue_table : ∀ r : Fin 10, 0 < r.val →
    depth11 r.val + 1 ≤ 10 ∧
    (2 ^ (depth11 r.val + 1) * ((2 ^ r.val + 10) % 11) + 1) % 11 = 0 := by decide

private theorem residue_period (L : Nat) : 2 ^ L % 11 = 2 ^ (L % 10) % 11 := by
  conv => lhs; rw [← Nat.mod_add_div L 10, Nat.pow_add, Nat.pow_mul, Nat.mul_mod,
    Nat.pow_mod (2 ^ 10) (L / 10) 11]
  simp [show 2 ^ 10 % 11 = 1 by decide]

/-- No finite path of prime vertices from 2X−1 supplies the required
cyclotomic product for X=2^L, L≥3 and q≥3. Only absence of proper
divisors of the vertices is used. -/
theorem all_exponents {L q : Nat} (ss : List Step) (hL : 3 ≤ L) (hq : 3 ≤ q)
    (hall : AllVertices NoProperDivisor (2 * 2 ^ L - 1) ss) :
    let X := 2 ^ L
    eulerNumerator (2 * X - 1) ss * (X ^ q + 1) <
      eulerDenominator (2 * X - 1) ss * ((X + 1) * X ^ (q - 1)) := by
  let X := 2 ^ L
  have hX : 1 < X := Nat.one_lt_two_pow (by omega : L ≠ 0)
  by_cases small : L < 11
  · obtain ⟨hk,hd,hl,hm⟩ := small_table ⟨L,small⟩ hL
    exact ratio_lt_of_forbidden ss hX (Nat.pow_le_pow_right (by decide) hk) hq hall
      (fun h => h _ hd hl hm)
  by_cases period : L % 10 = 0
  · let D := L / 5
    have split : D * 5 = L := by dsimp [D]; omega
    have hD : 0 < D := by dsimp [D]; omega
    have premise : AllVertices NoProperDivisor (2 * 2 ^ (D * 5) - 1) ss := by
      simpa only [split] using hall
    simpa only [split] using
      (odd_part_excludes_path (D := D) (s := 5) ss hD (by decide) (by decide) hq premise)
  let r : Fin 10 := ⟨L % 10, Nat.mod_lt _ (by decide)⟩
  obtain ⟨hk,hm⟩ := residue_table r (by dsimp [r]; omega)
  let u := 2 ^ (depth11 r.val + 1)
  have hxmod : (X - 1) % 11 = (2 ^ r.val + 10) % 11 := by
    have he : X % 11 = (2 ^ r.val) % 11 := residue_period L
    omega
  have div : 11 ∣ u * (X - 1) + 1 := by
    apply Nat.dvd_of_mod_eq_zero
    change (u * (X - 1) + 1) % 11 = 0
    let a := (2 ^ r.val + 10) % 11
    have reduced : (u * (X - 1)) % 11 = (u * a) % 11 := by
      calc
        _ = (u % 11 * ((X - 1) % 11)) % 11 := Nat.mul_mod _ _ _
        _ = (u % 11 * (a % 11)) % 11 := by rw [hxmod]; simp [a]
        _ = _ := (Nat.mul_mod _ _ _).symm
    calc
      _ = (((u * (X - 1)) % 11) + (1 % 11)) % 11 := Nat.add_mod _ _ _
      _ = (((u * a) % 11) + (1 % 11)) % 11 := by rw [reduced]
      _ = (u * a + 1) % 11 := (Nat.add_mod _ _ _).symm
      _ = 0 := hm
  have low : 2 ^ 11 ≤ X := Nat.pow_le_pow_right (by decide) (by omega)
  have hu : 1 ≤ u := Nat.two_pow_pos _
  have grow := Nat.mul_le_mul_right (X - 1) hu
  rw [Nat.one_mul] at grow
  have gt : 11 < u * (X - 1) + 1 := by omega
  exact ratio_lt_of_forbidden ss hX (Nat.pow_le_pow_right (by decide) (by omega : depth11 r.val + 1 ≤ L))
    hq hall (fun h => h 11 (by decide) gt div)

end PrimePathAllExponents
