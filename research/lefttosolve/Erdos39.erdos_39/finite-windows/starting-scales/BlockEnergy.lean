module
prelude
public import Init.Omega
public import Init.Data.Int.Pow
public import Init.Data.List.Perm
public import Init.Data.List.Range
public import Init.Data.Nat.Lemmas

public section
namespace DenseSidon.DyadicEnergy

/-- An increasing list encodes each positive internal difference by its predecessor. -/
def differenceCodes : List Nat → List Nat
  | [] => []
  | x :: xs => xs.map (fun y => (y - x) - 1) ++ differenceCodes xs

def blockCodes : List (List Nat) → List Nat
  | [] => []
  | b :: bs => differenceCodes b ++ blockCodes bs

def points : List (List Nat) → Nat
  | [] => 0
  | b :: bs => b.length + points bs

def energy : List (List Nat) → Nat
  | [] => 0
  | b :: bs => b.length^2 + energy bs

private theorem difference_count (xs : List Nat) :
    xs.length^2 = xs.length + 2*(differenceCodes xs).length := by
  induction xs with
  | nil => decide
  | cons x xs ih =>
    simp only [differenceCodes, List.length_map, List.length_append, List.length_cons]
    rw [Nat.pow_two] at ih ⊢
    simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]
    omega

theorem block_identity (bs : List (List Nat)) :
    energy bs = points bs + 2*(blockCodes bs).length := by
  induction bs with
  | nil => decide
  | cons b bs ih =>
    simp only [energy, points, blockCodes, List.length_append, ih, difference_count b]
    omega

/-- No short difference is used twice anywhere in the blocks. -/
theorem block_energy_le (bs : List (List Nat)) (h : Nat)
    (distinct : (blockCodes bs).Nodup)
    (short : ∀ c ∈ blockCodes bs, c < h - 1) :
    energy bs ≤ points bs + 2*(h-1) := by
  have sub : blockCodes bs ⊆ List.range (h-1) := by
    intro d hd
    rw [List.range_eq_range']
    exact List.mem_range'.mpr ⟨d, short d hd, by simp⟩
  have le := distinct.length_le_of_subset sub
  rw [List.length_range] at le
  rw [block_identity]
  omega

#print axioms block_identity
#print axioms block_energy_le
end DenseSidon.DyadicEnergy
