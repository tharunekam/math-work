import BlockPartition
import BlockModulus
import BlockCanonical

/-! Polynomial control of the canonical Jacobsthal covering length at every cutoff. -/

namespace Fleet687.Bonferroni

open Finset Nat

private def revBlock (x m j : ℕ) := scaleBlock x (m-1-j)
private def order (j : ℕ) := 7+j
private def endpoint (m j : ℕ) := 2^(2^(m-j))

private theorem setup (x m : ℕ) (hx : 2 ≤ x) (covers : x ≤ blockScale m) :
    (∀ j < m, Disjoint (accumulated 2 (revBlock x m) order j).carrier (revBlock x m j)) ∧
    (accumulated 2 (revBlock x m) order m).carrier = primesLE x := by
  constructor
  · intro j hj
    rw [accumulated_carrier]
    apply Finset.disjoint_left.mpr
    intro p old fresh
    rcases mem_union.mp old with two | prev
    · have eq := mem_singleton.mp two
      have lower := (mem_scaleBlock.mp fresh).2.1
      have base : 2 ≤ blockScale (m-1-j) := by
        change 2^1 ≤ (2 : ℕ)^(2^(m-1-j))
        exact Nat.pow_le_pow_right (by decide) (by positivity)
      omega
    · obtain ⟨i, hi, hp⟩ := mem_biUnion.mp prev
      have lt := mem_range.mp hi
      exact Finset.disjoint_left.mp (scaleBlock_disjoint x (show m-1-i ≠ m-1-j by omega)) hp fresh
  · rw [accumulated_carrier]
    have reverse : (range m).biUnion (revBlock x m) = (range m).biUnion (scaleBlock x) := by
      ext p
      constructor
      · intro hp
        obtain ⟨j, h, inBlock⟩ := mem_biUnion.mp hp
        have lt := mem_range.mp h
        exact mem_biUnion.mpr ⟨m-1-j, mem_range.mpr (by omega), inBlock⟩
      · intro hp
        obtain ⟨i, h, inBlock⟩ := mem_biUnion.mp hp
        have lt := mem_range.mp h
        refine mem_biUnion.mpr ⟨m-1-i, mem_range.mpr (by omega), ?_⟩
        change p ∈ scaleBlock x (m-1-(m-1-i))
        rwa [show m-1-(m-1-i) = i by omega]
    rw [reverse, prime_block_partition x m hx]
    ext p
    exact ⟨fun h => (mem_filter.mp h).1, fun h => mem_filter.mpr ⟨h, (mem_primesLE.mp h).1.trans covers⟩⟩

private theorem scale_moduli (x m : ℕ)
    (separate : ∀ j < m, Disjoint (accumulated 2 (revBlock x m) order j).carrier (revBlock x m j)) :
    ∀ T ∈ (accumulated 2 (revBlock x m) order m).core ∪ (accumulated 2 (revBlock x m) order m).extra,
      (∏ p ∈ T, p) ≤ 2*(blockScale m)^34 := by
  have size (j : ℕ) (hj : j < m) (p : ℕ) (hp : p ∈ revBlock x m j) : p ≤ endpoint m j := by
    have high := (mem_scaleBlock.mp hp).2.2.1
    change p ≤ 2^(2^((m-1-j)+1)) at high
    rwa [show m-1-j+1 = m-j by omega] at high
  have limits : (∏ j ∈ range m, (endpoint m j)^(2*order j+1)) ≤ (blockScale m)^34 := by
    calc
      _ = ∏ j ∈ range m, (2 : ℕ)^((15+2*j)*2^(m-j)) := by
        apply prod_congr rfl
        intro j _hj
        change (2^(2^(m-j)))^(2*(7+j)+1) = _
        rw [← pow_mul, show 2*(7+j)+1 = 15+2*j by omega, Nat.mul_comm]
      _ = 2^(∑ j ∈ range m, (15+2*j)*2^(m-j)) := Finset.prod_pow_eq_pow_sum .. 
      _ ≤ 2^(34*2^m) := Nat.pow_le_pow_right (by decide) (by have h := block_exponent_sum m; omega)
      _ = (blockScale m)^34 := by unfold blockScale; rw [← pow_mul, Nat.mul_comm]
  intro T member
  have bound := accumulated_modulus 2 (revBlock x m) order (endpoint m) m (by decide)
    (fun j _ => by dsimp [endpoint]; positivity) size separate T member
  exact bound.trans (Nat.mul_le_mul_left 2 limits)

private theorem scale_moments (x m : ℕ) :
    let Q := revBlock x m
    let v := fun p : ℕ => (p : ℝ)⁻¹
    (∀ j < m, 0 < blockTrunc (Q j) v (2*order j)) ∧
    (∑ j ∈ range m, (blockTrunc (Q j) v (2*order j) - blockTrunc (Q j) v (2*order j+1)) /
      blockTrunc (Q j) v (2*order j) ≤ 1/2) := by
  let Q := revBlock x m
  let v := fun p : ℕ => (p : ℝ)⁻¹
  let u := fun j => blockTrunc (Q j) v (2*order j)
  let l := fun j => blockTrunc (Q j) v (2*order j+1)
  have using_block (j : ℕ) :
      (1/81 : ℝ) ≤ ∏ p ∈ Q j, (1-v p) ∧ ∀ s : ℕ,
      (2 : ℝ)^s*(∑ T ∈ (Q j).powersetCard s, ∏ p ∈ T, v p) ≤ 81 := by
    let a := 2^(m-1-j)
    have old := (dyadic_block_estimates x a (by dsimp [a]; positivity)).2
    simpa only [Q, revBlock, scaleBlock, blockScale, v, a, pow_succ' 2 (m-1-j)] using old
  have base (j : ℕ) : 1/81 ≤ u j := by
    apply (using_block j).1.trans
    apply (block_trunc_envelopes (Q j) v _ (order j)).2
    intro p hp
    have prime := (mem_scaleBlock.mp hp).1
    have lo : (1 : ℝ) ≤ p := by exact_mod_cast prime.pos
    exact ⟨by positivity, by simpa only [v, one_div, inv_one] using
      one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1) lo⟩
  have gap (j : ℕ) : (2 : ℝ)^(15+2*j)*(u j-l j) ≤ 81 := by
    dsimp only [u, l]
    rw [block_trunc_gap, show 15+2*j = 2*order j+1 by dsimp [order]; omega]
    exact (using_block j).2 _
  exact ⟨fun j _ => lt_of_lt_of_le (by norm_num) (base j),
    geometric_error_budget m u l (fun j _ => base j) (fun j _ => gap j)⟩

/-- An unconditional polynomial upper bound for the original canonical quantity,
uniform over the prescribed prime residues. -/
theorem Y_polynomial (x : ℕ) (hx : 2 ≤ x) : Erdos687.Y x ≤ 2^70*x^69 := by
  let m := (x.log2+1).log2+1
  have window := canonical_block_window x hx
  have data := setup x m hx window.1
  let D := 2*(blockScale m)^34
  let H := 2*x*D+1
  have moments := scale_moments x m
  have strict : Erdos687.Y x < H := Y_lt_of_accumulated (x := x) (H := H) (D := D) (by omega)
    2 m (revBlock x m) order data.1 data.2 (scale_moduli x m data.1) moments.1 moments.2 (by dsimp [H]; omega)
  have local : Erdos687.Y x ≤ 2*x*(2*(blockScale m)^34) := Nat.le_of_lt_succ strict
  calc
    _ ≤ 2*x*(2*(blockScale m)^34) := local
    _ ≤ 2*x*(2*((2*x)^2)^34) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left window.2 34))
    _ = 2^70*x^69 := by ring

end Fleet687.Bonferroni

#print axioms Fleet687.Bonferroni.Y_polynomial
