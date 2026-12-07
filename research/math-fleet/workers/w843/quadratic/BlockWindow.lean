import BlockPartition
import BlockModulus
import BlockOrders

/-! Dyadic prime supports and modulus bounds at an arbitrary initial block order. -/

namespace Fleet687.Bonferroni

open Finset Nat

def reversedScaleBlock (x m j : ℕ) := scaleBlock x (m-1-j)
private def endpoint (m j : ℕ) := 2^(2^(m-j))

theorem scale_setup (x m : ℕ) (k : ℕ → ℕ) (hx : 2 ≤ x) (covers : x ≤ blockScale m) :
    (∀ j < m, Disjoint (accumulated 2 (reversedScaleBlock x m) k j).carrier (reversedScaleBlock x m j)) ∧
    (accumulated 2 (reversedScaleBlock x m) k m).carrier = primesLE x := by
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
        have power_positive : 0 < (2 : ℕ)^(m-1-j) := by positivity
        exact Nat.pow_le_pow_right (by decide) (by omega)
      omega
    · obtain ⟨i, hi, hp⟩ := mem_biUnion.mp prev
      have lt := mem_range.mp hi
      exact Finset.disjoint_left.mp (scaleBlock_disjoint x (show m-1-i ≠ m-1-j by omega)) hp fresh
  · rw [accumulated_carrier]
    have reverse : (range m).biUnion (reversedScaleBlock x m) = (range m).biUnion (scaleBlock x) := by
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

theorem order_moduli (x m a : ℕ)
    (separate : ∀ j < m, Disjoint (accumulated 2 (reversedScaleBlock x m) (fun j => a+j) j).carrier (reversedScaleBlock x m j)) :
    ∀ T ∈ (accumulated 2 (reversedScaleBlock x m) (fun j => a+j) m).core ∪ (accumulated 2 (reversedScaleBlock x m) (fun j => a+j) m).extra,
      (∏ p ∈ T, p) ≤ 2*(blockScale m)^(4*a+6) := by
  have size (j : ℕ) (hj : j < m) (p : ℕ) (hp : p ∈ reversedScaleBlock x m j) : p ≤ endpoint m j := by
    have high := (mem_scaleBlock.mp hp).2.2.1
    change p ≤ 2^(2^((m-1-j)+1)) at high
    rwa [show m-1-j+1 = m-j by omega] at high
  have limits : (∏ j ∈ range m, (endpoint m j)^(2*(a+j)+1)) ≤ (blockScale m)^(4*a+6) := by
    calc
      _ = ∏ j ∈ range m, (2 : ℕ)^((2*a+1+2*j)*2^(m-j)) := by
        apply prod_congr rfl
        intro j _hj
        change (2^(2^(m-j)))^(2*(a+j)+1) = _
        rw [← pow_mul, show 2*(a+j)+1 = (2*a+1+2*j) by omega, Nat.mul_comm]
      _ = 2^(∑ j ∈ range m, (2*a+1+2*j)*2^(m-j)) := Finset.prod_pow_eq_pow_sum ..
      _ ≤ 2^((4*a+6)*2^m) := Nat.pow_le_pow_right (by decide) (by have h := general_block_exponents a m; omega)
      _ = (blockScale m)^(4*a+6) := by unfold blockScale; rw [← pow_mul, Nat.mul_comm]
  intro T member
  have bound := accumulated_modulus 2 (reversedScaleBlock x m) (fun j => a+j) (endpoint m) m (by decide)
    (fun j _ => by
      have positive : 0 < endpoint m j := by
        dsimp [endpoint]
        positivity
      omega) size separate T member
  exact bound.trans (Nat.mul_le_mul_left 2 limits)

end Fleet687.Bonferroni

#print axioms Fleet687.Bonferroni.scale_setup
#print axioms Fleet687.Bonferroni.order_moduli
