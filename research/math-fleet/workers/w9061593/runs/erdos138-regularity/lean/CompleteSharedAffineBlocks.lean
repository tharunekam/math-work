import FullCyclicGridPartition

namespace E138Regularity.Higher

/-- Simultaneous affine laws on arbitrary-depth sparse rows are valid on
every site of one disjoint partition of the original physical group.
No mark from any row is removed by the partition, and its shortest
block has length at least half the input power scale. -/
theorem complete_shared_affine_blocks {p L : ℕ} [Fact p.Prime] {I : Type*}
    {V : I → Type*} [∀ i, AddCommGroup (V i)]
    (A : I → Finset (ZMod p)) (f : ∀ i, ZMod p → V i) (slope : ∀ i, V i)
    (a q : ZMod p) (nz : q ≠ 0) (lp : 0 < L) (fit : L ≤ p)
    (rows : ∀ i (b : ZMod p), ∃ c : V i, ∀ j < L, b+j • q ∈ A i →
      f i (b+j • q) = c+j • slope i) :
    ∃ K : ℕ, 0 < K ∧ L ≤ 2*K ∧
      ∃ len : Fin (p/K) → ℕ,
        (∀ b, K ≤ len b ∧ len b ≤ L ∧ b.val*K+len b ≤ p) ∧
        Function.Bijective (fun z : (b : Fin (p/K)) × Fin (len b) =>
          a+q*((z.1.val*K+z.2.val : ℕ) : ZMod p)) ∧
        ∀ i b, ∃ c : V i, ∀ j : Fin (len b),
          let x := a+q*((b.val*K+j.val : ℕ) : ZMod p)
          x ∈ A i → f i x = c+j.val • slope i := by
  let K := (L+1)/2
  have kp : 0 < K := by dsimp only [K]; omega
  have up : 2*K ≤ L+1 := by dsimp only [K]; omega
  have down : L ≤ 2*K := by dsimp only [K]; omega
  have kfit : K ≤ p := by omega
  obtain ⟨len, size, bij⟩ := full_cyclic_grid_partition kp kfit a q nz
  have length (b : Fin (p/K)) : len b ≤ L := by have h := (size b).2.1; omega
  refine ⟨K, kp, down, len, fun b => ⟨(size b).1, length b, (size b).2.2⟩, bij, ?_⟩
  intro i b
  let start := a+q*((b.val*K : ℕ) : ZMod p)
  obtain ⟨c, line⟩ := rows i start
  refine ⟨c, ?_⟩
  intro j
  dsimp only
  have physical : a+q*((b.val*K+j.val : ℕ) : ZMod p) = start+j.val • q := by
    simp only [start, Nat.cast_add, nsmul_eq_mul]
    ring
  rw [physical]
  exact line j.val (j.isLt.trans_le (length b))

end E138Regularity.Higher
