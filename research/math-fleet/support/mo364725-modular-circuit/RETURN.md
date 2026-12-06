# Verified modular-circuit support: exact review packet

Native job [145771455522](https://github.com/tharunekam/math-work/actions/runs/47551324109/job/145771455522) completed successfully for source commit e573fc31d26452ae1cadb441e4c988f3e5e0a22c, blob 82ff4d82c203192d8a73f7857068f271fb129a3f, source SHA-256 90614e29f2e2a0e54adcb6a3c45bafa7e4e36f02f71290119ab4ffb442691d87. The independent download of artifact 15946845744 was 4783 bytes, SHA-256 ca5f39710523b66ee0bcd3102553ad7d17792f72f722cdb89a3cca6d134cc549, Git blob ab0e015bfceedeb1036c96fa2ddfbf613c63b13b. All three exit codes were zero and all three stdout SHA-256 digests were recomputed from the ZIP. Strict module stdout was empty. Source has no sorry/admit/native_decide/axiom/opaque placeholders. The canonical statement dependency contains its registered placeholder, but the 19 exported proofs do not depend on sorryAx.

Pinned Lean 4.33.1 commit 819816b2e0a3bf405af45ae5c7af2491d8f5bee6 (aarch64 Linux); formal-conjectures 9097e2f90e66d2f6244209cb1c07f7120d17ec53; Mathlib 0df444a360eaa60ab8c11dca51a86af692955474; manifest SHA-256 c8ffc0d59f492007162fe54c68396e4b9f2f305fcf69210a7fbaf0b18fcd8cd9; canonical d314939e40a7987218d7041dba0cf77aa8226ec8. The exact strict checker is the workflow at the source commit above. The verify job is successful; its independent archive job was still queued at inspection.

The scope is generic finite integral matrices: nonzero prime-divisible actual row/column minors under rational independence and rank drop, intrinsic-to-displayed modular rank inequality (not its converse), support disjointness and the size contradiction 5+8>12, the conditional two-prime cut and index-one arithmetic, and the composite-modulus determinant obstruction under a Bezout witness. The lower bounds on prime-divisible physical minors, proper-subset rational independence, and index factorization are explicit hypotheses; they are not independently proved physical census results here. In particular, modular nonzero over a composite ring is not enough: the Bezout witness is needed. The separate IntrinsicCircuit.lean candidate is excluded; it was not in this immutable verifier source. No unrestricted MO-364725 claim or upstream PR is warranted.

## Exact exported signatures

```lean
theorem full_column_minor {R C : Type*} [Fintype R] [Fintype C] [DecidableEq C]
    (A : Matrix R C ℚ) (h : A.rank = Fintype.card C) :
    ∃ f : C → R, (A.submatrix f id).det ≠ 0

theorem rank_loss_minor {R C : Type*} [Fintype R] [Fintype C] [DecidableEq C]
    (p : ℕ) [Fact p.Prime] (A : Matrix R C ℤ)
    (hq : (A.map fun x => (x : ℚ)).rank = Fintype.card C)
    (hp : (A.map fun x => (x : ZMod p)).rank < Fintype.card C) :
    ∃ f : C ↪ R, (A.submatrix f id).det ≠ 0 ∧ (p : ℤ) ∣ (A.submatrix f id).det

theorem rank_loss_minimum_size {R C : Type*} [Fintype R] [Fintype C] [DecidableEq C]
    (p d : ℕ) [Fact p.Prime] (A : Matrix R C ℤ)
    (hq : (A.map fun x => (x : ℚ)).rank = Fintype.card C)
    (hp : (A.map fun x => (x : ZMod p)).rank < Fintype.card C)
    (bound : ∀ f : C ↪ R, (A.submatrix f id).det ≠ 0 →
      (p : ℤ) ∣ (A.submatrix f id).det → d ≤ Fintype.card C) :
    d ≤ Fintype.card C

theorem displayed_rank_le_intrinsic {R C L : Type*} [Fintype C] [Fintype L]
    (p : ℕ) [Fact p.Prime] (P : Matrix R L ℤ) (B : Matrix L C ℤ) :
    ((P * B).map fun x => (x : ZMod p)).rank ≤
      (B.map fun x => (x : ZMod p)).rank

theorem disjoint_support_bound {C : Type*} [Fintype C] [DecidableEq C]
    (s t : Finset C) (hd : Disjoint s t) (hs : 5 ≤ s.card) (ht : 8 ≤ t.card) :
    13 ≤ Fintype.card C

theorem coefficient_support_disjoint {C : Type*} [Fintype C] [DecidableEq C]
    (a : C → ℤ) (ha : ∀ i, a i = 2 ∨ a i = -2 ∨ a i = 3 ∨
      a i = -3 ∨ a i = 4 ∨ a i = -4) :
    Disjoint (Finset.univ.filter fun i => (a i : ZMod 2) ≠ 0)
      (Finset.univ.filter fun i => (a i : ZMod 3) ≠ 0)

theorem no_small_disjoint_modular_circuit {R C : Type*}
    [Fintype R] [Fintype C] [DecidableEq C]
    (A : Matrix R C ℤ) (s t : Finset C) (hd : Disjoint s t)
    (small : Fintype.card C ≤ 12)
    (hsq : ((A.submatrix id (Subtype.val : s → C)).map fun x => (x : ℚ)).rank = Fintype.card s)
    (htq : ((A.submatrix id (Subtype.val : t → C)).map fun x => (x : ℚ)).rank = Fintype.card t)
    (hs2 : ((A.submatrix id (Subtype.val : s → C)).map fun x => (x : ZMod 2)).rank < Fintype.card s)
    (ht3 : ((A.submatrix id (Subtype.val : t → C)).map fun x => (x : ZMod 3)).rank < Fintype.card t)
    (b2 : ∀ f : s ↪ R, (A.submatrix f (Subtype.val : s → C)).det ≠ 0 →
      (2 : ℤ) ∣ (A.submatrix f (Subtype.val : s → C)).det → 5 ≤ Fintype.card s)
    (b3 : ∀ f : t ↪ R, (A.submatrix f (Subtype.val : t → C)).det ≠ 0 →
      (3 : ℤ) ∣ (A.submatrix f (Subtype.val : t → C)).det → 8 ≤ Fintype.card t) :
    False

theorem rank_loss_of_kernel {K R C : Type*} [Field K] [Fintype C]
    (A : Matrix R C K) (a : C → K) (hn : a ≠ 0) (hz : A.mulVec a = 0) :
    A.rank < Fintype.card C

theorem support_rank_loss {K R C : Type*} [Field K] [DecidableEq K]
    [Fintype C] [DecidableEq C] (A : Matrix R C K) (a : C → K)
    (hn : a ≠ 0) (hz : A.mulVec a = 0) :
    let s := Finset.univ.filter (fun j => a j ≠ 0)
    (A.submatrix id (Subtype.val : s → C)).rank < Fintype.card s

theorem reduce_relation {R C : Type*} [Fintype C]
    (p : ℕ) (A : Matrix R C ℤ) (a : C → ℤ) (h : A.mulVec a = 0) :
    (A.map fun x => (x : ZMod p)).mulVec (fun j => (a j : ZMod p)) = 0

theorem independent_columns_of_le_rank {R C : Type*} [Fintype R] [Fintype C]
    (A : Matrix R C ℚ) (k : ℕ) (hk : k ≤ A.rank) :
    ∃ g : Fin k ↪ C, (A.submatrix id g).rank = k

theorem rank_drop_minor_of_bound {R C : Type*} [Fintype R] [Fintype C]
    (p : ℕ) [Fact p.Prime] (A : Matrix R C ℤ) (k : ℕ)
    (hq : k < (A.map fun x => (x : ℚ)).rank)
    (hp : (A.map fun x => (x : ZMod p)).rank ≤ k) :
    ∃ f : Fin (k+1) ↪ R, ∃ g : Fin (k+1) ↪ C,
      (A.submatrix f g).det ≠ 0 ∧ (p : ℤ) ∣ (A.submatrix f g).det

theorem rank_drop_lower_bound {R C : Type*} [Fintype R] [Fintype C]
    (p d k : ℕ) [Fact p.Prime] (A : Matrix R C ℤ)
    (hq : k < (A.map fun x => (x : ℚ)).rank)
    (hp : (A.map fun x => (x : ZMod p)).rank ≤ k)
    (bound : ∀ n : ℕ, ∀ f : Fin n ↪ R, ∀ g : Fin n ↪ C,
      (A.submatrix f g).det ≠ 0 → (p : ℤ) ∣ (A.submatrix f g).det → d ≤ n) :
    d ≤ k+1

theorem no_failed_two_prime_cut (r bU bV tU tV qU qV : ℕ)
    (small : r ≤ 11) (span2 : r ≤ bU + bV) (span3 : r ≤ tU + tV)
    (hq2 : bV ≤ qV) (hq3 : tU ≤ qU)
    (bound2 : bU < qU → 4 ≤ bU) (bound3 : tV < qV → 7 ≤ tV) :
    r ≤ bU + tV

theorem common_basis_index_one (t u D : ℤ) (ht : 0 < t) (hu : 0 < u)
    (factor : D = t * u) (small : D ≤ 4)
    (h2 : ¬ (2 : ℤ) ∣ t) (h3 : ¬ (3 : ℤ) ∣ t) : t = 1

theorem no_small_integral_circuit {R C : Type*} [Fintype R] [Fintype C] [DecidableEq C]
    (A : Matrix R C ℤ) (a : C → ℤ) (hrel : A.mulVec a = 0)
    (ha : ∀ i, a i = 2 ∨ a i = -2 ∨ a i = 3 ∨ a i = -3 ∨ a i = 4 ∨ a i = -4)
    (nonzero2 : (fun j => (a j : ZMod 2)) ≠ 0)
    (nonzero3 : (fun j => (a j : ZMod 3)) ≠ 0)
    (small : Fintype.card C ≤ 12)
    (proper_independent : ∀ s : Finset C, s ≠ Finset.univ →
      ((A.submatrix id (Subtype.val : s → C)).map fun x => (x : ℚ)).rank = Fintype.card s)
    (b2 : ∀ (s : Finset C) (f : s ↪ R),
      (A.submatrix f (Subtype.val : s → C)).det ≠ 0 →
      (2 : ℤ) ∣ (A.submatrix f (Subtype.val : s → C)).det → 5 ≤ Fintype.card s)
    (b3 : ∀ (s : Finset C) (f : s ↪ R),
      (A.submatrix f (Subtype.val : s → C)).det ≠ 0 →
      (3 : ℤ) ∣ (A.submatrix f (Subtype.val : s → C)).det → 8 ≤ Fintype.card s) :
    False

theorem det_zero_of_kernel_bezout {K C : Type*} [CommRing K] [Fintype C]
    [DecidableEq C] (M : Matrix C C K) (a w : C → K)
    (h : M.mulVec a = 0) (hbez : ∑ j, w j * a j = 1) : M.det = 0

theorem composite_minor_of_modular_kernel {R C : Type*}
    [Fintype R] [Fintype C] [DecidableEq C]
    (d : ℕ) (A : Matrix R C ℤ) (a w : C → ZMod d)
    (hq : (A.map fun x => (x : ℚ)).rank = Fintype.card C)
    (h : (A.map fun x => (x : ZMod d)).mulVec a = 0)
    (hbez : ∑ j, w j * a j = 1) :
    ∃ f : C ↪ R, (A.submatrix f id).det ≠ 0 ∧
      (d : ℤ) ∣ (A.submatrix f id).det

theorem composite_support_minor {R C : Type*}
    [Fintype R] [Fintype C] [DecidableEq C]
    (d : ℕ) (A : Matrix R C ℤ) (a w : C → ℤ)
    (hrel : A.mulVec a = 0) (hbez : ∑ j, w j * a j = 1)
    (hq : let s := Finset.univ.filter fun j => (a j : ZMod d) ≠ 0
      ((A.submatrix id (Subtype.val : s → C)).map fun x => (x : ℚ)).rank =
        Fintype.card s) :
    let s := Finset.univ.filter fun j => (a j : ZMod d) ≠ 0
    ∃ f : s ↪ R, (A.submatrix f (Subtype.val : s → C)).det ≠ 0 ∧
      (d : ℤ) ∣ (A.submatrix f (Subtype.val : s → C)).det
```

## Direct native axiom output

```text
'W112.ModularCircuit.full_column_minor' depends on axioms: [propext, Classical.choice, Quot.sound]
'W112.ModularCircuit.rank_loss_minor' depends on axioms: [propext, Classical.choice, Quot.sound]
'W112.ModularCircuit.rank_loss_minimum_size' depends on axioms: [propext, Classical.choice, Quot.sound]
'W112.ModularCircuit.displayed_rank_le_intrinsic' depends on axioms: [propext, Classical.choice, Quot.sound]
'W112.ModularCircuit.disjoint_support_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'W112.ModularCircuit.coefficient_support_disjoint' depends on axioms: [propext, Classical.choice, Quot.sound]
'W112.ModularCircuit.no_small_disjoint_modular_circuit' depends on axioms: [propext, Classical.choice, Quot.sound]
'W112.ModularCircuit.rank_loss_of_kernel' depends on axioms: [propext, Classical.choice, Quot.sound]
'W112.ModularCircuit.support_rank_loss' depends on axioms: [propext, Classical.choice, Quot.sound]
'W112.ModularCircuit.reduce_relation' depends on axioms: [propext, Classical.choice, Quot.sound]
'W112.ModularCircuit.independent_columns_of_le_rank' depends on axioms: [propext, Classical.choice, Quot.sound]
'W112.ModularCircuit.rank_drop_minor_of_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'W112.ModularCircuit.rank_drop_lower_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'W112.ModularCircuit.no_failed_two_prime_cut' depends on axioms: [propext, Quot.sound]
'W112.ModularCircuit.common_basis_index_one' depends on axioms: [propext, Classical.choice, Quot.sound]
'W112.ModularCircuit.no_small_integral_circuit' depends on axioms: [propext, Classical.choice, Quot.sound]
'W112.ModularCircuit.det_zero_of_kernel_bezout' depends on axioms: [propext, Classical.choice, Quot.sound]
'W112.ModularCircuit.composite_minor_of_modular_kernel' depends on axioms: [propext, Classical.choice, Quot.sound]
'W112.ModularCircuit.composite_support_minor' depends on axioms: [propext, Classical.choice, Quot.sound]
```

Independent replay run 47552709734 completed verify and archive successfully. Its exact source blob equals the original verified module and its 19 direct axiom lines equal the review above. The replay's source inventory also lists IntrinsicCircuit.lean, but its results do not certify that separate candidate; it is excluded.

The original byte-for-byte archive is retained at `research/math-fleet/support/mo364725-modular-circuit/receipts/47551324109-1/checker.zip` and the replay's direct logs at `research/math-fleet/support/mo364725-modular-circuit/receipts/47552709734-1/`.

Signed by mo364725-modular-circuit-20261205t1439z, generation 2, 2026-12-06T00:43:20Z. Source and native verification were produced in generation 1; official guarded reclaim ab597705110817c5a2e800fae812df0778f3fa9e. Parent acceptance remains pending.
