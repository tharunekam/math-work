import Mathlib

/-! Modular rank losses in the actual displayed integral rows.
The rank bounds are hypotheses, not claims about arbitrary simplex matrices. -/
namespace W112.ModularCircuit

open Matrix

theorem full_column_minor {R C : Type*} [Fintype R] [Fintype C] [DecidableEq C]
    (A : Matrix R C ℚ) (h : A.rank = Fintype.card C) :
    ∃ f : C → R, (A.submatrix f id).det ≠ 0 := by
  classical
  have hs : Submodule.span ℚ (Set.range A.row) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [← A.rank_eq_finrank_span_row, h, Module.finrank_pi]
  let b := Module.Basis.ofSpan (le_of_eq hs.symm)
  letI := b.fintypeIndexOfRankLtAleph0 (Module.rank_lt_aleph0 ℚ (C → ℚ))
  have hc := Module.finrank_eq_card_basis b
  rw [Module.finrank_pi] at hc
  let e := Fintype.equivOfCardEq hc
  have hex : ∀ j, ∃ i : R, A.row i = b j := by
    intro j
    exact Module.Basis.ofSpan_subset (le_of_eq hs.symm) ⟨j, rfl⟩
  choose f hf using hex
  have heq : (A.submatrix (f ∘ e) id).row = fun j => b (e j) := by
    funext j
    exact hf (e j)
  have hi : LinearIndependent ℚ (A.submatrix (f ∘ e) id).row := by
    rw [heq]
    exact b.linearIndependent.comp e e.injective
  exact ⟨f ∘ e, ((Matrix.isUnit_iff_isUnit_det _).mp
    (Matrix.linearIndependent_rows_iff_isUnit.mp hi)).ne_zero⟩

theorem rank_loss_minor {R C : Type*} [Fintype R] [Fintype C] [DecidableEq C]
    (p : ℕ) [Fact p.Prime] (A : Matrix R C ℤ)
    (hq : (A.map fun x => (x : ℚ)).rank = Fintype.card C)
    (hp : (A.map fun x => (x : ZMod p)).rank < Fintype.card C) :
    ∃ f : C ↪ R, (A.submatrix f id).det ≠ 0 ∧ (p : ℤ) ∣ (A.submatrix f id).det := by
  classical
  obtain ⟨f, hf⟩ := full_column_minor (A.map fun x => (x : ℚ)) hq
  let B := A.submatrix f id
  have nz : B.det ≠ 0 := by
    intro hz
    apply hf
    change (B.map fun x => (x : ℚ)).det = 0
    rw [← Int.cast_det, hz, Int.cast_zero]
  have inj : Function.Injective f := by
    intro i j hij
    by_contra hne
    apply nz
    apply Matrix.det_zero_of_row_eq hne
    funext k
    change A (f i) k = A (f j) k
    rw [hij]
  have hz : (B.map fun x => (x : ZMod p)).det = 0 := by
    by_contra hn
    have hr := Matrix.rank_of_det_ne_zero hn
    have hle := Matrix.rank_submatrix_le (A.map fun x => (x : ZMod p)) f (id : C → C)
    change (B.map fun x => (x : ZMod p)).rank ≤ _ at hle
    omega
  have hd : (B.det : ZMod p) = 0 := by
    rw [Int.cast_det]
    exact hz
  exact ⟨⟨f, inj⟩, nz, (ZMod.intCast_zmod_eq_zero_iff_dvd B.det p).mp hd⟩

theorem rank_loss_minimum_size {R C : Type*} [Fintype R] [Fintype C] [DecidableEq C]
    (p d : ℕ) [Fact p.Prime] (A : Matrix R C ℤ)
    (hq : (A.map fun x => (x : ℚ)).rank = Fintype.card C)
    (hp : (A.map fun x => (x : ZMod p)).rank < Fintype.card C)
    (bound : ∀ f : C ↪ R, (A.submatrix f id).det ≠ 0 →
      (p : ℤ) ∣ (A.submatrix f id).det → d ≤ Fintype.card C) :
    d ≤ Fintype.card C := by
  obtain ⟨f, hn, hd⟩ := rank_loss_minor p A hq hp
  exact bound f hn hd

theorem displayed_rank_le_intrinsic {R C L : Type*} [Fintype C] [Fintype L]
    (p : ℕ) [Fact p.Prime] (P : Matrix R L ℤ) (B : Matrix L C ℤ) :
    ((P * B).map fun x => (x : ZMod p)).rank ≤
      (B.map fun x => (x : ZMod p)).rank := by
  classical
  change ((P * B).map (Int.castRingHom (ZMod p))).rank ≤
    (B.map (Int.castRingHom (ZMod p))).rank
  rw [Matrix.map_mul]
  exact Matrix.rank_mul_le_right _ _

theorem disjoint_support_bound {C : Type*} [Fintype C] [DecidableEq C]
    (s t : Finset C) (hd : Disjoint s t) (hs : 5 ≤ s.card) (ht : 8 ≤ t.card) :
    13 ≤ Fintype.card C := by
  have h := Finset.card_le_card (Finset.subset_univ (s ∪ t))
  rw [Finset.card_union_of_disjoint hd, Finset.card_univ] at h
  omega

theorem coefficient_support_disjoint {C : Type*} [Fintype C] [DecidableEq C]
    (a : C → ℤ) (ha : ∀ i, a i = 2 ∨ a i = -2 ∨ a i = 3 ∨
      a i = -3 ∨ a i = 4 ∨ a i = -4) :
    Disjoint (Finset.univ.filter fun i => (a i : ZMod 2) ≠ 0)
      (Finset.univ.filter fun i => (a i : ZMod 3) ≠ 0) := by
  apply Finset.disjoint_left.mpr
  intro i h2 h3
  have h₂ := (Finset.mem_filter.mp h2).2
  have h₃ := (Finset.mem_filter.mp h3).2
  rcases ha i with h|h|h|h|h|h <;> rw [h] at h₂ h₃ <;> norm_num at h₂ h₃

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
    False := by
  have h2 := rank_loss_minimum_size 2 5 (A.submatrix id (Subtype.val : s → C)) hsq hs2 b2
  have h3 := rank_loss_minimum_size 3 8 (A.submatrix id (Subtype.val : t → C)) htq ht3 b3
  rw [Fintype.card_coe] at h2 h3
  have h := disjoint_support_bound s t hd h2 h3
  omega

/-- A nonzero vector in the kernel gives a strict loss of displayed column rank. -/
theorem rank_loss_of_kernel {K R C : Type*} [Field K] [Fintype C]
    (A : Matrix R C K) (a : C → K) (hn : a ≠ 0) (hz : A.mulVec a = 0) :
    A.rank < Fintype.card C := by
  have h := LinearMap.finrank_range_add_finrank_ker A.mulVecLin
  rw [← Matrix.rank, Module.finrank_pi] at h
  by_contra hlt
  have hdim : Module.finrank K (LinearMap.ker A.mulVecLin) = 0 := by omega
  have hk : a ∈ LinearMap.ker A.mulVecLin := by
    simpa only [LinearMap.mem_ker, Matrix.mulVecLin_apply] using hz
  rw [Submodule.finrank_eq_zero.mp hdim] at hk
  exact hn (Submodule.mem_bot.mp hk)

/-- Restrict a nonzero modular relation to its exact nonzero support. -/
theorem support_rank_loss {K R C : Type*} [Field K] [DecidableEq K]
    [Fintype C] [DecidableEq C] (A : Matrix R C K) (a : C → K)
    (hn : a ≠ 0) (hz : A.mulVec a = 0) :
    let s := Finset.univ.filter (fun j => a j ≠ 0)
    (A.submatrix id (Subtype.val : s → C)).rank < Fintype.card s := by
  dsimp only
  let s := Finset.univ.filter (fun j => a j ≠ 0)
  let v : s → K := fun j => a j
  have hv : v ≠ 0 := by
    intro eq
    apply hn
    funext j
    by_cases hj : a j = 0
    · exact hj
    · have hm : j ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩
      exact congrFun eq ⟨j, hm⟩
  apply rank_loss_of_kernel (A.submatrix id (Subtype.val : s → C)) v hv
  funext i
  change (∑ j : s, A i j * a j) = 0
  rw [Finset.sum_coe_sort]
  calc
    ∑ j ∈ s, A i j * a j = ∑ j : C, A i j * a j := by
      apply Finset.sum_subset (Finset.subset_univ s)
      intro j _ hj
      have h0 : a j = 0 := by
        by_contra h0
        exact hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0⟩)
      rw [h0, mul_zero]
    _ = 0 := congrFun hz i

/-- Reduce a genuine integral relation entrywise, with no change of coordinates. -/
theorem reduce_relation {R C : Type*} [Fintype C]
    (p : ℕ) (A : Matrix R C ℤ) (a : C → ℤ) (h : A.mulVec a = 0) :
    (A.map fun x => (x : ZMod p)).mulVec (fun j => (a j : ZMod p)) = 0 := by
  funext i
  have hmap := Matrix.map_mulVec (Int.castRingHom (ZMod p)) A a i
  change ((A.mulVec a i : ℤ) : ZMod p) =
    (A.map fun x => (x : ZMod p)).mulVec (fun j => (a j : ZMod p)) i at hmap
  rw [h, Pi.zero_apply, Int.cast_zero] at hmap
  exact hmap.symm

/-- Rank-cut arithmetic with intrinsic ranks. The supplied lower bounds are exactly
the conclusions of a nonzero physical minor witness of order k+1. -/
theorem no_failed_two_prime_cut (r bU bV tU tV qU qV : ℕ)
    (small : r ≤ 11) (span2 : r ≤ bU + bV) (span3 : r ≤ tU + tV)
    (hq2 : bV ≤ qV) (hq3 : tU ≤ qU)
    (bound2 : bU < qU → 4 ≤ bU) (bound3 : tV < qV → 7 ≤ tV) :
    r ≤ bU + tV := by
  by_contra h
  have hU : bU < qU := by omega
  have hV : tV < qV := by omega
  have hb := bound2 hU
  have ht := bound3 hV
  omega

/-- Intrinsic index one from a nonzero physical determinant factorization.
The second factor is the index of the projected full lattice. -/
theorem common_basis_index_one (t u D : ℤ) (ht : 0 < t) (hu : 0 < u)
    (factor : D = t * u) (small : D ≤ 4)
    (h2 : ¬ (2 : ℤ) ∣ t) (h3 : ¬ (3 : ℤ) ∣ t) : t = 1 := by
  have hu1 : 1 ≤ u := by omega
  have hle : t ≤ D := by
    rw [factor]
    nlinarith [mul_nonneg (le_of_lt ht) (sub_nonneg.mpr hu1)]
  have hcases : t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 := by omega
  rcases hcases with h|h|h|h
  · exact h
  · exact (h2 (by rw [h]; norm_num)).elim
  · exact (h3 (by rw [h]; norm_num)).elim
  · exact (h2 (by rw [h]; norm_num)).elim

end W112.ModularCircuit
