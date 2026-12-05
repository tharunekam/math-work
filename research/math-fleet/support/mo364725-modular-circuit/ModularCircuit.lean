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
  let := b.fintypeIndexOfRankLtAleph0 (Module.rank_lt_aleph0 ℚ (C → ℚ))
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
  rcases ha i with h | h | h | h | h | h
  · exact h₂ (by rw [h]; decide)
  · exact h₂ (by rw [h]; decide)
  · exact h₃ (by rw [h]; decide)
  · exact h₃ (by rw [h]; decide)
  · exact h₂ (by rw [h]; decide)
  · exact h₂ (by rw [h]; decide)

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
  exact hn hk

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
  calc
    (∑ j : s, A i j * a j) = ∑ j ∈ s, A i j * a j :=
      Finset.sum_coe_sort (s := s) (f := fun j : C => A i j * a j)
    _ = ∑ j : C, A i j * a j := by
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
  have hsum : (∑ j, A i j * a j) = 0 := congrFun h i
  have hmap := congrArg (Int.castRingHom (ZMod p)) hsum
  change (∑ j, (Int.castRingHom (ZMod p)) (A i j) * (Int.castRingHom (ZMod p)) (a j)) = 0
  simpa only [map_sum, map_mul, map_zero] using hmap

/-- Choose independent actual columns, not linear combinations of columns. -/
theorem independent_columns_of_le_rank {R C : Type*} [Fintype R] [Fintype C]
    (A : Matrix R C ℚ) (k : ℕ) (hk : k ≤ A.rank) :
    ∃ g : Fin k ↪ C, (A.submatrix id g).rank = k := by
  classical
  let S := Submodule.span ℚ (Set.range A.col)
  have hm : ∀ j : C, A.col j ∈ S := fun j => Submodule.subset_span ⟨j, rfl⟩
  let cols : C → S := fun j => ⟨A.col j, hm j⟩
  have hs : Submodule.span ℚ (Set.range cols) = ⊤ :=
    (Submodule.span_range_subtype_eq_top_iff S hm).2 rfl
  let b := Module.Basis.ofSpan (le_of_eq hs.symm)
  let := b.fintypeIndexOfRankLtAleph0 (Module.rank_lt_aleph0 ℚ S)
  have hc := Module.finrank_eq_card_basis b
  have hr : Module.finrank ℚ S = A.rank := A.rank_eq_finrank_span_cols.symm
  have hc' := (Fintype.card_fin k).trans_le (hk.trans (hr.symm.trans hc).le)
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hc'
  have hex : ∀ j, ∃ i : C, cols i = b j := by
    intro j
    exact Module.Basis.ofSpan_subset (le_of_eq hs.symm) ⟨j, rfl⟩
  choose f hf using hex
  have hi : LinearIndependent ℚ (fun i : Fin k => A.col (f (e i))) := by
    have h := (b.linearIndependent.comp e e.injective).map' S.subtype
      (LinearMap.ker_eq_bot.mpr S.injective_subtype)
    have heq : (S.subtype ∘ fun i : Fin k => b (e i)) =
        fun i : Fin k => A.col (f (e i)) := by
      funext i
      exact congrArg Subtype.val (hf (e i)).symm
    change LinearIndependent ℚ (S.subtype ∘ fun i : Fin k => b (e i)) at h
    rwa [heq] at h
  let g : Fin k ↪ C := ⟨f ∘ e, fun i j hij => hi.injective (congrArg A.col hij)⟩
  refine ⟨g, ?_⟩
  have hrow : LinearIndependent ℚ (A.submatrix id g)ᵀ.row := hi
  rw [← Matrix.rank_transpose, hrow.rank_matrix, Fintype.card_fin]

/-- A strict rank drop relative to an intrinsic upper bound gives a genuine
physical minor of order one larger than that bound. -/
theorem rank_drop_minor_of_bound {R C : Type*} [Fintype R] [Fintype C]
    (p : ℕ) [Fact p.Prime] (A : Matrix R C ℤ) (k : ℕ)
    (hq : k < (A.map fun x => (x : ℚ)).rank)
    (hp : (A.map fun x => (x : ZMod p)).rank ≤ k) :
    ∃ f : Fin (k+1) ↪ R, ∃ g : Fin (k+1) ↪ C,
      (A.submatrix f g).det ≠ 0 ∧ (p : ℤ) ∣ (A.submatrix f g).det := by
  classical
  obtain ⟨g, hg⟩ := independent_columns_of_le_rank (A.map fun x => (x : ℚ)) (k+1) hq
  have hq' : ((A.submatrix id g).map fun x => (x : ℚ)).rank =
      Fintype.card (Fin (k+1)) := by
    rw [Fintype.card_fin]
    exact hg
  have hle := Matrix.rank_submatrix_le (A.map fun x => (x : ZMod p)) id g
  change ((A.submatrix id g).map fun x => (x : ZMod p)).rank ≤ _ at hle
  have hp' : ((A.submatrix id g).map fun x => (x : ZMod p)).rank <
      Fintype.card (Fin (k+1)) := by
    rw [Fintype.card_fin]
    omega
  obtain ⟨f, hn, hd⟩ := rank_loss_minor p (A.submatrix id g) hq' hp'
  exact ⟨f, g, hn, hd⟩

theorem rank_drop_lower_bound {R C : Type*} [Fintype R] [Fintype C]
    (p d k : ℕ) [Fact p.Prime] (A : Matrix R C ℤ)
    (hq : k < (A.map fun x => (x : ℚ)).rank)
    (hp : (A.map fun x => (x : ZMod p)).rank ≤ k)
    (bound : ∀ n : ℕ, ∀ f : Fin n ↪ R, ∀ g : Fin n ↪ C,
      (A.submatrix f g).det ≠ 0 → (p : ℤ) ∣ (A.submatrix f g).det → d ≤ n) :
    d ≤ k+1 := by
  obtain ⟨f, g, hn, hd⟩ := rank_drop_minor_of_bound p A k hq hp
  exact bound (k+1) f g hn hd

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
  · exact (h2 ⟨1, by omega⟩).elim
  · exact (h3 ⟨1, by omega⟩).elim
  · exact (h2 ⟨2, by omega⟩).elim

/-- A genuine integral relation with coefficients of magnitudes two, three
or four cannot have both nonzero modular reductions on independent supports
of total length at most twelve, under the displayed physical minor bounds. -/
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
    False := by
  let s := Finset.univ.filter fun j => (a j : ZMod 2) ≠ 0
  let t := Finset.univ.filter fun j => (a j : ZMod 3) ≠ 0
  have hd : Disjoint s t := coefficient_support_disjoint a ha
  have hs : s ≠ ∅ := by
    intro he
    apply nonzero2
    funext j
    by_contra hne
    have hm : j ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩
    simp [he] at hm
  have ht : t ≠ ∅ := by
    intro he
    apply nonzero3
    funext j
    by_contra hne
    have hm : j ∈ t := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩
    simp [he] at hm
  have hsproper : s ≠ Finset.univ := by
    intro he
    apply ht
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro i hi
    have hs' : i ∈ s := he ▸ Finset.mem_univ i
    exact Finset.disjoint_left.mp hd hs' hi
  have htproper : t ≠ Finset.univ := by
    intro he
    apply hs
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro i hi
    have ht' : i ∈ t := he ▸ Finset.mem_univ i
    exact Finset.disjoint_left.mp hd hi ht'
  exact no_small_disjoint_modular_circuit A s t hd small
    (proper_independent s hsproper) (proper_independent t htproper)
    (support_rank_loss (A.map fun x => (x : ZMod 2)) _ nonzero2 (reduce_relation 2 A a hrel))
    (support_rank_loss (A.map fun x => (x : ZMod 3)) _ nonzero3 (reduce_relation 3 A a hrel))
    (b2 s) (b3 t)


/-- A unimodular kernel vector over a commutative ring forces a zero
determinant, including residue rings of composite characteristic. The
explicit Bezout witness is not a field assumption. -/
theorem det_zero_of_kernel_bezout {K C : Type*} [CommRing K] [Fintype C]
    [DecidableEq C] (M : Matrix C C K) (a w : C → K)
    (h : M.mulVec a = 0) (hbez : ∑ j, w j * a j = 1) : M.det = 0 := by
  have hm : M.det • a = 0 := by
    calc
      M.det • a = (M.det • (1 : Matrix C C K)).mulVec a := by
        rw [Matrix.smul_mulVec, Matrix.one_mulVec]
      _ = (M.adjugate * M).mulVec a := by rw [Matrix.adjugate_mul]
      _ = M.adjugate.mulVec (M.mulVec a) :=
        (Matrix.mulVec_mulVec a M.adjugate M).symm
      _ = 0 := by rw [h, Matrix.mulVec_zero]
  have hh (i : C) : M.det * a i = 0 := congrFun hm i
  calc
    M.det = M.det * (∑ i, w i * a i) := by rw [hbez, mul_one]
    _ = ∑ i, w i * (M.det * a i) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      ac_rfl
    _ = 0 := by simp [hh]

/-- A rationally independent physical rectangle with a unimodular modular
kernel vector has a nonzero physical minor divisible by the entire modulus.
No primality, unit entry or field rank is assumed. -/
theorem composite_minor_of_modular_kernel {R C : Type*}
    [Fintype R] [Fintype C] [DecidableEq C]
    (d : ℕ) (A : Matrix R C ℤ) (a w : C → ZMod d)
    (hq : (A.map fun x => (x : ℚ)).rank = Fintype.card C)
    (h : (A.map fun x => (x : ZMod d)).mulVec a = 0)
    (hbez : ∑ j, w j * a j = 1) :
    ∃ f : C ↪ R, (A.submatrix f id).det ≠ 0 ∧
      (d : ℤ) ∣ (A.submatrix f id).det := by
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
  have hB : (B.map fun x => (x : ZMod d)).mulVec a = 0 := by
    funext i
    exact congrFun h (f i)
  have hz := det_zero_of_kernel_bezout (B.map fun x => (x : ZMod d)) a w hB hbez
  have hd : (B.det : ZMod d) = 0 := by
    rw [Int.cast_det]
    exact hz
  exact ⟨⟨f, inj⟩, nz, (ZMod.intCast_zmod_eq_zero_iff_dvd B.det d).mp hd⟩

/-- Restrict a primitive integral relation (given with its integral Bezout
witness) to its nonzero support modulo any natural modulus. If that support
is rationally independent, a nonzero physical minor on precisely those
columns is divisible by the entire modulus. -/
theorem composite_support_minor {R C : Type*}
    [Fintype R] [Fintype C] [DecidableEq C]
    (d : ℕ) (A : Matrix R C ℤ) (a w : C → ℤ)
    (hrel : A.mulVec a = 0) (hbez : ∑ j, w j * a j = 1)
    (hq : let s := Finset.univ.filter fun j => (a j : ZMod d) ≠ 0
      ((A.submatrix id (Subtype.val : s → C)).map fun x => (x : ℚ)).rank =
        Fintype.card s) :
    let s := Finset.univ.filter fun j => (a j : ZMod d) ≠ 0
    ∃ f : s ↪ R, (A.submatrix f (Subtype.val : s → C)).det ≠ 0 ∧
      (d : ℤ) ∣ (A.submatrix f (Subtype.val : s → C)).det := by
  classical
  dsimp only at hq ⊢
  let s := Finset.univ.filter fun j => (a j : ZMod d) ≠ 0
  let v : s → ZMod d := fun j => (a j : ZMod d)
  let u : s → ZMod d := fun j => (w j : ZMod d)
  have hz := reduce_relation d A a hrel
  have hout (j : C) (hj : j ∉ s) : (a j : ZMod d) = 0 := by
    by_contra hn
    exact hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hn⟩)
  have hB : ((A.submatrix id (Subtype.val : s → C)).map
      fun x => (x : ZMod d)).mulVec v = 0 := by
    funext i
    change (∑ j : s, (A i j : ZMod d) * (a j : ZMod d)) = 0
    calc
      (∑ j : s, (A i j : ZMod d) * (a j : ZMod d)) =
          ∑ j ∈ s, (A i j : ZMod d) * (a j : ZMod d) :=
        Finset.sum_coe_sort (s := s)
          (f := fun j : C => (A i j : ZMod d) * (a j : ZMod d))
      _ = ∑ j : C, (A i j : ZMod d) * (a j : ZMod d) := by
        apply Finset.sum_subset (Finset.subset_univ s)
        intro j _ hj
        rw [hout j hj, mul_zero]
      _ = 0 := congrFun hz i
  have hbez' : ∑ j : s, u j * v j = 1 := by
    change (∑ j : s, (w j : ZMod d) * (a j : ZMod d)) = 1
    calc
      (∑ j : s, (w j : ZMod d) * (a j : ZMod d)) =
          ∑ j ∈ s, (w j : ZMod d) * (a j : ZMod d) :=
        Finset.sum_coe_sort (s := s)
          (f := fun j : C => (w j : ZMod d) * (a j : ZMod d))
      _ = ∑ j : C, (w j : ZMod d) * (a j : ZMod d) := by
        apply Finset.sum_subset (Finset.subset_univ s)
        intro j _ hj
        rw [hout j hj, mul_zero]
      _ = 1 := by
        have hmap := congrArg (Int.castRingHom (ZMod d)) hbez
        change (∑ j, (Int.castRingHom (ZMod d)) (w j) *
          (Int.castRingHom (ZMod d)) (a j)) = 1
        simpa only [map_sum, map_mul, map_one] using hmap
  exact composite_minor_of_modular_kernel d (A.submatrix id
    (Subtype.val : s → C)) v u hq hB hbez'

end W112.ModularCircuit
