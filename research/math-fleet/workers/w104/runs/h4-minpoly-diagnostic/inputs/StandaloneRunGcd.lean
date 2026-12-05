import OMAReductions.R_oeis_a401119_R1_H4_R1_H2_R1

/- W104's complete Mersenne determinant and six-input argument.
   The canonical fibre, subfield, Artin–Schreier, inverse and orbit lemmas
   are W23's checked A401119 contributions at 42ffba824ab222d69075213e8075fc2541c52a96.
   The polynomial gcd bridge is the standalone H4.R1.H1 proof. -/


namespace A401119.MersenneIntervalCycle

/-- The length of the backwards arc from a to b, using representatives in [0,m). -/
def backwardDistance (m a b : Nat) : Nat := if b ≤ a then a-b else m-(b-a)

/-- Mark the points 0,L,2L,...,kL on a circle of length kL+b with 0<b≤L.
The directed graph that allows backwards steps of lengths 1 through L
induces exactly one directed cycle on the marked points. -/
theorem backward_edge {L k b i j : Nat} (hL : 0<L) (hk : 0<k) (hb : 0<b)
    (hbL : b≤L) (hi : i≤k) (hj : j≤k) :
    (0<backwardDistance (k*L+b) (i*L) (j*L) ∧
       backwardDistance (k*L+b) (i*L) (j*L)≤L) ↔
      i=j+1 ∨ (i=0 ∧ j=k) := by
  by_cases hji : j≤i
  · have hmul := Nat.mul_le_mul_right L hji
    simp only [backwardDistance, if_pos hmul]
    constructor
    · rintro ⟨hp,hd⟩
      left
      apply Classical.byContradiction
      intro hn
      have hij : j<i := by
        apply Classical.byContradiction
        intro h
        have : i=j := by omega
        subst i
        omega
      have hle : j+2≤i := by omega
      have hm := Nat.mul_le_mul_right L hle
      rw [Nat.add_mul, Nat.two_mul] at hm
      omega
    · rintro (e | ⟨a,f⟩)
      · rw [e, Nat.add_mul, Nat.one_mul]; omega
      · omega
  · have hij : i<j := by omega
    have hm : i*L < j*L := Nat.mul_lt_mul_of_pos_right hij hL
    have hjm := Nat.mul_le_mul_right L hj
    simp only [backwardDistance, if_neg (Nat.not_le_of_gt hm)]
    constructor
    · rintro ⟨_,hd⟩
      right
      have hi0 : i=0 := by
        apply Classical.byContradiction
        intro hn
        have hm' := Nat.mul_le_mul_right L (show 1≤i by omega)
        rw [Nat.one_mul] at hm'
        omega
      refine ⟨hi0, ?_⟩
      subst i
      apply Classical.byContradiction
      intro hn
      have hm' := Nat.mul_le_mul_right L (show j+1≤k by omega)
      rw [Nat.add_mul, Nat.one_mul] at hm'
      simp at hd
      omega
    · rintro (ha | ⟨ha,hj'⟩)
      · omega
      · subst i; subst j; simp; omega

/-- There is at least one unmarked index if the allowed step interval contains 1 and 2. -/
theorem skips_one {L k b : Nat} (hL : 2≤L) (hk : 0<k) (hb : 0<b) :
    1<k*L+b ∧ ∀ i : Nat, i*L ≠ 1 := by
  have h := Nat.mul_le_mul_right L (show 1≤k by omega)
  rw [Nat.one_mul] at h
  constructor
  · omega
  · intro i
    by_cases hi : i=0
    · simp [hi]
    · have h' := Nat.mul_le_mul_right L (show 1≤i by omega)
      rw [Nat.one_mul] at h'
      omega

theorem circle_decomposition {m L : Nat} (hL : 0<L) (hm : L<m) :
    ∃ k b : Nat, 0<k ∧ 0<b ∧ b≤L ∧ m=k*L+b := by
  let k := (m-1)/L
  let b := (m-1)%L+1
  have hd := Nat.mod_add_div (m-1) L
  have hlt := Nat.mod_lt (m-1) hL
  refine ⟨k,b, Nat.div_pos_iff.mpr ⟨hL, by omega⟩, by dsimp [b]; omega,
      by dsimp [b]; omega, ?_⟩
  dsimp [k,b]
  rw [Nat.mul_comm]
  omega

theorem distance_eq_mod {m a b : Nat} (ha : a<m) (hb : b<m) :
    backwardDistance m a b = (m+a-b)%m := by
  by_cases h : b≤a
  · have he : m+a-b=(a-b)+m := by omega
    simp [backwardDistance,h,he,Nat.mod_eq_of_lt (show a-b<m by omega)]
  · have he : m+a-b=m-(b-a) := by omega
    simp [backwardDistance,h,he,Nat.mod_eq_of_lt (show m-(b-a)<m by omega)]

end A401119.MersenneIntervalCycle

namespace A401119.MersenneSlopes
open scoped BigOperators
open Finset

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K]

/-- In a field with more than two elements the unique value omitted by an injection
of the multiplicative group into the field is the negative of its value sum. -/
theorem omitted_value (hq : 2 < Fintype.card K) (s : Kˣ → K) (hs : Function.Injective s) :
    ∀ x : Kˣ, s x ≠ -∑ u : Kˣ, s u := by
  classical
  let e : Kˣ ↪ K := ⟨s,hs⟩
  let V := (Finset.univ : Finset Kˣ).map e
  have hc : Vᶜ.card = 1 := by
    rw [Finset.card_compl]
    simp only [V, Finset.card_map, Finset.card_univ, Fintype.card_units]
    omega
  obtain ⟨c, hsingle⟩ := Finset.card_eq_one.mp hc
  have ht : (∑ x : K, x) = 0 := by
    simpa only [pow_one] using FiniteField.sum_pow_lt_card_sub_one K 1 (by omega)
  have hv : (∑ x ∈ V, x) = ∑ u : Kˣ, s u := by
    simp [V,e]
  have H := Finset.sum_add_sum_compl V (fun v : K => v)
  rw [hsingle, Finset.sum_singleton, hv, ht] at H
  have heq : c= -∑ u : Kˣ, s u := eq_neg_of_add_eq_zero_right H
  intro u hu
  have hmem : s u ∈ V := by exact Finset.mem_map.mpr ⟨u, Finset.mem_univ u, rfl⟩
  have hcnot : c ∉ V := by
    have : c∈Vᶜ := by rw [hsingle]; simp
    exact Finset.mem_compl.mp this
  exact hcnot (by rwa [heq, ← hu])

/-- The slope of the binary partial trace, in power-sum form on nonzero tags. -/
def slope (k : ℕ) (u : Kˣ) : K := ∑ i ∈ Finset.range k, (u : K)^(2^i-1)

theorem slope_sum {k m : ℕ} (hk : 0<k) (hkm : k≤m) (hcard : Fintype.card K=2^m) :
    (∑ u : Kˣ, slope k u) = -1 := by
  classical
  unfold slope
  rw [Finset.sum_comm]
  rw [Finset.sum_eq_single 0]
  · simp only [Nat.pow_zero, Nat.sub_self]
    rw [FiniteField.sum_pow_units K 0]
    simp
  · intro i hi hi0
    have hle : i<m := lt_of_lt_of_le (Finset.mem_range.mp hi) hkm
    have hpow : 2^i < 2^m := Nat.pow_lt_pow_right (by decide) hle
    have hpos : 1 < 2^i := Nat.one_lt_two_pow hi0
    rw [FiniteField.sum_pow_units K (2^i-1), if_neg]
    intro hd
    have hle' := Nat.le_of_dvd (by omega : 0<2^i-1) hd
    omega
  · intro h; exact False.elim (h (Finset.mem_range.mpr hk))

theorem short_run_has_collision [CharP K 2] {k m : ℕ} (hodd : Odd k) (hk : 0<k)
    (hkm : k≤m) (hcard : Fintype.card K=2^m) (hq : 2<Fintype.card K) :
    ¬ Function.Injective (slope (K:=K) k) := by
  intro hi
  have h := omitted_value hq _ hi (1:Kˣ)
  rw [slope_sum hk hkm hcard, neg_neg] at h
  apply h
  obtain ⟨t, rfl⟩ := hodd
  simp [slope, Nat.cast_add, Nat.cast_mul, CharTwo.two_eq_zero]

end A401119.MersenneSlopes

namespace A401119.MersennePrincipalMinors

open Matrix Finset Polynomial
open scoped BigOperators Matrix

variable {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]

/-- Expansion by all principal minors with a separate weight in every diagonal entry. -/
theorem det_add_diagonal (A : Matrix ι ι R) (w : ι → R) :
    (A+Matrix.diagonal w).det =
      ∑ s : Finset ι, (∏ i ∈ sᶜ, w i)*
          (A.submatrix (Subtype.val : s → ι) (Subtype.val : s → ι)).det := by
  classical
  let D := (Matrix.detRowAlternating : (ι → R) [⋀^ι]→ₗ[R] R)
  change D ((fun i => A i) + (fun i => Matrix.diagonal w i)) = _
  rw [D.map_add_univ]
  apply Finset.sum_congr rfl
  intro s _
  have hs :
      s.piecewise (fun i => A i) (fun i => Matrix.diagonal w i) =
        fun i => (if i ∈ sᶜ then w i else 1) •
          (s.piecewise A (1 : Matrix ι ι R) i) := by
    funext i j
    by_cases hi : i ∈ s
    · simp [Finset.piecewise,hi]
    · simp [Finset.piecewise,hi,Matrix.diagonal_apply,Matrix.one_apply,mul_ite]
  rw [hs,D.map_smul_univ,Finset.prod_ite_mem_eq,smul_eq_mul]
  congr 1
  exact Matrix.det_piecewise_one_eq_submatrix_det A s

/-- Binary place values distinguish all choices of diagonal entries in the determinant. -/
def mask {m : ℕ} (s : Finset (Fin m)) : ℕ := ∑ i ∈ sᶜ, 2^(i:ℕ)

theorem mask_injective (m : ℕ) : Function.Injective (@mask m) := by
  intro s t h
  have hmap : sᶜ.map Fin.valEmbedding = tᶜ.map Fin.valEmbedding := by
    apply Finset.geomSum_injective (by decide : 2≤2)
    simpa [mask] using h
  have hc : sᶜ=tᶜ := Finset.map_injective Fin.valEmbedding hmap
  simpa using congrArg (fun u : Finset (Fin m) => uᶜ) hc

/-- Coefficients of a single-variable Dickson-type determinant read its individual minors. -/
theorem binary_coefficient {m : ℕ} (A : Matrix (Fin m) (Fin m) R) (s : Finset (Fin m)) :
    ((A.map (Polynomial.C : R →+* R[X])+
      Matrix.diagonal (fun i : Fin m => (X : R[X])^(2^(i:ℕ)))).det).coeff (mask s) =
      (A.submatrix (Subtype.val : s → Fin m) (Subtype.val : s → Fin m)).det := by
  classical
  rw [det_add_diagonal, Polynomial.finsetSum_coeff]
  have term (u : Finset (Fin m)) :
      (∏ i ∈ uᶜ, (X : R[X])^(2^(i:ℕ))) *
        (((A.map (Polynomial.C : R →+* R[X])).submatrix (Subtype.val : u → Fin m)
          (Subtype.val : u → Fin m)).det) =
      monomial (mask u) ((A.submatrix (Subtype.val : u → Fin m)
          (Subtype.val : u → Fin m)).det) := by
    rw [Finset.prod_pow_eq_pow_sum, mul_comm, ← Polynomial.C_mul_X_pow_eq_monomial]
    congr 1
    exact (RingHom.map_det Polynomial.C _).symm
  simp_rw [term,Polynomial.coeff_monomial]
  rw [Finset.sum_eq_single_of_mem s (Finset.mem_univ s), if_pos rfl]
  intro t _ hne
  exact if_neg ((mask_injective m).ne hne)

end A401119.MersennePrincipalMinors

namespace A401119.MersenneCycleMinor
open A401119.MersenneIntervalCycle Matrix Finset
variable {R : Type*} [CommRing R] [Nontrivial R]

theorem permutation_minor_nonzero {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n R) (σ : Equiv.Perm n)
    (h : ∀ i j, A i j = if i = σ j then 1 else 0) : A.det ≠ 0 := by
  classical
  have hm : A.submatrix σ id = 1 := by
    ext i j
    simp [Matrix.submatrix_apply, h, Matrix.one_apply]
  have he := Matrix.det_permute σ A
  rw [hm, Matrix.det_one] at he
  intro hz
  rw [hz, mul_zero] at he
  exact one_ne_zero he

private theorem eq_rotate_iff {k : ℕ} (i j : Fin (k+1)) :
    i = finRotate (k+1) j ↔ i.val=j.val+1 ∨ (i.val=0 ∧ j.val=k) := by
  rcases j with ⟨j,hj⟩
  by_cases hr : j<k
  · rw [finRotate_of_lt hr, Fin.ext_iff]
    change i.val=j+1 ↔ i.val=j+1 ∨ (i.val=0 ∧ j=k)
    omega
  · have he : j=k := by omega
    subst j
    rw [finRotate_last', Fin.ext_iff]
    change i.val=0 ↔ i.val=k+1 ∨ (i.val=0 ∧ k=k)
    have := i.isLt
    omega

/-- A nonsingular principal matrix on the explicit progression of marked vertices. -/
theorem marked_minor_nonzero {L k b : ℕ}
    (hL : 0<L) (hk : 0<k) (hb : 0<b) (hbL : b≤L) :
    (Matrix.of (fun i j : Fin (k+1) =>
        if 0 < backwardDistance (k*L+b) (i.val*L) (j.val*L) ∧
            backwardDistance (k*L+b) (i.val*L) (j.val*L) ≤ L
        then (1:R) else 0)).det ≠ 0 := by
  apply permutation_minor_nonzero _ (finRotate (k+1))
  intro i j
  change (if _ then (1:R) else 0) = if _ then 1 else 0
  simp only [backward_edge hL hk hb hbL (Nat.le_of_lt_succ i.isLt) (Nat.le_of_lt_succ j.isLt),
      eq_rotate_iff]

end A401119.MersenneCycleMinor

namespace A401119.MersenneDetRoots
open Polynomial
variable {K : Type*} [Field K] [Fintype K]

/-- The monic determinant obtained from the Dickson matrix is forced by its
nonzero eigenvalue parameters once its degree is the size of the unit group. -/
theorem polynomial_on_units (p : K[X]) (hp : IsMonicOfDegree p (Fintype.card K - 1))
    (hzero : ∀ u : Kˣ, p.eval (u:K)=0) :
    p=X^(Fintype.card K-1)-1 := by
  classical
  have hp0 : 0 < Fintype.card K-1 := by
    have := Fintype.one_lt_card (α:=K)
    omega
  have htarget : IsMonicOfDegree ((X : K[X])^(Fintype.card K-1)-1) (Fintype.card K-1) :=
    (isMonicOfDegree_X_pow K _).sub (by simpa using hp0)
  apply sub_eq_zero.mp
  apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ (f:=fun u : Kˣ => (u:K)) Units.val_injective
  · intro u
    simp [hzero u,FiniteField.pow_card_sub_one_eq_one (u:K) u.ne_zero]
  · rw [Fintype.card_units]
    exact IsMonicOfDegree.natDegree_sub_lt hp0.ne' hp htarget

end A401119.MersenneDetRoots

namespace A401119.MersenneLinearColumns
open Matrix Finset
open scoped BigOperators Matrix
variable {K : Type*} [Field K] [CharP K 2]
variable {m : ℕ} [NeZero m]

def column (z : K) (j : Fin m) : K := z^(2^j.val)
def dickson (a : Fin m → K) : Matrix (Fin m) (Fin m) K :=
  Matrix.of fun i j => (a (j-i))^(2^i.val)
def linearized (a : Fin m → K) (z : K) : K := ∑ h, a h * column z h

omit [CharP K 2] [NeZero m] in
theorem frobenius_rotate (hc : ∀ z : K, z^(2^m)=z) (z : K) (h i : Fin m) :
    (column z h)^(2^i.val) = column z (h+i) := by
  unfold column
  rw [← pow_mul, ← pow_add, Fin.val_add_eq_ite]
  split_ifs with hw
  · have he : h.val+i.val = m+(h.val+i.val-m) := by omega
    conv_lhs => rw [he, pow_add, pow_mul, hc z]
  · rfl

theorem dickson_mul_column (hc : ∀ z : K, z^(2^m)=z) (a : Fin m → K) (z : K) :
    dickson a *ᵥ column z = column (linearized a z) := by
  funext i
  change (∑ j : Fin m, (a (j-i))^(2^i.val)*column z j) =
      (∑ h : Fin m, a h * column z h)^(2^i.val)
  rw [sum_pow_char_pow 2 i.val]
  symm
  apply Fintype.sum_equiv (Equiv.addRight i)
  intro h
  change (a h * column z h)^(2^i.val) =
    (a (h+i-i))^(2^i.val)*column z (h+i)
  rw [add_sub_cancel_right, mul_pow, frobenius_rotate hc]

theorem slope_root (hc : ∀ z : K, z^(2^m)=z) (a : Fin m → K) (z y : K) (hz : z≠0)
    (hy : linearized a z=y*z) :
    (dickson a + diagonal (column y)).det = 0 := by
  classical
  apply Matrix.det_eq_zero_of_mulVec_eq_zero_of_mem_nonZeroDivisors (v:=column z)
      (i:=(0:Fin m)) _ (mem_nonZeroDivisors_iff_ne_zero.mpr (pow_ne_zero _ hz))
  rw [Matrix.add_mulVec, dickson_mul_column hc, hy]
  funext i
  change column (y*z) i+(diagonal (column y)*ᵥcolumn z) i=0
  rw [Matrix.mulVec_diagonal]
  simp only [column, mul_pow, CharTwo.add_self_eq_zero]

end A401119.MersenneLinearColumns

namespace A401119.MersenneDetDegree
open A401119.MersennePrincipalMinors Polynomial Finset Matrix
variable {K : Type*} [Field K] {m : ℕ}

noncomputable def charPoly (A : Matrix (Fin m) (Fin m) K) : K[X] :=
  (A.map (Polynomial.C : K →+* K[X])+diagonal (fun i : Fin m => (X : K[X])^(2^i.val))).det

theorem mask_empty (m : ℕ) : mask (∅ : Finset (Fin m))=2^m-1 := by
  have h (n : ℕ) : (∑ j ∈ range n, 2^j)+1=2^n := by
    induction n with
    | zero => simp
    | succ n ih => rw [sum_range_succ, pow_succ]; omega
  simp only [mask, compl_empty, Fin.sum_univ_eq_sum_range]
  have := h m
  omega

theorem mask_le (s : Finset (Fin m)) : mask s≤2^m-1 := by
  rw [← mask_empty]
  unfold mask
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · simp
  · intros; exact Nat.zero_le _

theorem mask_univ (m : ℕ) : mask (univ : Finset (Fin m))=0 := by simp [mask]

theorem poly_monic (A : Matrix (Fin m) (Fin m) K) : IsMonicOfDegree (charPoly A) (2^m-1) := by
  classical
  rw [isMonicOfDegree_iff]
  constructor
  · rw [natDegree_le_iff_coeff_eq_zero]
    intro j hj
    unfold charPoly
    rw [det_add_diagonal,Polynomial.finsetSum_coeff]
    apply Finset.sum_eq_zero
    intro s _
    rw [Finset.prod_pow_eq_pow_sum, mul_comm]
    change (_ * X^(mask s)).coeff j = 0
    rw [coeff_mul_X_pow']
    split_ifs with hc
    · have he : j-mask s ≠ 0 := by have := mask_le s; omega
      have hdet :
          ((A.map (Polynomial.C : K →+* K[X])).submatrix (Subtype.val : s → Fin m)
            (Subtype.val : s → Fin m)).det =
          Polynomial.C ((A.submatrix (Subtype.val : s → Fin m)
            (Subtype.val : s → Fin m)).det) := (RingHom.map_det Polynomial.C _).symm
      rw [hdet, coeff_C, if_neg he]
    · rfl
  · rw [← mask_empty m]
    exact (binary_coefficient A ∅).trans Matrix.det_isEmpty

theorem eval_charPoly (A : Matrix (Fin m) (Fin m) K) (y : K) :
    (charPoly A).eval y=(A+diagonal (fun i : Fin m => y^(2^i.val))).det := by
  classical
  change (evalRingHom y) _ = _
  unfold charPoly
  rw [RingHom.map_det]
  congr 1
  ext i j
  by_cases he : i=j <;> simp [Matrix.add_apply, Matrix.map_apply, Matrix.diagonal_apply, he]

theorem proper_minor_vanishes (A : Matrix (Fin m) (Fin m) K)
    (hp : charPoly A=X^(2^m-1)-1) (s : Finset (Fin m)) (hs : s≠∅) (hu : s≠univ) :
    (A.submatrix (Subtype.val : s → Fin m) (Subtype.val : s → Fin m)).det=0 := by
  have hmax := (mask_injective m).ne hs
  rw [mask_empty] at hmax
  have hmin := (mask_injective m).ne hu
  rw [mask_univ] at hmin
  have h : (charPoly A).coeff (mask s) = _ := binary_coefficient A s
  rw [← h, hp, coeff_sub, coeff_X_pow, coeff_one]
  simp [hmin, hmax]

end A401119.MersenneDetDegree

namespace A401119.MersenneSlopeImage
open Finset
variable {K : Type*} [Field K] [Fintype K] [DecidableEq K]
variable {m : ℕ} [NeZero m]
def slope (a : Fin m → K) (u : Kˣ) : K := ∑ i, a i*(u:K)^(2^i.val-1)

omit [Fintype K] [DecidableEq K] [NeZero m] in
theorem slope_times_tag (a : Fin m → K) (u : Kˣ) :
    slope a u*(u:K)=∑ i, a i*(u:K)^(2^i.val) := by
  unfold slope
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [mul_assoc, ← pow_succ, Nat.sub_add_cancel (Nat.one_le_two_pow)]

theorem slope_sum_zero (hc : Fintype.card K=2^m) (a : Fin m → K) (ha : a 0=0) :
    (∑ u : Kˣ, slope a u) = 0 := by
  classical
  unfold slope
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro i _
  rw [← Finset.mul_sum]
  by_cases h : i=0
  · simp [h,ha]
  · have hv : i.val≠0 := by intro hv; apply h; exact Fin.ext (by simpa using hv)
    have hpos := Nat.one_lt_two_pow hv
    have hlt : 2^i.val < 2^m := Nat.pow_lt_pow_right (by decide) i.isLt
    rw [FiniteField.sum_pow_units, if_neg, mul_zero]
    intro hd
    have := Nat.le_of_dvd (by omega : 0<2^i.val-1) hd
    omega

theorem slope_hits_units (hc : Fintype.card K=2^m) (hq : 2<Fintype.card K)
    (a : Fin m → K) (ha : a 0=0) (h : Function.Injective (slope a)) (y : Kˣ) :
    ∃ u : Kˣ, slope a u=(y:K) := by
  classical
  have hn (u : Kˣ) : slope a u ≠ 0 := by
    have hh := A401119.MersenneSlopes.omitted_value hq _ h u
    rwa [slope_sum_zero hc a ha, neg_zero] at hh
  let f (u : Kˣ) := Units.mk0 (slope a u) (hn u)
  have hi : Function.Injective f := by
    intro u v hh
    exact h (congrArg Units.val hh)
  obtain ⟨u, hu⟩ := (Finite.injective_iff_surjective.mp hi) y
  exact ⟨u,congrArg Units.val hu⟩

end A401119.MersenneSlopeImage

namespace A401119.MersenneTail
open Finset A401119.MersenneSlopeImage
variable {K : Type*} [Field K] [Fintype K] [DecidableEq K] [CharP K 2] {m : ℕ} [NeZero m]

def tail (r : ℕ) (i : Fin m) : K := if r ≤ i.val then 1 else 0

theorem reduce_long (hc : Fintype.card K=2^m) {r : ℕ} (hr : r≤m) (u : Kˣ) :
    A401119.MersenneSlopes.slope (m+r) u = slope (tail (K:=K) (m:=m) r) u := by
  let f (j : ℕ) := (u:K)^(2^j-1)
  have hf (j : ℕ) : f (m+j)=f j := by
    apply mul_right_cancel₀ u.ne_zero
    dsimp [f]
    simp only [← pow_succ, Nat.sub_add_cancel Nat.one_le_two_pow]
    rw [pow_add, pow_mul, ← hc, FiniteField.pow_card]
  have hs : (∑ j ∈ range m, (if j<r then f j else 0))=∑ j ∈ range r,f j := by
    calc _ = ∑ j ∈ range r, (if j<r then f j else 0) := by
           symm
           apply Finset.sum_subset (Finset.range_mono hr)
           intro i _ hn
           simp only [mem_range] at hn
           exact if_neg hn
         _ = _ := by apply Finset.sum_congr rfl; intro j hj; simp [mem_range.mp hj]
  have htot : (∑ j ∈ range m, f j) =
      (∑ j ∈ range m, (if r≤j then f j else 0))+(∑ j ∈ range r, f j) := by
    rw [← hs, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    by_cases h : r≤j
    · simp [h, Nat.not_lt_of_ge h]
    · simp [h,Nat.lt_of_not_ge h]
  unfold A401119.MersenneSlopes.slope
  change (∑ j ∈ range (m+r), f j)=_
  rw [Finset.sum_range_add,htot]
  simp_rw [hf]
  rw [add_assoc,CharTwo.add_self_eq_zero,add_zero]
  unfold slope tail
  simp only [ite_mul, one_mul, zero_mul]
  exact (Fin.sum_univ_eq_sum_range (fun j => if r≤j then f j else 0) m).symm

end A401119.MersenneTail

namespace A401119.MersenneInjectiveMinors
open Matrix Finset Polynomial A401119.MersenneDetDegree A401119.MersenneDetRoots
  A401119.MersenneLinearColumns A401119.MersenneSlopeImage
variable {K : Type*} [Field K] [Fintype K] [DecidableEq K] [CharP K 2]
variable {m : ℕ} [NeZero m]

/-- An injective linearized slope with zero X coefficient forces every proper
nonempty principal minor of its Dickson matrix to vanish. -/
theorem minor_of_injective (hc : Fintype.card K=2^m) (hq : 2<Fintype.card K)
    (a : Fin m → K) (h0 : a 0=0) (hi : Function.Injective (slope a)) (s : Finset (Fin m))
    (hs : s≠∅) (hu : s≠univ) :
    ((dickson a).submatrix (Subtype.val : s → Fin m) (Subtype.val : s → Fin m)).det=0 := by
  apply proper_minor_vanishes _ _ _ hs hu
  rw [← hc]
  apply polynomial_on_units
  · rw [hc]; exact poly_monic _
  · intro y
    obtain ⟨u, hu⟩ := slope_hits_units hc hq a h0 hi y
    rw [eval_charPoly]
    apply slope_root (fun z => by rw [← hc, FiniteField.pow_card]) _ (u:K) _ u.ne_zero
    rw [← hu]
    exact (slope_times_tag a u).symm

end A401119.MersenneInjectiveMinors

namespace A401119.MersenneMarkedSubmatrix
open Matrix Finset A401119.MersenneIntervalCycle A401119.MersenneLinearColumns A401119.MersenneTail
variable {K : Type*} [Field K] {m : ℕ} [NeZero m]

theorem entry {r : ℕ} (hr : 0 < r) (hrm : r < m) (i j : Fin m) :
    dickson (tail (K:=K) r) i j =
    if 0 < backwardDistance m i.val j.val ∧ backwardDistance m i.val j.val ≤ m-r
    then (1:K) else 0 := by
  have hi := i.isLt
  have hj := j.isLt
  change (if r ≤ (j-i).val then (1:K) else 0)^(2^i.val) = _
  rw [Fin.val_sub]
  by_cases h : j.val ≤ i.val
  · simp only [backwardDistance, if_pos h]
    by_cases he : j.val=i.val
    · rw [he, Nat.sub_self]
      have hh : m-i.val+i.val=m := by omega
      simp [hh,hr.not_ge]
    · have hmod : (m-i.val+j.val)%m=m-i.val+j.val := Nat.mod_eq_of_lt (by omega)
      rw [hmod]
      by_cases ht : r ≤ m-i.val+j.val
      · rw [if_pos ht, if_pos (by omega), one_pow]
      · rw [if_neg ht, if_neg (by omega), zero_pow (by positivity)]
  · simp only [backwardDistance, if_neg h]
    have hh : m-i.val+j.val=(j.val-i.val)+m := by omega
    rw [hh, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : j.val-i.val < m)]
    by_cases ht : r ≤ j.val-i.val
    · rw [if_pos ht, if_pos (by omega), one_pow]
    · rw [if_neg ht, if_neg (by omega), zero_pow (by positivity)]

theorem has_proper_minor {r : ℕ} (hr : 0 < r) (hrm : r+2 ≤ m) :
    ∃ s : Finset (Fin m), s≠∅ ∧ s≠univ ∧
      ((dickson (tail (K:=K) r)).submatrix (Subtype.val : s → Fin m) (Subtype.val : s → Fin m)).det≠0 := by
  let L := m-r
  have hL : 2 ≤ L := by dsimp [L]; omega
  have hLm : L < m := by dsimp [L]; omega
  obtain ⟨k,b,hk,hb,hbL,hm⟩ := circle_decomposition (by omega : 0 < L) hLm
  let f : Fin (k+1) ↪ Fin m := {
    toFun := fun i => ⟨i.val*L, by
      have := Nat.mul_le_mul_right L (Nat.le_of_lt_succ i.isLt)
      omega⟩
    inj' := by
      intro i j h
      apply Fin.ext
      have he := congrArg Fin.val h
      exact Nat.eq_of_mul_eq_mul_right (by omega : 0 < L) he }
  let s := (Finset.univ : Finset (Fin (k+1))).map f
  let e : Fin (k+1) ≃ s := Equiv.ofBijective (fun i => ⟨f i,Finset.mem_map.mpr ⟨i, mem_univ i,rfl⟩⟩)
    ⟨fun _ _ h => f.injective (congrArg Subtype.val h), by
     intro x
     obtain ⟨i,_,hi⟩ := Finset.mem_map.mp x.2
     exact ⟨i,Subtype.ext hi⟩⟩
  refine ⟨s, ?_, ?_, ?_⟩
  · have hh : f 0∈s := Finset.mem_map.mpr ⟨0,mem_univ _,rfl⟩
    intro hs; simpa [hs] using hh
  · obtain ⟨hm1,hs1⟩ := skips_one hL hk hb
    let v : Fin m := ⟨1,by omega⟩
    intro h
    have hh : v∈s := by rw [h]; exact mem_univ _
    obtain ⟨i, _, hi⟩ := Finset.mem_map.mp hh
    exact hs1 i.val (congrArg Fin.val hi)
  · rw [← Matrix.det_submatrix_equiv_self e]
    have hmat :
       (((dickson (tail (K:=K) r)).submatrix (Subtype.val : s → Fin m) (Subtype.val : s → Fin m)).submatrix e e) =
       Matrix.of (fun i j : Fin (k+1) =>
         if 0 < backwardDistance (k*L+b) (i.val*L) (j.val*L) ∧
            backwardDistance (k*L+b) (i.val*L) (j.val*L) ≤ L then (1:K) else 0) := by
       ext i j
       change dickson (tail (K:=K) r) (f i) (f j)=_
       rw [entry hr (by omega)]
       change (if 0 < backwardDistance m (i.val*L) (j.val*L) ∧
         backwardDistance m (i.val*L) (j.val*L) ≤ L then (1:K) else 0)=_
       simp only [hm,Matrix.of_apply]
    rw [hmat]
    exact A401119.MersenneCycleMinor.marked_minor_nonzero (by omega) hk hb hbL

end A401119.MersenneMarkedSubmatrix

namespace A401119.MersenneLongRun
open Matrix Finset Polynomial A401119.MersenneInjectiveMinors
  A401119.MersenneLinearColumns A401119.MersenneMarkedSubmatrix A401119.MersenneTail
  A401119.MersenneSlopeImage
variable {K : Type*} [Field K] [Fintype K] [DecidableEq K] [CharP K 2]
variable {m : ℕ} [NeZero m]

/-- For m<k≤2m−2 the partial-trace slope has two distinct nonzero half-field
inputs with the same value. -/
theorem long_run_has_collision (hc : Fintype.card K=2^m) (hq : 2<Fintype.card K)
    {r : ℕ} (hr : 0<r) (hrm : r+2≤m) :
    ¬ Function.Injective (A401119.MersenneSlopes.slope (K:=K) (m+r)) := by
  intro h
  have hi : Function.Injective (slope (tail (K:=K) (m:=m) r)) := by
    intro x y hh
    apply h
    simpa only [reduce_long hc (by omega : r≤m)] using hh
  have hz : tail (K:=K) (m:=m) r 0=0 := by simp [tail,hr.not_ge]
  obtain ⟨s,hs,hu,hn⟩ := has_proper_minor (K:=K) hr hrm
  exact hn (minor_of_injective hc hq _ hz hi s hs hu)

end A401119.MersenneLongRun

namespace A401119.MersenneShortAll
open Matrix Finset A401119.MersenneLinearColumns A401119.MersenneIntervalCycle
  A401119.MersenneTail A401119.MersenneMarkedSubmatrix A401119.MersenneSlopeImage
  A401119.MersenneInjectiveMinors
variable {K : Type*} [Field K] [DecidableEq K] [Fintype K] [CharP K 2]
variable {m : ℕ} [NeZero m]

def head (k : ℕ) (i : Fin m) : K := if 0 < i.val ∧ i.val < k then 1 else 0

theorem short_eq (k : ℕ) (hk : 0 < k) (hkm : k ≤ m) (u : Kˣ) :
    A401119.MersenneSlopes.slope k u = 1+slope (head (K:=K) (m:=m) k) u := by
  let f (j : ℕ) := (u:K)^(2^j-1)
  let g (j : ℕ) := if 0 < j ∧ j < k then f j else 0
  have hsupport : (∑ i ∈ range m,g i)=∑ i ∈ range k,g i := by
    symm
    apply Finset.sum_subset (Finset.range_mono hkm)
    intro i _ h
    simp only [Finset.mem_range] at h
    simp [g,h]
  have hzero : (∑ i ∈ range k, if i=0 then (1:K) else 0)=1 := by simp [hk]
  have hsplit : (∑ i ∈ range k,f i)=1+∑ i ∈ range k,g i := by
    rw [← hzero,← sum_add_distrib]
    apply sum_congr rfl
    intro i hi
    by_cases h : i=0
    · simp [h,g,f]
    · simp [g,h,Nat.pos_of_ne_zero h,mem_range.mp hi]
  change (∑ i ∈ range k, f i)=_
  rw [hsplit,← hsupport]
  congr 1
  unfold slope head
  simp only [ite_mul,one_mul,zero_mul]
  exact (Fin.sum_univ_eq_sum_range g m).symm

theorem transpose_head {k : ℕ} (hk : 3 ≤ k) (hkm : k ≤ m) :
    (dickson (head (K:=K) (m:=m) k))ᵀ=dickson (tail (K:=K) (m- (k-1))) := by
  ext i j
  rw [entry (by omega : 0 < m-(k-1)) (by omega : m-(k-1) < m)]
  have hd : backwardDistance m i.val j.val=(i-j).val := by
    rw [distance_eq_mod i.isLt j.isLt, Fin.val_sub]
    congr 1
    have := j.isLt
    omega
  rw [hd]
  change (if 0 < (i-j).val ∧ (i-j).val < k then (1:K) else 0)^(2^j.val) = _
  by_cases h : 0 < (i-j).val ∧ (i-j).val < k
  · rw [if_pos h,if_pos (by omega),one_pow]
  · rw [if_neg h,if_neg (by omega),zero_pow (by positivity)]

theorem short_has_collision (hc : Fintype.card K=2^m) (hq : 2 < Fintype.card K)
    {k : ℕ} (hk : 3 ≤ k) (hkm : k ≤ m) :
    ¬ Function.Injective (A401119.MersenneSlopes.slope (K:=K) k) := by
  intro h
  have hi : Function.Injective (slope (head (K:=K) (m:=m) k)) := by
    intro x y hh
    apply h
    simpa only [short_eq k (by omega) hkm, hh]
  have hz : head (K:=K) (m:=m) k 0=0 := by simp [head]
  let r := m-(k-1)
  have hr : 0 < r := by dsimp [r]; omega
  have hrm : r+2 ≤ m := by dsimp [r]; omega
  obtain ⟨s,hs,hu,hn⟩ := has_proper_minor (K:=K) hr hrm
  apply hn
  have he : dickson (tail (K:=K) (m:=m) r) = (dickson (head (K:=K) k))ᵀ :=
    (transpose_head hk hkm).symm
  rw [he]
  change (((dickson (head (K:=K) (m:=m) k)).submatrix (Subtype.val : s → Fin m)
    (Subtype.val : s → Fin m))ᵀ).det=0
  rw [Matrix.det_transpose]
  exact minor_of_injective hc hq _ hz hi s hs hu

end A401119.MersenneShortAll

namespace A401119.MersenneAllRuns
variable {K : Type*} [Field K] [Fintype K] [DecidableEq K] [CharP K 2]

/-- Every contiguous binary run of 3 through 2m−2 ones has colliding slopes on
two different nonzero tags in the half-field of order 2^m. -/
theorem slope_collision {k m : ℕ} (hc : Fintype.card K=2^m) (hk : 3≤k) (hkm : k+2≤2*m) :
    ∃ u v : Kˣ, u≠v ∧ A401119.MersenneSlopes.slope k u=A401119.MersenneSlopes.slope k v := by
  have hm : 0<m := by omega
  letI : NeZero m := ⟨hm.ne'⟩
  have hq : 2<Fintype.card K := by
    rw [hc]
    have h : 2^1 < 2^m := Nat.pow_lt_pow_right (by decide) (by omega)
    simpa using h
  have hn : ¬ Function.Injective (A401119.MersenneSlopes.slope (K:=K) k) := by
    by_cases h : k≤m
    · exact A401119.MersenneShortAll.short_has_collision hc hq hk h
    · obtain ⟨r,hr⟩ := Nat.exists_eq_add_of_le (by omega : m≤k)
      rw [hr]
      exact A401119.MersenneLongRun.long_run_has_collision hc hq (by omega) (by omega)
  by_contra he
  apply hn
  intro u v huv
  by_contra hne
  exact he ⟨u,v,hne,huv⟩

end A401119.MersenneAllRuns

namespace A401119.FoldedMersenne
open Lean.Grind
variable {K : Type} [Lean.Grind.Field K] [Lean.Grind.IsCharP K 2]

def tag (x : K) : K := x^2+x

def partialTrace (z : K) : Nat → K
  | 0 => 0
  | k+1 => (partialTrace z k)^2+z

def derivative (k : Nat) (x : K) : K := (x+1)^(2^k-1)+x^(2^k-1)

theorem partialTrace_add (u v : K) (k : Nat) :
    partialTrace (u+v) k = partialTrace u k+partialTrace v k := by
  induction k with
  | zero => simp [partialTrace]; grind
  | succ k ih => simp only [partialTrace, ih]; grind

theorem partialTrace_tag (x : K) (k : Nat) :
    partialTrace (tag x) k = x^(2^k)+x := by
  induction k with
  | zero => simp [partialTrace, Lean.Grind.Semiring.pow_one]; grind
  | succ k ih => rw [partialTrace, ih, Nat.pow_succ, Nat.mul_two, Lean.Grind.Semiring.pow_add]; unfold tag; grind

private theorem frobenius_add_one (x : K) (k : Nat) : (x+1)^(2^k)=x^(2^k)+1 := by
  induction k with
  | zero => simp [Lean.Grind.Semiring.pow_one]
  | succ k ih => rw [Nat.pow_succ, Nat.mul_two, Lean.Grind.Semiring.pow_add, Lean.Grind.Semiring.pow_add, ih]; grind

omit [Lean.Grind.IsCharP K 2] in
private theorem previous_power (k : Nat) (z : K) : z^(2^k-1)*z = z^(2^k) := by
  rw [← Lean.Grind.Semiring.pow_succ]
  have hp := Nat.two_pow_pos k
  congr 1
  omega

theorem folded_identity (k : Nat) (x : K) :
    tag x * derivative k x = partialTrace (tag x) k := by
  have h1 := previous_power k (x+1)
  have hx := previous_power k x
  have hs := frobenius_add_one x k
  have ex1 := congrArg (fun v : K => x*v) h1
  have ex2 := congrArg (fun v : K => (x+1)*v) hx
  rw [partialTrace_tag]
  unfold tag derivative
  grind

theorem third_input (k : Nat) (x y b : K)
    (hx : derivative k x=b) (hy : derivative k y=b)
    (hxy : tag (x+y) ≠ 0) : derivative k (x+y)=b := by
  have h₁ := folded_identity k x
  have h₂ := folded_identity k y
  have h₃ := folded_identity k (x+y)
  have hs : tag (x+y)=tag x+tag y := by unfold tag; grind
  rw [hs,partialTrace_add] at h₃
  rw [hx] at h₁
  rw [hy] at h₂
  have hprod : tag (x+y)*(derivative k (x+y)-b)=0 := by rw [hs]; grind
  rcases Lean.Grind.Field.of_mul_eq_zero hprod with h | h
  · exact False.elim (hxy h)
  · grind

end A401119.FoldedMersenne

namespace A401119.FoldedMersenne
open Lean.Grind
variable {K : Type} [Lean.Grind.Field K] [Lean.Grind.IsCharP K 2]

private theorem tag_shift (x : K) : tag (x+1)=tag x := by unfold tag; grind
private theorem tag_sum (x y : K) : tag (x+y)=tag x+tag y := by unfold tag; grind

private theorem derivative_shift (t : Nat) (x : K) :
    derivative t (x+1)=derivative t x := by
  have e : x+1+1=x := by grind
  simp only [derivative,e]
  grind

private theorem tagged_value (t : Nat) (x b : K) (hn : tag x ≠ 0)
    (he : partialTrace (tag x) t = b * tag x) : derivative t x=b := by
  have e := folded_identity t x
  have h : tag x * (derivative t x-b)=0 := by grind
  rcases Lean.Grind.Field.of_mul_eq_zero h with bad | z
  · exact False.elim (hn bad)
  · grind

/-- Any two distinct nonzero liftable tags of equal trace slope give six
distinct original field inputs, all with a common direction-one output. -/
theorem six_from_slopes (t : Nat) (u v b : K) (hu : u ≠ 0) (hv : v ≠ 0) (hd : u ≠ v)
    (eu : partialTrace u t=b*u) (ev : partialTrace v t=b*v)
    (lu : ∃ x, tag x=u) (lv : ∃ y, tag y=v) :
    ∃ pts : List K, pts.length=6 ∧ pts.Nodup ∧ ∀ x∈pts, derivative t x=b := by
  obtain ⟨x,hx⟩ := lu
  obtain ⟨y,hy⟩ := lv
  have hxy : tag (x+y) = u+v := by rw [tag_sum,hx,hy]
  have h1 : derivative t x=b := tagged_value t x b (by rw [hx]; exact hu) (by simpa only [hx] using eu)
  have h2 : derivative t y=b := tagged_value t y b (by rw [hy]; exact hv) (by simpa only [hy] using ev)
  have h3 : derivative t (x+y)=b := third_input t x y b h1 h2 (by rw [hxy]; grind)
  have hx' : tag (x+1)=u := (tag_shift x).trans hx
  have hy' : tag (y+1)=v := (tag_shift y).trans hy
  have hxy' : tag (x+y+1)=u+v := (tag_shift (x+y)).trans hxy
  refine ⟨[x,x+1,y,y+1,x+y,x+y+1],rfl,?_,?_⟩
  · simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil,or_false,_root_.not_or,and_true]
    repeat' apply And.intro
    all_goals grind
  · intro a ha
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
    rcases ha with rfl|rfl|rfl|rfl|rfl|rfl
    · exact h1
    · exact (derivative_shift t x).trans h1
    · exact h2
    · exact (derivative_shift t y).trans h2
    · exact h3
    · exact (derivative_shift t (x+y)).trans h3

theorem indexed_six_from_slopes (t : Nat) (u v b : K) (hu : u ≠ 0) (hv : v ≠ 0) (hd : u ≠ v)
    (eu : partialTrace u t=b*u) (ev : partialTrace v t=b*v)
    (lu : ∃ x, tag x=u) (lv : ∃ y, tag y=v) :
    ∃ f : Fin 6 → K, Function.Injective f ∧ ∀ i, derivative t (f i)=b := by
  obtain ⟨pts,hlen,hnod,hval⟩ := six_from_slopes t u v b hu hv hd eu ev lu lv
  have bound (i : Fin 6) : i.val < pts.length := by rw [hlen]; exact i.isLt
  refine ⟨fun i => pts[i.val]'(bound i), ?_, ?_⟩
  · intro i j eq
    exact Fin.ext ((List.getElem_inj hnod).mp eq)
  · intro i
    exact hval _ (List.getElem_mem (by exact bound i))

end A401119.FoldedMersenne

namespace MathFleet.W23.A401119

section
variable {K : Type*} [Field K]

def differenceFiber (d : ℕ) (a b : K) : Set K :=
  {x : K | (x + a) ^ d + x ^ d = b}

theorem difference_scale (d : ℕ) (a x : K) :
    (a * x + a) ^ d + (a * x) ^ d =
      a ^ d * ((x + 1) ^ d + x ^ d) := by
  rw [show a * x + a = a * (x + 1) by ring]
  rw [mul_pow, mul_pow, mul_add]

def fiberScalingEquiv (d : ℕ) (a b : K) (ha : a ≠ 0) :
    differenceFiber d (1 : K) b ≃ differenceFiber d a (a ^ d * b) where
  toFun x := by
    refine ⟨a * (x : K), ?_⟩
    change (a * (x : K) + a) ^ d + (a * (x : K)) ^ d = a ^ d * b
    rw [difference_scale]
    exact congrArg (fun z : K => a ^ d * z) x.property
  invFun y := by
    refine ⟨a⁻¹ * (y : K), ?_⟩
    change (a⁻¹ * (y : K) + 1) ^ d + (a⁻¹ * (y : K)) ^ d = b
    have hs := difference_scale d a (a⁻¹ * (y : K))
    have hc : a * (a⁻¹ * (y : K)) = (y : K) := by
      simp [ha]
    rw [hc] at hs
    have hy : ((y : K) + a) ^ d + (y : K) ^ d = a ^ d * b := y.property
    exact mul_left_cancel₀ (pow_ne_zero d ha) (hs.symm.trans hy)
  left_inv := by
    intro x
    apply Subtype.ext
    change a⁻¹ * (a * (x : K)) = (x : K)
    simp [ha]
  right_inv := by
    intro y
    apply Subtype.ext
    change a * (a⁻¹ * (y : K)) = (y : K)
    simp [ha]

theorem ncard_differenceFiber_scale (d : ℕ) (a b : K) (ha : a ≠ 0) :
    (differenceFiber d a (a ^ d * b)).ncard =
      (differenceFiber d (1 : K) b).ncard := by
  exact (Set.ncard_congr' (fiberScalingEquiv d a b ha)).symm

theorem ncard_differenceFiber_normalize (d : ℕ) (a b : K) (ha : a ≠ 0) :
    (differenceFiber d a b).ncard =
      (differenceFiber d (1 : K) ((a ^ d)⁻¹ * b)).ncard := by
  have h := ncard_differenceFiber_scale d a ((a ^ d)⁻¹ * b) ha
  have hc : a ^ d * ((a ^ d)⁻¹ * b) = b := by
    simp [pow_ne_zero d ha]
  rw [hc] at h
  exact h

theorem diffUnif_eq_normalized (n d : ℕ) :
    OMA.S_oeis_a401119.diffUnif n d =
      sSup {m : ℕ | ∃ b : GaloisField 2 n,
        m = Set.ncard {x : GaloisField 2 n | (x + 1) ^ d + x ^ d = b}} := by
  unfold OMA.S_oeis_a401119.diffUnif
  apply congrArg sSup
  ext m
  constructor
  · rintro ⟨a, ha, b, rfl⟩
    exact ⟨(a ^ d)⁻¹ * b, ncard_differenceFiber_normalize d a b ha⟩
  · rintro ⟨b, rfl⟩
    exact ⟨1, one_ne_zero, b, rfl⟩

theorem diffUnif_le_card (n d : ℕ) :
    OMA.S_oeis_a401119.diffUnif n d ≤ Nat.card (GaloisField 2 n) := by
  unfold OMA.S_oeis_a401119.diffUnif
  refine csSup_le ?_ ?_
  · exact ⟨Set.ncard {x : GaloisField 2 n | (x + 1) ^ d + x ^ d = 0},
      1, one_ne_zero, 0, rfl⟩
  · rintro m ⟨a, ha, b, rfl⟩
    exact Set.ncard_le_card _

theorem diffUnif_le_pow (n d : ℕ) (hn : n ≠ 0) :
    OMA.S_oeis_a401119.diffUnif n d ≤ 2 ^ n := by
  rw [← GaloisField.card 2 n hn]
  exact diffUnif_le_card n d

variable [CharP K 2]

theorem difference_frobenius (d k : ℕ) (a x : K) :
    (x + a) ^ (2 ^ k * d) + x ^ (2 ^ k * d) =
      iterateFrobenius K 2 k ((x + a) ^ d + x ^ d) := by
  rw [map_add]
  simp only [iterateFrobenius_def, ← pow_mul, Nat.mul_comm d]

theorem differenceFiber_frobenius (d k : ℕ) (a b : K) :
    differenceFiber (2 ^ k * d) a (iterateFrobenius K 2 k b) =
      differenceFiber d a b := by
  ext x
  change (x + a) ^ (2 ^ k * d) + x ^ (2 ^ k * d) =
      iterateFrobenius K 2 k b ↔ (x + a) ^ d + x ^ d = b
  rw [difference_frobenius]
  exact (iterateFrobenius K 2 k).injective.eq_iff

theorem diffUnif_frobenius (n d k : ℕ) :
    OMA.S_oeis_a401119.diffUnif n (2 ^ k * d) =
      OMA.S_oeis_a401119.diffUnif n d := by
  have hsurj : Function.Surjective (iterateFrobenius (GaloisField 2 n) 2 k) :=
    Finite.injective_iff_surjective.mp
      (iterateFrobenius (GaloisField 2 n) 2 k).injective
  unfold OMA.S_oeis_a401119.diffUnif
  apply congrArg sSup
  ext m
  constructor
  · rintro ⟨a, ha, b, rfl⟩
    obtain ⟨c, rfl⟩ := hsurj b
    exact ⟨a, ha, c, congrArg Set.ncard (differenceFiber_frobenius d k a c)⟩
  · rintro ⟨a, ha, b, rfl⟩
    exact ⟨a, ha, iterateFrobenius (GaloisField 2 n) 2 k b,
      (congrArg Set.ncard (differenceFiber_frobenius d k a b)).symm⟩

theorem diffUnif_congr (n d e : ℕ)
    (h : ∀ x : GaloisField 2 n, x ^ d = x ^ e) :
    OMA.S_oeis_a401119.diffUnif n d = OMA.S_oeis_a401119.diffUnif n e := by
  unfold OMA.S_oeis_a401119.diffUnif
  simp_rw [h]

theorem galoisField_pow_mod (n d : ℕ) (hn : n ≠ 0) (hd : d ≠ 0)
    (hr : d % (2 ^ n - 1) ≠ 0) (x : GaloisField 2 n) :
    x ^ d = x ^ (d % (2 ^ n - 1)) := by
  classical
  let : Fintype (GaloisField 2 n) := Fintype.ofFinite (GaloisField 2 n)
  by_cases hx : x = 0
  · simp [hx, hd, hr]
  have hp : x ^ (2 ^ n - 1) = 1 := by
    simpa only [← Nat.card_eq_fintype_card, GaloisField.card 2 n hn] using
      (FiniteField.pow_card_sub_one_eq_one x hx)
  calc
    x ^ d = x ^ (d % (2 ^ n - 1) + (2 ^ n - 1) * (d / (2 ^ n - 1))) :=
      congrArg (fun e : ℕ => x ^ e) (Nat.mod_add_div d (2 ^ n - 1)).symm
    _ = x ^ (d % (2 ^ n - 1)) := by
      rw [pow_add, pow_mul, hp, one_pow, mul_one]

theorem diffUnif_mod (n d : ℕ) (hn : n ≠ 0) (hd : d ≠ 0)
    (hr : d % (2 ^ n - 1) ≠ 0) :
    OMA.S_oeis_a401119.diffUnif n d =
      OMA.S_oeis_a401119.diffUnif n (d % (2 ^ n - 1)) := by
  exact diffUnif_congr n d (d % (2 ^ n - 1)) (galoisField_pow_mod n d hn hd hr)

theorem diffUnif_shift_mod (n d k : ℕ) (hn : n ≠ 0) (hd : d ≠ 0)
    (hr : (2 ^ k * d) % (2 ^ n - 1) ≠ 0) :
    OMA.S_oeis_a401119.diffUnif n ((2 ^ k * d) % (2 ^ n - 1)) =
      OMA.S_oeis_a401119.diffUnif n d := by
  calc
    OMA.S_oeis_a401119.diffUnif n ((2 ^ k * d) % (2 ^ n - 1)) =
        OMA.S_oeis_a401119.diffUnif n (2 ^ k * d) :=
      (diffUnif_mod n (2 ^ k * d) hn
        (Nat.mul_ne_zero (pow_ne_zero k (by decide)) hd) hr).symm
    _ = OMA.S_oeis_a401119.diffUnif n d := diffUnif_frobenius n d k


def inversePowerFiberEquiv (d e : ℕ)
    (hinv : ∀ x : K, (x ^ d) ^ e = x)
    (hrev : ∀ x : K, (x ^ e) ^ d = x) (a b : K) :
    differenceFiber d a b ≃ differenceFiber e b a where
  toFun x := by
    refine ⟨(x : K) ^ d, ?_⟩
    change ((x : K) ^ d + b) ^ e + ((x : K) ^ d) ^ e = a
    have hs : (x : K) ^ d + b = ((x : K) + a) ^ d :=
      (add_comm _ _).trans (CharTwo.add_eq_iff_eq_add.mp x.property).symm
    rw [hs, hinv, hinv]
    rw [add_right_comm, CharTwo.add_self_eq_zero, zero_add]
  invFun y := by
    refine ⟨(y : K) ^ e, ?_⟩
    change ((y : K) ^ e + a) ^ d + ((y : K) ^ e) ^ d = b
    have hs : (y : K) ^ e + a = ((y : K) + b) ^ e :=
      (add_comm _ _).trans (CharTwo.add_eq_iff_eq_add.mp y.property).symm
    rw [hs, hrev, hrev]
    rw [add_right_comm, CharTwo.add_self_eq_zero, zero_add]
  left_inv := by
    intro x
    apply Subtype.ext
    exact hinv (x : K)
  right_inv := by
    intro y
    apply Subtype.ext
    exact hrev (y : K)

omit [CharP K 2] in
theorem power_injective_of_inverse (d e : ℕ)
    (hinv : ∀ x : K, (x ^ d) ^ e = x) :
    Function.Injective (fun x : K => x ^ d) := by
  intro x y h
  have hh := congrArg (fun z : K => z ^ e) h
  simpa only [hinv] using hh

theorem differenceFiber_zero_eq_empty_of_injective (d : ℕ)
    (hinj : Function.Injective (fun x : K => x ^ d)) (a : K) (ha : a ≠ 0) :
    differenceFiber d a 0 = ∅ := by
  ext x
  constructor
  · intro hx
    have heq : (x + a) ^ d = x ^ d := CharTwo.add_eq_zero.mp hx
    have hxa : x + a = x := hinj heq
    have ha0 : a = 0 := add_left_cancel (hxa.trans (add_zero x).symm)
    exact (ha ha0).elim
  · intro hx
    exact hx.elim

theorem ncard_differenceFiber_le_diffUnif (n d : ℕ) (a b : GaloisField 2 n)
    (ha : a ≠ 0) :
    (differenceFiber d a b).ncard ≤ OMA.S_oeis_a401119.diffUnif n d := by
  unfold OMA.S_oeis_a401119.diffUnif
  apply le_csSup
  · refine ⟨Nat.card (GaloisField 2 n), ?_⟩
    rintro m ⟨u, hu, v, rfl⟩
    exact Set.ncard_le_card _
  · exact ⟨a, ha, b, rfl⟩

theorem diffUnif_le_of_power_inverse (n d e : ℕ)
    (hinv : ∀ x : GaloisField 2 n, (x ^ d) ^ e = x)
    (hrev : ∀ x : GaloisField 2 n, (x ^ e) ^ d = x) :
    OMA.S_oeis_a401119.diffUnif n d ≤ OMA.S_oeis_a401119.diffUnif n e := by
  apply csSup_le
  · exact ⟨(differenceFiber d (1 : GaloisField 2 n) 0).ncard,
      1, one_ne_zero, 0, rfl⟩
  · rintro m ⟨a, ha, b, rfl⟩
    by_cases hb : b = 0
    · subst b
      change (differenceFiber d a 0).ncard ≤ _
      rw [differenceFiber_zero_eq_empty_of_injective d
        (power_injective_of_inverse d e hinv) a ha, Set.ncard_empty]
      exact Nat.zero_le _
    · calc
        (differenceFiber d a b).ncard = (differenceFiber e b a).ncard :=
          Set.ncard_congr' (inversePowerFiberEquiv d e hinv hrev a b)
        _ ≤ OMA.S_oeis_a401119.diffUnif n e :=
          ncard_differenceFiber_le_diffUnif n e b a hb

theorem diffUnif_eq_of_power_inverse (n d e : ℕ)
    (hinv : ∀ x : GaloisField 2 n, (x ^ d) ^ e = x)
    (hrev : ∀ x : GaloisField 2 n, (x ^ e) ^ d = x) :
    OMA.S_oeis_a401119.diffUnif n d = OMA.S_oeis_a401119.diffUnif n e :=
  le_antisymm (diffUnif_le_of_power_inverse n d e hinv hrev)
    (diffUnif_le_of_power_inverse n e d hrev hinv)

theorem power_comp_mod_inverse (n d e : ℕ) (hn : n ≠ 0)
    (hd : d ≠ 0) (he : e ≠ 0) (hde : (d * e) % (2 ^ n - 1) = 1)
    (x : GaloisField 2 n) :
    (x ^ d) ^ e = x := by
  calc
    (x ^ d) ^ e = x ^ (d * e) := (pow_mul x d e).symm
    _ = x ^ ((d * e) % (2 ^ n - 1)) :=
      galoisField_pow_mod n (d * e) hn (Nat.mul_ne_zero hd he) (by omega) x
    _ = x := by rw [hde, pow_one]

theorem diffUnif_eq_of_mod_inverse (n d e : ℕ) (hn : n ≠ 0)
    (hd : d ≠ 0) (he : e ≠ 0) (hde : (d * e) % (2 ^ n - 1) = 1) :
    OMA.S_oeis_a401119.diffUnif n d = OMA.S_oeis_a401119.diffUnif n e := by
  apply diffUnif_eq_of_power_inverse n d e
  · exact power_comp_mod_inverse n d e hn hd he hde
  · apply power_comp_mod_inverse n e d hn he hd
    simpa only [Nat.mul_comm e d] using hde
end

section
variable {K : Type*} [Field K] [CharP K 2]

/-- Absolute trace polynomial evaluated at x; defined without a finiteness assumption. -/
def asTraceSum (n : ℕ) (x : K) : K := ∑ i ∈ Finset.range n, x^(2^i)

theorem as_square_add (a b : K) : (a+b)^2=a^2+b^2 := by
  change (a+b)^(2^1)=a^(2^1)+b^(2^1)
  rw [add_pow_char_pow]

omit [CharP K 2] in
theorem as_frob_succ (x : K) (n : ℕ) : (x^(2^n))^2=x^(2^(n+1)) := by
  rw [←pow_mul,pow_succ 2 n]

omit [CharP K 2] in
theorem asTraceSum_succ (n : ℕ) (x : K) :
    asTraceSum (n+1) x=asTraceSum n x+x^(2^n) := Finset.sum_range_succ _ _

theorem asTraceSum_shift (n : ℕ) (x : K) :
    (asTraceSum n x)^2+x=asTraceSum (n+1) x := by
  induction n with
  | zero => simp [asTraceSum]
  | succ n ih =>
    calc
      (asTraceSum (n+1) x)^2+x=
          ((asTraceSum n x)^2+x)+x^(2^(n+1)) := by
        rw [asTraceSum_succ,as_square_add,as_frob_succ]
        ring
      _ = _ := by rw [ih,asTraceSum_succ (n+1)]

theorem asTraceSum_square (n : ℕ) (x : K) :
    asTraceSum n (x^2)=(asTraceSum n x)^2 := by
  induction n with
  | zero => simp [asTraceSum]
  | succ n ih =>
    rw [asTraceSum_succ,asTraceSum_succ,as_square_add,ih]
    have h : (x^2)^(2^n)=(x^(2^n))^2 := by rw [←pow_mul,←pow_mul,Nat.mul_comm]
    rw [h]

theorem asTraceSum_artinSchreier (n : ℕ) (x : K) :
    asTraceSum n (x^2+x)=x^(2^n)+x := by
  induction n with
  | zero => simp [asTraceSum,CharTwo.add_self_eq_zero]
  | succ n ih =>
    calc
      asTraceSum (n+1) (x^2+x)=((x^(2^n)+x)^2)+(x^2+x) := by
        rw [←asTraceSum_shift,ih]
      _ = (x^(2^(n+1))+(x^2+x^2))+x := by
        rw [as_square_add,as_frob_succ]
        ring
      _ = _ := by rw [CharTwo.add_self_eq_zero,add_zero]

omit [CharP K 2] in
theorem asTraceSum_add_length (m n : ℕ) (x : K) :
    asTraceSum (m+n) x=asTraceSum m x+asTraceSum n (x^(2^m)) := by
  induction n with
  | zero => simp [asTraceSum]
  | succ n ih =>
    have h : (x^(2^m))^(2^n)=x^(2^(m+n)) := by rw [←pow_mul,pow_add]
    rw [Nat.add_succ,asTraceSum_succ,ih,asTraceSum_succ,h,add_assoc]

theorem asTraceSum_double_of_fixed {m : ℕ} {x : K} (hx : x^(2^m)=x) :
    asTraceSum (m+m) x=0 := by rw [asTraceSum_add_length,hx,CharTwo.add_self_eq_zero]

/-- Explicit right inverse on the trace-zero subspace once beta has trace one.
The ith weight is a partial trace of beta. -/
def asWeighted (a β : K) : ℕ → K
  | 0 => 0
  | n+1 => asWeighted a β n + asTraceSum n β * a^(2^n)

theorem as_weight_step {W B T b X : K} (ih : W^2+W=B*X+b*T^2) :
    (W+B*X)^2+(W+B*X)=(B^2+b)*X^2+b*(T+X)^2 := by
  have hcancel (u v : K) : (u+v)+u=v := by
    rw [add_right_comm,CharTwo.add_self_eq_zero,zero_add]
  calc
    (W+B*X)^2+(W+B*X)=((W^2+W)+B*X)+(B*X)^2 := by rw [as_square_add]; ring
    _ = b*T^2+B^2*X^2 := by rw [ih,hcancel,mul_pow]
    _ = (B^2*X^2+b*T^2)+(b*X^2+b*X^2) := by
      rw [CharTwo.add_self_eq_zero,add_zero,add_comm]
    _ = (B^2+b)*X^2+b*(T+X)^2 := by rw [as_square_add]; ring

theorem asWeighted_artinSchreier (a β : K) (n : ℕ) :
    (asWeighted a β n)^2+asWeighted a β n=
      asTraceSum n β*a^(2^n)+β*(asTraceSum n a)^2 := by
  induction n with
  | zero => simp [asWeighted,asTraceSum]
  | succ n ih =>
    have hs:=as_weight_step ih
    rw [asTraceSum_shift,as_frob_succ,←asTraceSum_succ] at hs
    exact hs

/-- The Artin–Schreier map has image the trace-zero elements. A trace-one
coefficient supplies an explicit preimage via asWeighted. -/
theorem exists_artinSchreier_iff_trace_zero {n : ℕ} {β : K}
    (hfix : ∀ x : K, x^(2^n)=x) (hβ : asTraceSum n β=1) (a : K) :
    (∃ y : K, y^2+y=a) ↔ asTraceSum n a=0 := by
  constructor
  · rintro ⟨y,rfl⟩
    rw [asTraceSum_artinSchreier,hfix,CharTwo.add_self_eq_zero]
  · intro ha
    refine ⟨asWeighted a β n,?_⟩
    rw [asWeighted_artinSchreier,hβ,hfix,ha]
    simp

theorem algebraMap_trace_eq_asTraceSum {n : ℕ} (hn : n≠0) (x : GaloisField 2 n) :
    algebraMap (ZMod 2) (GaloisField 2 n) (Algebra.trace (ZMod 2) (GaloisField 2 n) x)=
      asTraceSum n x := by
  rw [FiniteField.algebraMap_trace_eq_sum_pow,GaloisField.finrank 2 hn,Nat.card_zmod,asTraceSum]

theorem galoisField_artinSchreier_iff {n : ℕ} (hn : n≠0) (a : GaloisField 2 n) :
    (∃ y : GaloisField 2 n, y^2+y=a) ↔ asTraceSum n a=0 := by
  obtain ⟨β,hβ⟩ := Algebra.trace_surjective (ZMod 2) (GaloisField 2 n) 1
  have hβ' : asTraceSum n β=1 := by rw [←algebraMap_trace_eq_asTraceSum hn,hβ,map_one]
  apply exists_artinSchreier_iff_trace_zero (β:=β) _ hβ'
  intro x
  let _ : Fintype (GaloisField 2 n) := Fintype.ofFinite _
  rw [←GaloisField.card 2 n hn,Nat.card_eq_fintype_card,FiniteField.pow_card]

theorem galoisField_artinSchreier_iff_algebraTrace {n : ℕ} (hn : n≠0) (a : GaloisField 2 n) :
    (∃ y : GaloisField 2 n, y^2+y=a) ↔ Algebra.trace (ZMod 2) (GaloisField 2 n) a=0 := by
  rw [galoisField_artinSchreier_iff hn,←algebraMap_trace_eq_asTraceSum hn]
  constructor
  · intro h
    apply (algebraMap (ZMod 2) (GaloisField 2 n)).injective
    simpa only [map_zero] using h
  · intro h
    rw [h,map_zero]
end

end MathFleet.W23.A401119

namespace MathFleet.W23.A401119

open OMA.S_oeis_a401119

theorem differenceFiber_map_le {K L : Type*} [Field K] [Field L] [Finite L]
    (f : K →+* L) (d : ℕ) (a b : K) :
    (differenceFiber d a b).ncard ≤ (differenceFiber d (f a) (f b)).ncard := by
  apply Set.ncard_le_ncard_of_injOn f
  · intro x hx
    change (f x + f a) ^ d + f x ^ d = f b
    have h : (x + a) ^ d + x ^ d = b := hx
    simpa only [map_add, map_pow] using congrArg f h
  · exact f.injective.injOn

theorem galoisField_subfield_embeds {t n : ℕ} (ht : t ≠ 0) (hn : n ≠ 0)
    (hdiv : t ∣ n) :
    Nonempty (GaloisField 2 t →ₐ[ZMod 2] GaloisField 2 n) := by
  apply FiniteField.nonempty_algHom_of_finrank_dvd
  rw [GaloisField.finrank 2 ht, GaloisField.finrank 2 hn]
  exact hdiv

theorem diffUnif_subfield_le {t n : ℕ} (ht : t ≠ 0) (hn : n ≠ 0)
    (hdiv : t ∣ n) (d : ℕ) :
    diffUnif t d ≤ diffUnif n d := by
  obtain ⟨f⟩ := galoisField_subfield_embeds ht hn hdiv
  apply csSup_le
  · exact ⟨(differenceFiber d (1 : GaloisField 2 t) 0).ncard,
      1, one_ne_zero, 0, rfl⟩
  · rintro m ⟨a, ha, b, rfl⟩
    calc
      (differenceFiber d a b).ncard ≤ (differenceFiber d (f a) (f b)).ncard :=
        differenceFiber_map_le f.toRingHom d a b
      _ ≤ diffUnif n d :=
        ncard_differenceFiber_le_diffUnif n d (f a) (f b) ((map_ne_zero f).mpr ha)

theorem diffUnif_subfield_mod_le {t n : ℕ} (ht : t ≠ 0) (hn : n ≠ 0)
    (hdiv : t ∣ n) (d : ℕ) (hd : d ≠ 0) (hr : d % (2 ^ t - 1) ≠ 0) :
    diffUnif t (d % (2 ^ t - 1)) ≤ diffUnif n d := by
  rw [← diffUnif_mod t d ht hd hr]
  exact diffUnif_subfield_le ht hn hdiv d

theorem diffUnif_linear (t : ℕ) (ht : t ≠ 0) :
    diffUnif t 1 = 2 ^ t := by
  apply le_antisymm (diffUnif_le_pow t 1 ht)
  have hset : differenceFiber 1 (1 : GaloisField 2 t) 1 = Set.univ := by
    ext x
    change ((x + 1) ^ 1 + x ^ 1 = 1) ↔ x ∈ Set.univ
    simp only [pow_one, Set.mem_univ, iff_true]
    rw [add_right_comm, CharTwo.add_self_eq_zero, zero_add]
  have h := ncard_differenceFiber_le_diffUnif t 1 (1 : GaloisField 2 t) 1 one_ne_zero
  rwa [hset, Set.ncard_univ, GaloisField.card 2 t ht] at h

theorem linear_subfield_obstruction {t n d : ℕ} (ht : t ≠ 0) (hn : n ≠ 0)
    (hdiv : t ∣ n) (hd : d ≠ 0) (hr : d % (2 ^ t - 1) = 1) :
    2 ^ t ≤ diffUnif n d := by
  have h := diffUnif_subfield_mod_le ht hn hdiv d hd (by omega)
  rwa [hr, diffUnif_linear t ht] at h

theorem nonadmissible_of_linear_subfield {t n d : ℕ} (ht : 3 ≤ t) (hn : n ≠ 0)
    (hdiv : t ∣ n) (hd : d ≠ 0) (hr : d % (2 ^ t - 1) = 1) :
    diffUnif n d ≠ 4 := by
  have h := linear_subfield_obstruction (by omega) hn hdiv hd hr
  have height : 8 ≤ 2 ^ t := by
    simpa using (Nat.pow_le_pow_right (by decide : 0 < 2) ht)
  omega

end MathFleet.W23.A401119

namespace MathFleet.W23.A401119

/- The canonical target is oeis-a401119, attributed there to @max-otc.
This module proves only the inverse-exponent baseline, not the classification. -/

theorem three_dvd_mersenne_of_even {n : ℕ} (hn : Even n) :
    3 ∣ 2 ^ n - 1 := by
  apply Nat.dvd_of_mod_eq_zero
  have hmod : n % 2 = 0 := Nat.even_iff.mp hn
  have h := Nat.pow_sub_one_mod_pow_sub_one 2 2 n
  norm_num [hmod] at h
  exact h

theorem inverse_power {n : ℕ} (hn : 2 ≤ n) (x : GaloisField 2 n) :
    x ^ (2 ^ n - 2) = x⁻¹ := by
  classical
  let : Fintype (GaloisField 2 n) := Fintype.ofFinite _
  have hfour : 4 ≤ 2 ^ n := by
    simpa using (Nat.pow_le_pow_right (by decide : 0 < 2) hn)
  have hpos : 2 ^ n - 2 ≠ 0 := by omega
  by_cases hx : x = 0
  · rw [hx, zero_pow hpos, inv_zero]
  have hcard : Fintype.card (GaloisField 2 n) = 2 ^ n := by
    simpa only [Nat.card_eq_fintype_card] using
      (GaloisField.card 2 n (by omega : n ≠ 0))
  have hpow : x ^ (2 ^ n - 1) = 1 := by
    simpa only [hcard] using FiniteField.pow_card_sub_one_eq_one x hx
  have hsucc : (2 ^ n - 2) + 1 = 2 ^ n - 1 := by omega
  have hmul : x ^ (2 ^ n - 2) * x = 1 := by
    rw [← pow_succ, hsucc]
    exact hpow
  calc
    x ^ (2 ^ n - 2) = (x ^ (2 ^ n - 2) * x) * x⁻¹ := by
      rw [mul_assoc, mul_inv_cancel₀ hx, mul_one]
    _ = x⁻¹ := by rw [hmul, one_mul]

variable {K : Type*} [Field K] [CharP K 2]

theorem add_one_ne_zero_of_ne_one {x : K} (hx : x ≠ 1) :
    x + 1 ≠ 0 := by
  intro h
  exact hx (CharTwo.add_eq_zero.mp h)

theorem inverse_derivative_eq {x : K} (hx0 : x ≠ 0) (hx1 : x ≠ 1) :
    (x + 1)⁻¹ + x⁻¹ = (x * (x + 1))⁻¹ := by
  have hxplus : x + 1 ≠ 0 := add_one_ne_zero_of_ne_one hx1
  have hp : x * (x + 1) ≠ 0 := mul_ne_zero hx0 hxplus
  have hmul : ((x + 1)⁻¹ + x⁻¹) * (x * (x + 1)) = 1 := by
    calc
      _ = ((x + 1)⁻¹ * (x + 1)) * x + (x⁻¹ * x) * (x + 1) := by ring
      _ = x + (x + 1) := by rw [inv_mul_cancel₀ hxplus, inv_mul_cancel₀ hx0]; ring
      _ = 1 := by rw [← add_assoc, CharTwo.add_self_eq_zero, zero_add]
  calc
    (x + 1)⁻¹ + x⁻¹ =
        (((x + 1)⁻¹ + x⁻¹) * (x * (x + 1))) * (x * (x + 1))⁻¹ := by
      rw [mul_assoc, mul_inv_cancel₀ hp, mul_one]
    _ = (x * (x + 1))⁻¹ := by rw [hmul, one_mul]

theorem inverse_derivative_same_pair {x z : K}
    (hx0 : x ≠ 0) (hx1 : x ≠ 1) (hz0 : z ≠ 0) (hz1 : z ≠ 1)
    (h : (x + 1)⁻¹ + x⁻¹ = (z + 1)⁻¹ + z⁻¹) :
    x = z ∨ x = z + 1 := by
  rw [inverse_derivative_eq hx0 hx1, inverse_derivative_eq hz0 hz1] at h
  have hprod : x * (x + 1) = z * (z + 1) := by
    have hi := congrArg (fun y : K => y⁻¹) h
    simpa only [inv_inv] using hi
  have hfactor : (x - z) * (x + z + 1) = 0 := by
    calc
      _ = x * (x + 1) - z * (z + 1) := by ring
      _ = 0 := sub_eq_zero.mpr hprod
  rcases mul_eq_zero.mp hfactor with hleft | hright
  · exact Or.inl (sub_eq_zero.mp hleft)
  · apply Or.inr
    exact CharTwo.add_eq_zero.mp (by simpa only [add_assoc] using hright)

theorem inverse_fiber_ncard_le (b : K) :
    Set.ncard {x : K | (x + 1)⁻¹ + x⁻¹ = b} ≤ 4 := by
  classical
  by_cases hz : ∃ z : K, z ≠ 0 ∧ z ≠ 1 ∧ (z + 1)⁻¹ + z⁻¹ = b
  · obtain ⟨z, hz0, hz1, hzb⟩ := hz
    have hsub : {x : K | (x + 1)⁻¹ + x⁻¹ = b} ⊆ ({0, 1, z, z + 1} : Set K) := by
      intro x hx
      by_cases hx0 : x = 0
      · simp [hx0]
      by_cases hx1 : x = 1
      · simp [hx1]
      have hpair := inverse_derivative_same_pair hx0 hx1 hz0 hz1 (hx.trans hzb.symm)
      rcases hpair with rfl | rfl <;> simp
    have h0 := Set.ncard_insert_le (0 : K) ({1, z, z + 1} : Set K)
    have h1 := Set.ncard_insert_le (1 : K) ({z, z + 1} : Set K)
    have h2 := Set.ncard_insert_le z ({z + 1} : Set K)
    simp only [Set.ncard_singleton] at h2
    exact (Set.ncard_le_ncard hsub).trans (by omega)
  · have hsub : {x : K | (x + 1)⁻¹ + x⁻¹ = b} ⊆ ({0, 1} : Set K) := by
      intro x hx
      by_cases hx0 : x = 0
      · simp [hx0]
      by_cases hx1 : x = 1
      · simp [hx1]
      exact (hz ⟨x, hx0, hx1, hx⟩).elim
    calc
      _ ≤ ({0, 1} : Set K).ncard := Set.ncard_le_ncard hsub
      _ = 2 := Set.ncard_pair zero_ne_one
      _ ≤ 4 := by decide

theorem inverse_fiber_one_ncard_eq_four_of_cube_root [Finite K] {z : K}
    (hz0 : z ≠ 0) (hz1 : z ≠ 1) (hz3 : z ^ 3 = 1) :
    Set.ncard {x : K | (x + 1)⁻¹ + x⁻¹ = 1} = 4 := by
  classical
  have hquad : z ^ 2 + z + 1 = 0 := by
    have hfactor : (z - 1) * (z ^ 2 + z + 1) = 0 := by
      calc
        _ = z ^ 3 - 1 := by ring
        _ = 0 := by rw [hz3, sub_self]
    exact (mul_eq_zero.mp hfactor).resolve_left (sub_ne_zero.mpr hz1)
  have hprod : z * (z + 1) = 1 := by
    calc
      _ = z ^ 2 + z := by ring
      _ = 1 := CharTwo.add_eq_zero.mp hquad
  have hDz : (z + 1)⁻¹ + z⁻¹ = 1 := by
    rw [inverse_derivative_eq hz0 hz1, hprod, inv_one]
  have hDplus : ((z + 1) + 1)⁻¹ + (z + 1)⁻¹ = 1 := by
    rw [CharTwo.add_cancel_right, add_comm]
    exact hDz
  have hzplus0 : z + 1 ≠ 0 := add_one_ne_zero_of_ne_one hz1
  have hzplus1 : z + 1 ≠ 1 := by
    intro h
    apply hz0
    exact add_right_cancel (h.trans (zero_add (1 : K)).symm)
  have hzplusz : z ≠ z + 1 := by
    intro h
    have hh : (0 : K) = 1 := add_left_cancel ((add_zero z).trans h)
    exact zero_ne_one hh
  have hcard : ({0, 1, z, z + 1} : Set K).ncard = 4 := by
    have h0 : (0 : K) ∉ ({1, z, z + 1} : Set K) := by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
      exact ⟨zero_ne_one, hz0.symm, hzplus0.symm⟩
    have h1 : (1 : K) ∉ ({z, z + 1} : Set K) := by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
      exact ⟨hz1.symm, hzplus1.symm⟩
    rw [Set.ncard_insert_of_notMem h0, Set.ncard_insert_of_notMem h1,
      Set.ncard_pair hzplusz]
  have hsub : ({0, 1, z, z + 1} : Set K) ⊆
      {x : K | (x + 1)⁻¹ + x⁻¹ = 1} := by
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · simp
    · simp [CharTwo.add_self_eq_zero]
    · exact hDz
    · exact hDplus
  apply le_antisymm (inverse_fiber_ncard_le 1)
  rw [← hcard]
  exact Set.ncard_le_ncard hsub

theorem exists_nontrivial_cube_root {n : ℕ} (hn : 2 ≤ n) (heven : Even n) :
    ∃ z : GaloisField 2 n, z ≠ 0 ∧ z ≠ 1 ∧ z ^ 3 = 1 := by
  let : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hdiv : 3 ∣ Nat.card (GaloisField 2 n)ˣ := by
    rw [Nat.card_units, GaloisField.card 2 n (by omega : n ≠ 0)]
    exact three_dvd_mersenne_of_even heven
  obtain ⟨u, hu⟩ := exists_prime_orderOf_dvd_card' (G := (GaloisField 2 n)ˣ) 3 hdiv
  refine ⟨(u : GaloisField 2 n), u.ne_zero, ?_, ?_⟩
  · intro h
    have hu1 : u = 1 := Units.ext h
    simp [hu1] at hu
  · have hu3 : u ^ 3 = 1 := by rw [← hu, pow_orderOf_eq_one]
    have h := congrArg (fun v : (GaloisField 2 n)ˣ => (v : GaloisField 2 n)) hu3
    simpa only [Units.val_pow_eq_pow_val, Units.val_one] using h

theorem inverse_power_fiber_ncard_le {n : ℕ} (hn : 2 ≤ n) (b : GaloisField 2 n) :
    Set.ncard {x : GaloisField 2 n | (x + 1) ^ (2 ^ n - 2) + x ^ (2 ^ n - 2) = b} ≤ 4 := by
  simp_rw [inverse_power hn]
  exact inverse_fiber_ncard_le b

theorem inverse_power_fiber_one_ncard {n : ℕ} (hn : 2 ≤ n) (heven : Even n) :
    Set.ncard {x : GaloisField 2 n | (x + 1) ^ (2 ^ n - 2) + x ^ (2 ^ n - 2) = 1} = 4 := by
  simp_rw [inverse_power hn]
  obtain ⟨z, hz0, hz1, hz3⟩ := exists_nontrivial_cube_root hn heven
  exact inverse_fiber_one_ncard_eq_four_of_cube_root hz0 hz1 hz3

theorem diffUnif_inverse {n : ℕ} (hn : 2 ≤ n) (heven : Even n) :
    OMA.S_oeis_a401119.diffUnif n (2 ^ n - 2) = 4 := by
  rw [diffUnif_eq_normalized]
  apply le_antisymm
  · apply csSup_le
    · exact ⟨Set.ncard {x : GaloisField 2 n |
        (x + 1) ^ (2 ^ n - 2) + x ^ (2 ^ n - 2) = 0}, 0, rfl⟩
    · rintro m ⟨b, rfl⟩
      exact inverse_power_fiber_ncard_le hn b
  · apply le_csSup
    · refine ⟨4, ?_⟩
      rintro m ⟨b, rfl⟩
      exact inverse_power_fiber_ncard_le hn b
    · exact ⟨1, (inverse_power_fiber_one_ncard hn heven).symm⟩

end MathFleet.W23.A401119

/-!
Pure orbit arithmetic for the exact OEIS A401119 statement.
The registered definitions and source attribution are due to @max-otc.
These helper proofs concern only the orbit operation; they do not prove the
differential-uniformity classification or the registered main theorem.
-/

namespace MathFleet.W23.A401119

open OMA.S_oeis_a401119

theorem power_lt_modulus {n k : ℕ} (hn : 2 ≤ n) (hk : k < n) :
    2 ^ k < 2 ^ n - 1 := by
  have hfour : 4 ≤ 2 ^ n := by
    simpa using (Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) hn)
  by_cases hk0 : k = 0
  · subst k
    simp only [pow_zero]
    omega
  · have htwo : 2 ≤ 2 ^ k := by
      simpa using (Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ))
        (show 1 ≤ k by omega))
    have hstep : 2 ^ (k + 1) ≤ 2 ^ n :=
      Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) (by omega)
    rw [pow_succ] at hstep
    omega

theorem power_period (n : ℕ) :
    Nat.ModEq (2 ^ n - 1) (2 ^ n) 1 := by
  have hp : 0 < (2 : ℕ) ^ n := by positivity
  exact Nat.modEq_sub (by omega)

theorem power_index_remainder (n d k : ℕ) :
    (2 ^ k * d) % (2 ^ n - 1) =
      (2 ^ (k % n) * d) % (2 ^ n - 1) := by
  have hpow : Nat.ModEq (2 ^ n - 1) (2 ^ (n * (k / n))) 1 := by
    simpa only [pow_mul, one_pow] using (power_period n).pow (k / n)
  have hsplit : (2 : ℕ) ^ k = 2 ^ (k % n) * 2 ^ (n * (k / n)) := by
    rw [← pow_add, Nat.mod_add_div]
  have hbase : Nat.ModEq (2 ^ n - 1) (2 ^ k) (2 ^ (k % n)) := by
    rw [hsplit]
    simpa only [mul_one] using hpow.mul_left (2 ^ (k % n))
  exact hbase.mul_right d

theorem shift_comp (n d i j : ℕ) :
    (2 ^ i * ((2 ^ j * d) % (2 ^ n - 1))) % (2 ^ n - 1) =
      (2 ^ (i + j) * d) % (2 ^ n - 1) := by
  simp only [pow_add, Nat.mul_assoc, Nat.mul_mod, Nat.mod_mod]

theorem orbit_mod_base (n d : ℕ) :
    orbit n (d % (2 ^ n - 1)) = orbit n d := by
  simp only [orbit, Nat.mul_mod, Nat.mod_mod]

theorem orbit_subset_of_mem {n d e : ℕ} (hn : 0 < n)
    (he : e ∈ orbit n d) :
    orbit n e ⊆ orbit n d := by
  rcases Finset.mem_image.mp he with ⟨j, hj, rfl⟩
  intro x hx
  rcases Finset.mem_image.mp hx with ⟨k, hk, rfl⟩
  apply Finset.mem_image.mpr
  refine ⟨(k + j) % n, Finset.mem_range.mpr (Nat.mod_lt _ hn), ?_⟩
  exact (power_index_remainder n d (k + j)).symm.trans (shift_comp n d k j).symm

theorem orbit_eq_of_mem {n d e : ℕ} (hn : 0 < n)
    (he : e ∈ orbit n d) :
    orbit n e = orbit n d := by
  have hforward := orbit_subset_of_mem hn he
  apply Finset.Subset.antisymm hforward
  rcases Finset.mem_image.mp he with ⟨j, hj, rfl⟩
  have hjlt : j < n := Finset.mem_range.mp hj
  have hback : d % (2 ^ n - 1) ∈ orbit n ((2 ^ j * d) % (2 ^ n - 1)) := by
    apply Finset.mem_image.mpr
    refine ⟨(n - j) % n, Finset.mem_range.mpr (Nat.mod_lt _ hn), ?_⟩
    calc
      (2 ^ ((n - j) % n) * ((2 ^ j * d) % (2 ^ n - 1))) % (2 ^ n - 1) =
          (2 ^ (n - j) * ((2 ^ j * d) % (2 ^ n - 1))) % (2 ^ n - 1) :=
        (power_index_remainder n ((2 ^ j * d) % (2 ^ n - 1)) (n - j)).symm
      _ = (2 ^ ((n - j) + j) * d) % (2 ^ n - 1) :=
        shift_comp n d (n - j) j
      _ = (2 ^ n * d) % (2 ^ n - 1) := by
        rw [Nat.sub_add_cancel (Nat.le_of_lt hjlt)]
      _ = d % (2 ^ n - 1) := by
        simpa only [Nat.ModEq, one_mul] using (power_period n).mul_right d
  simpa only [orbit_mod_base] using orbit_subset_of_mem hn hback

theorem orbit_eq_or_disjoint {n d e : ℕ} (hn : 0 < n) :
    orbit n d = orbit n e ∨ Disjoint (orbit n d) (orbit n e) := by
  by_cases h : orbit n d = orbit n e
  · exact Or.inl h
  · right
    apply Finset.disjoint_left.mpr
    intro x hxd hxe
    exact h ((orbit_eq_of_mem hn hxd).symm.trans (orbit_eq_of_mem hn hxe))

theorem orbit_card {n d : ℕ} (hn : 2 ≤ n)
    (hd : Nat.gcd d (2 ^ n - 1) = 1) :
    (orbit n d).card = n := by
  have hcop : Nat.gcd (2 ^ n - 1) d = 1 := by
    simpa only [Nat.gcd_comm] using hd
  have hinj : Set.InjOn (fun k : ℕ => (2 ^ k * d) % (2 ^ n - 1))
      (↑(Finset.range n) : Set ℕ) := by
    intro i hi j hj hij
    have hmod : Nat.ModEq (2 ^ n - 1) (2 ^ i * d) (2 ^ j * d) := hij
    have hcancel := Nat.ModEq.cancel_right_of_coprime hcop hmod
    have heq : (2 : ℕ) ^ i = 2 ^ j :=
      hcancel.eq_of_lt_of_lt
        (power_lt_modulus hn (Finset.mem_range.mp hi))
        (power_lt_modulus hn (Finset.mem_range.mp hj))
    exact Nat.pow_right_injective (by decide : 2 ≤ (2 : ℕ)) heq
  simpa only [orbit, Finset.card_range] using
    (Finset.card_image_of_injOn hinj)

/- Arithmetic for preservation of the canonical admissible exponent domain. -/

theorem two_coprime_mersenne {n : ℕ} (hn : 0 < n) :
    Nat.Coprime 2 (2 ^ n - 1) := by
  apply Nat.coprime_of_mul_modEq_one (2 ^ (n - 1))
  rw [mul_comm, ← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ n)]
  exact power_period n

theorem orbit_member_coprime {n d e : ℕ} (hn : 0 < n)
    (hd : Nat.gcd d (2 ^ n - 1) = 1) (he : e ∈ orbit n d) :
    Nat.gcd e (2 ^ n - 1) = 1 := by
  obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp he
  have hprod : Nat.Coprime (2 ^ k * d) (2 ^ n - 1) :=
    Nat.coprime_mul_iff_left.mpr ⟨(two_coprime_mersenne hn).pow_left k, hd⟩
  exact (Nat.mod_modEq (2 ^ k * d) (2 ^ n - 1)).gcd_eq.trans hprod

theorem orbit_member_Icc {n d e : ℕ} (hn : 2 ≤ n)
    (hd : Nat.gcd d (2 ^ n - 1) = 1) (he : e ∈ orbit n d) :
    e ∈ Finset.Icc 1 (2 ^ n - 2) := by
  have hfour : 4 ≤ 2 ^ n := by
    simpa using (Nat.pow_le_pow_right (by decide : 0 < 2) hn)
  have hlt : e < 2 ^ n - 1 := by
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp he
    exact Nat.mod_lt _ (by omega)
  have hcop := orbit_member_coprime (by omega : 0 < n) hd he
  have hne : e ≠ 0 := by
    intro he0
    rw [he0, Nat.gcd_zero_left] at hcop
    omega
  exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩

theorem inverse_exponent_gcd {n : ℕ} (hn : 2 ≤ n) :
    Nat.gcd (2 ^ n - 2) (2 ^ n - 1) = 1 := by
  have hfour : 4 ≤ 2 ^ n := by
    simpa using (Nat.pow_le_pow_right (by decide : 0 < 2) hn)
  have hsucc : 2 ^ n - 1 = (2 ^ n - 2) + 1 := by omega
  change Nat.Coprime (2 ^ n - 2) (2 ^ n - 1)
  rw [hsucc, Nat.coprime_self_add_right]
  exact Nat.coprime_one_right _

end MathFleet.W23.A401119

namespace MathFleet.W23.A401119

open OMA.S_oeis_a401119

theorem diffUnif_eq_of_frobenius_or_inverse_residue {t d r j : ℕ} (ht : 2 ≤ t)
    (hd : d ≠ 0) (hr : r ≠ 0) (hj : j < t)
    (h : d = (2 ^ j * r) % (2 ^ t - 1) ∨
      (d * r) % (2 ^ t - 1) = 2 ^ j) : diffUnif t d = diffUnif t r := by
  rcases h with h | h
  · rw [h] at hd ⊢
    exact diffUnif_shift_mod t r j (by omega) hr hd
  · have hfour : 4 ≤ 2 ^ t := by
      simpa using Nat.pow_le_pow_right (by decide : 0 < 2) ht
    have hone : 2 ^ t % (2 ^ t - 1) = 1 := by
      have hp : Nat.ModEq (2 ^ t - 1) (2 ^ t) 1 := Nat.modEq_sub (by omega)
      simpa only [Nat.ModEq, Nat.mod_eq_of_lt (by omega : 1 < 2 ^ t - 1)] using hp
    have hm : (d * (2 ^ (t - j) * r)) % (2 ^ t - 1) = 1 := by
      calc
        _ = ((d * r) * 2 ^ (t - j)) % (2 ^ t - 1) := by ac_rfl
        _ = (((d * r) % (2 ^ t - 1)) * 2 ^ (t - j)) % (2 ^ t - 1) :=
          (Nat.mod_mul_mod _ _ _).symm
        _ = 1 := by rw [h, ← pow_add, show j + (t - j) = t by omega, hone]
    exact (diffUnif_eq_of_mod_inverse t d (2 ^ (t - j) * r) (by omega) hd
      (Nat.mul_ne_zero (pow_ne_zero _ (by decide : (2 : ℕ) ≠ 0)) hr) hm).trans
        (diffUnif_frobenius t r (t - j))

theorem witness_lifts_through_subfield_symmetries {t n d r j w : ℕ}
    (ht : 2 ≤ t) (hn : n ≠ 0) (htn : t ∣ n) (hd : d ≠ 0)
    (hdmod : d % (2 ^ t - 1) ≠ 0) (hr : r ≠ 0) (hj : j < t)
    (hc : d % (2 ^ t - 1) = (2 ^ j * r) % (2 ^ t - 1) ∨
      ((d % (2 ^ t - 1)) * r) % (2 ^ t - 1) = 2 ^ j) (hw : w ≤ diffUnif t r) :
    w ≤ diffUnif n d := by
  have hsym := diffUnif_eq_of_frobenius_or_inverse_residue ht hdmod hr hj hc
  have hsub := diffUnif_subfield_mod_le (by omega : t ≠ 0) hn htn d hd hdmod
  rw [hsym] at hsub
  exact hw.trans hsub

theorem finite_fiber_excludes_congruence_class {t n d r j : ℕ}
    (ht : 2 ≤ t) (hn : n ≠ 0) (htn : t ∣ n) (hd : d ≠ 0)
    (hdmod : d % (2 ^ t - 1) ≠ 0) (hr : r ≠ 0) (hj : j < t)
    (hc : d % (2 ^ t - 1) = (2 ^ j * r) % (2 ^ t - 1) ∨
      ((d % (2 ^ t - 1)) * r) % (2 ^ t - 1) = 2 ^ j)
    (b : GaloisField 2 t) (hw : 6 ≤ (differenceFiber r 1 b).ncard) :
    6 ≤ diffUnif n d :=
  witness_lifts_through_subfield_symmetries ht hn htn hd hdmod hr hj hc
    (hw.trans (ncard_differenceFiber_le_diffUnif t r 1 b one_ne_zero))

end MathFleet.W23.A401119

namespace MathFleet.W23.A401119

variable {K : Type*} [Field K] [CharP K 2]

/-- Absolute trace polynomial evaluated at x; defined without a finiteness assumption. -/
def asTraceSum (n : ℕ) (x : K) : K := ∑ i ∈ Finset.range n, x^(2^i)

theorem as_square_add (a b : K) : (a+b)^2=a^2+b^2 := by
  change (a+b)^(2^1)=a^(2^1)+b^(2^1)
  rw [add_pow_char_pow]

omit [CharP K 2] in
theorem as_frob_succ (x : K) (n : ℕ) : (x^(2^n))^2=x^(2^(n+1)) := by
  rw [←pow_mul,pow_succ 2 n]

omit [CharP K 2] in
theorem asTraceSum_succ (n : ℕ) (x : K) :
    asTraceSum (n+1) x=asTraceSum n x+x^(2^n) := Finset.sum_range_succ _ _

theorem asTraceSum_shift (n : ℕ) (x : K) :
    (asTraceSum n x)^2+x=asTraceSum (n+1) x := by
  induction n with
  | zero => simp [asTraceSum]
  | succ n ih =>
    calc
      (asTraceSum (n+1) x)^2+x=
          ((asTraceSum n x)^2+x)+x^(2^(n+1)) := by
        rw [asTraceSum_succ,as_square_add,as_frob_succ]
        ring
      _ = _ := by rw [ih,asTraceSum_succ (n+1)]

theorem asTraceSum_square (n : ℕ) (x : K) :
    asTraceSum n (x^2)=(asTraceSum n x)^2 := by
  induction n with
  | zero => simp [asTraceSum]
  | succ n ih =>
    rw [asTraceSum_succ,asTraceSum_succ,as_square_add,ih]
    have h : (x^2)^(2^n)=(x^(2^n))^2 := by rw [←pow_mul,←pow_mul,Nat.mul_comm]
    rw [h]

theorem asTraceSum_artinSchreier (n : ℕ) (x : K) :
    asTraceSum n (x^2+x)=x^(2^n)+x := by
  induction n with
  | zero => simp [asTraceSum,CharTwo.add_self_eq_zero]
  | succ n ih =>
    calc
      asTraceSum (n+1) (x^2+x)=((x^(2^n)+x)^2)+(x^2+x) := by
        rw [←asTraceSum_shift,ih]
      _ = (x^(2^(n+1))+(x^2+x^2))+x := by
        rw [as_square_add,as_frob_succ]
        ring
      _ = _ := by rw [CharTwo.add_self_eq_zero,add_zero]

omit [CharP K 2] in
theorem asTraceSum_add_length (m n : ℕ) (x : K) :
    asTraceSum (m+n) x=asTraceSum m x+asTraceSum n (x^(2^m)) := by
  induction n with
  | zero => simp [asTraceSum]
  | succ n ih =>
    have h : (x^(2^m))^(2^n)=x^(2^(m+n)) := by rw [←pow_mul,pow_add]
    rw [Nat.add_succ,asTraceSum_succ,ih,asTraceSum_succ,h,add_assoc]

theorem asTraceSum_double_of_fixed {m : ℕ} {x : K} (hx : x^(2^m)=x) :
    asTraceSum (m+m) x=0 := by rw [asTraceSum_add_length,hx,CharTwo.add_self_eq_zero]

/-- Explicit right inverse on the trace-zero subspace once beta has trace one.
The ith weight is a partial trace of beta. -/
def asWeighted (a β : K) : ℕ → K
  | 0 => 0
  | n+1 => asWeighted a β n + asTraceSum n β * a^(2^n)

theorem as_weight_step {W B T b X : K} (ih : W^2+W=B*X+b*T^2) :
    (W+B*X)^2+(W+B*X)=(B^2+b)*X^2+b*(T+X)^2 := by
  have hcancel (u v : K) : (u+v)+u=v := by
    rw [add_right_comm,CharTwo.add_self_eq_zero,zero_add]
  calc
    (W+B*X)^2+(W+B*X)=((W^2+W)+B*X)+(B*X)^2 := by rw [as_square_add]; ring
    _ = b*T^2+B^2*X^2 := by rw [ih,hcancel,mul_pow]
    _ = (B^2*X^2+b*T^2)+(b*X^2+b*X^2) := by
      rw [CharTwo.add_self_eq_zero,add_zero,add_comm]
    _ = (B^2+b)*X^2+b*(T+X)^2 := by rw [as_square_add]; ring

theorem asWeighted_artinSchreier (a β : K) (n : ℕ) :
    (asWeighted a β n)^2+asWeighted a β n=
      asTraceSum n β*a^(2^n)+β*(asTraceSum n a)^2 := by
  induction n with
  | zero => simp [asWeighted,asTraceSum]
  | succ n ih =>
    have hs:=as_weight_step ih
    rw [asTraceSum_shift,as_frob_succ,←asTraceSum_succ] at hs
    exact hs

/-- The Artin–Schreier map has image the trace-zero elements. A trace-one
coefficient supplies an explicit preimage via asWeighted. -/
theorem exists_artinSchreier_iff_trace_zero {n : ℕ} {β : K}
    (hfix : ∀ x : K, x^(2^n)=x) (hβ : asTraceSum n β=1) (a : K) :
    (∃ y : K, y^2+y=a) ↔ asTraceSum n a=0 := by
  constructor
  · rintro ⟨y,rfl⟩
    rw [asTraceSum_artinSchreier,hfix,CharTwo.add_self_eq_zero]
  · intro ha
    refine ⟨asWeighted a β n,?_⟩
    rw [asWeighted_artinSchreier,hβ,hfix,ha]
    simp

theorem algebraMap_trace_eq_asTraceSum {n : ℕ} (hn : n≠0) (x : GaloisField 2 n) :
    algebraMap (ZMod 2) (GaloisField 2 n) (Algebra.trace (ZMod 2) (GaloisField 2 n) x)=
      asTraceSum n x := by
  rw [FiniteField.algebraMap_trace_eq_sum_pow,GaloisField.finrank 2 hn,Nat.card_zmod,asTraceSum]

theorem galoisField_artinSchreier_iff {n : ℕ} (hn : n≠0) (a : GaloisField 2 n) :
    (∃ y : GaloisField 2 n, y^2+y=a) ↔ asTraceSum n a=0 := by
  obtain ⟨β,hβ⟩ := Algebra.trace_surjective (ZMod 2) (GaloisField 2 n) 1
  have hβ' : asTraceSum n β=1 := by rw [←algebraMap_trace_eq_asTraceSum hn,hβ,map_one]
  apply exists_artinSchreier_iff_trace_zero (β:=β) _ hβ'
  intro x
  let _ : Fintype (GaloisField 2 n) := Fintype.ofFinite _
  rw [←GaloisField.card 2 n hn,Nat.card_eq_fintype_card,FiniteField.pow_card]

theorem galoisField_artinSchreier_iff_algebraTrace {n : ℕ} (hn : n≠0) (a : GaloisField 2 n) :
    (∃ y : GaloisField 2 n, y^2+y=a) ↔ Algebra.trace (ZMod 2) (GaloisField 2 n) a=0 := by
  rw [galoisField_artinSchreier_iff hn,←algebraMap_trace_eq_asTraceSum hn]
  constructor
  · intro h
    apply (algebraMap (ZMod 2) (GaloisField 2 n)).injective
    simpa only [map_zero] using h
  · intro h
    rw [h,map_zero]

end MathFleet.W23.A401119

namespace MathFleet.W104.Mersenne
open MathFleet.W23.A401119 OMA.S_oeis_a401119 A401119.FoldedMersenne

private theorem folded_trace_eq {K : Type} [Field K] [CharP K 2] (u : K) (t : ℕ) :
    partialTrace u t = asTraceSum t u := by
  induction t with
  | zero => simp [partialTrace,asTraceSum]
  | succ t ih => rw [partialTrace,ih,asTraceSum_shift]

private theorem map_trace {K L : Type} [Field K] [Field L] [CharP K 2] [CharP L 2]
    (f : K →+* L) (u : K) (t : ℕ) :
    partialTrace (f u) t = f (asTraceSum t u) := by
  rw [folded_trace_eq]
  simp only [asTraceSum,map_sum,map_pow]

/-- A collision of two nonzero half-field partial-trace slopes gives a lower
bound of six for the canonical full-field differential uniformity. -/
theorem canonical_six_of_collision {m : ℕ} (hm : m ≠ 0) (t : ℕ)
    (u v b : GaloisField 2 m) (hu : u ≠ 0) (hv : v ≠ 0) (hd : u ≠ v)
    (eu : asTraceSum t u=b*u) (ev : asTraceSum t v=b*v) :
    6 ≤ diffUnif (m+m) (2^t-1) := by
  classical
  have hN : m+m≠0 := by omega
  obtain ⟨f⟩ := galoisField_subfield_embeds hm hN (dvd_add (dvd_refl m) (dvd_refl m))
  have lift (z : GaloisField 2 m) : ∃ x : GaloisField 2 (m+m), tag x = f z := by
    apply (galoisField_artinSchreier_iff hN (f z)).2
    apply asTraceSum_double_of_fixed
    let : Fintype (GaloisField 2 m) := Fintype.ofFinite _
    have hz : z^(2^m)=z := by
      rw [←GaloisField.card 2 m hm,Nat.card_eq_fintype_card,FiniteField.pow_card]
    rw [←map_pow,hz]
  have transfer (w : GaloisField 2 m) (ew : asTraceSum t w = b*w) :
      partialTrace (f w) t = f b*f w := by
    calc
      partialTrace (f w) t = f (asTraceSum t w) := map_trace f.toRingHom w t
      _ = f b * f w := by rw [ew,map_mul]
  obtain ⟨points,hi,hpoints⟩ := indexed_six_from_slopes t (f u) (f v) (f b)
    ((map_ne_zero f).mpr hu) ((map_ne_zero f).mpr hv)
    (fun e => hd (f.injective e)) (transfer u eu) (transfer v ev) (lift u) (lift v)
  have hsub : Set.range points ⊆ differenceFiber (2^t-1) 1 (f b) := by
    rintro _ ⟨i, rfl⟩
    exact hpoints i
  have hcard : 6 ≤ (differenceFiber (2^t-1) 1 (f b)).ncard := by
    simpa only [Set.ncard_range_of_injective hi, Nat.card_fin] using
      (Set.ncard_le_ncard hsub)
  exact hcard.trans (ncard_differenceFiber_le_diffUnif (m+m) (2^t-1)
    1 (f b) one_ne_zero)

end MathFleet.W104.Mersenne

namespace MathFleet.W104.Mersenne
open MathFleet.W23.A401119 OMA.S_oeis_a401119 A401119.MersenneSlopes

private theorem slope_mul_input {K : Type} [Field K] [CharP K 2] (u : Kˣ) (t : ℕ) :
    slope t u * (u : K) = asTraceSum t (u : K) := by
  simp only [slope, asTraceSum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i hi
  rw [← pow_succ, Nat.sub_add_cancel Nat.one_le_two_pow]

/-- For every even dimension, every interior cyclic run length has a six-input
fibre for the canonical registered differential uniformity. -/
theorem canonical_six_all_runs {m t : ℕ} (ht : 3 ≤ t) (hmax : t+2 ≤ 2*m) :
    6 ≤ diffUnif (m+m) (2^t-1) := by
  classical
  let : Fintype (GaloisField 2 m) := Fintype.ofFinite _
  have hm : m ≠ 0 := by omega
  have hc : Fintype.card (GaloisField 2 m) = 2^m := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card 2 m hm]
  obtain ⟨u,v,huv,hs⟩ := A401119.MersenneAllRuns.slope_collision (K:=GaloisField 2 m) hc ht hmax
  apply canonical_six_of_collision hm t (u : GaloisField 2 m) (v : GaloisField 2 m) (slope t u)
    u.ne_zero v.ne_zero (fun h => huv (Units.ext h))
  · exact (slope_mul_input u t).symm
  · rw [hs]
    exact (slope_mul_input v t).symm

end MathFleet.W104.Mersenne

namespace MathFleet.W104.Mersenne

open MathFleet.W23.A401119 OMA.S_oeis_a401119

/-- The run of length one is a linear Frobenius monomial, in every rotation. -/
theorem canonical_run_one {n j : ℕ} (hn : n ≠ 0) :
    diffUnif n (2 ^ j) = 2 ^ n := by
  simpa using (diffUnif_frobenius n 1 j).trans (diffUnif_linear n hn)

/-- The run of length two has a factor of three in every even dimension. -/
theorem canonical_run_two_nonunit {n : ℕ} (he : Even n) :
    Nat.gcd (2 ^ 2 - 1) (2 ^ n - 1) ≠ 1 := by
  change Nat.gcd 3 (2 ^ n - 1) ≠ 1
  intro h
  have hd := Nat.dvd_gcd (dvd_refl 3) (three_dvd_mersenne_of_even he)
  rw [h] at hd
  exact (by decide : ¬ 3 ∣ 1) hd

/-- Doubling the run with one missing bit gives the canonical inverse exponent. -/
theorem canonical_run_last {n k : ℕ} (hn : 2 ≤ n) (he : Even n) (hk : k + 1 = n) :
    Nat.Coprime (2 ^ k - 1) (2 ^ n - 1) ∧ diffUnif n (2 ^ k - 1) = 4 := by
  have hp : 2 ^ n = 2 ^ k * 2 := by rw [← hk, pow_succ]
  have hpos : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  have hd : 2 ^ 1 * (2 ^ k - 1) = 2 ^ n - 2 := by
    rw [pow_one, Nat.mul_comm 2, hp]
    omega
  constructor
  · have hc : Nat.Coprime (2 ^ 1 * (2 ^ k - 1)) (2 ^ n - 1) := by
      rw [hd]
      exact inverse_exponent_gcd hn
    exact (Nat.coprime_mul_iff_left.mp hc).2
  · have hu := diffUnif_frobenius n (2 ^ k - 1) 1
    rw [hd] at hu
    exact hu.symm.trans (diffUnif_inverse hn he)

/-- Both registered rotation relations preserve admissibility. -/
theorem canonical_coprime_iff_of_rotation_or_inverse {n d r j : ℕ} (hn : 0 < n)
    (h : d = (2 ^ j * r) % (2 ^ n - 1) ∨ (d * r) % (2 ^ n - 1) = 2 ^ j) :
    Nat.Coprime d (2 ^ n - 1) ↔ Nat.Coprime r (2 ^ n - 1) := by
  have hp := (two_coprime_mersenne hn).pow_left j
  rcases h with h | h
  · rw [h]
    change Nat.gcd _ _ = 1 ↔ _
    rw [(Nat.mod_modEq (2 ^ j * r) (2 ^ n - 1)).gcd_eq]
    exact ⟨fun hc => (Nat.coprime_mul_iff_left.mp hc).2,
      fun hc => Nat.coprime_mul_iff_left.mpr ⟨hp, hc⟩⟩
  · have hg := (Nat.mod_modEq (d * r) (2 ^ n - 1)).gcd_eq
    rw [h] at hg
    have hboth : Nat.Coprime (d * r) (2 ^ n - 1) := hg.symm.trans hp
    have hh := Nat.coprime_mul_iff_left.mp hboth
    exact ⟨fun _ => hh.2, fun _ => hh.1⟩

/-- Combine the two endpoint computations, the length-two nonunit test and the
six-input estimate for the interior lengths. The finite set is exactly the one
whose Frobenius orbits appear in the registered definition of A401119. -/
theorem registered_run_cases {n k d j : ℕ} (hn : 2 ≤ n) (he : Even n)
    (hk : 1 ≤ k) (hkn : k < n) (hd : d ∈ Finset.Icc 1 (2 ^ n - 2)) (hj : j < n)
    (hrot : d = (2 ^ j * (2 ^ k - 1)) % (2 ^ n - 1) ∨
      (d * (2 ^ k - 1)) % (2 ^ n - 1) = 2 ^ j)
    (hsix : 3 ≤ k → k + 2 ≤ n → 6 ≤ diffUnif n (2 ^ k - 1)) :
    d ∈ (Finset.Icc 1 (2 ^ n - 2)).filter
      (fun e => Nat.gcd e (2 ^ n - 1) = 1 ∧ diffUnif n e = 4) ↔ k + 1 = n := by
  classical
  have hp : 2 ≤ 2 ^ k := by
    simpa using Nat.pow_le_pow_right (by decide : 0 < 2) hk
  have hdpos := (Finset.mem_Icc.mp hd).1
  have hun := diffUnif_eq_of_frobenius_or_inverse_residue (by omega : 2 ≤ n)
    (by omega : d ≠ 0) (by omega : 2 ^ k - 1 ≠ 0) hj hrot
  have hco := canonical_coprime_iff_of_rotation_or_inverse (by omega : 0 < n) hrot
  rw [Finset.mem_filter, and_iff_right hd, hun]
  change (Nat.Coprime d (2 ^ n - 1) ∧ _) ↔ _
  rw [hco]
  constructor
  · rintro ⟨hc, hu⟩
    by_contra hne
    by_cases h1 : k = 1
    · subst k
      change diffUnif n 1 = 4 at hu
      rw [diffUnif_linear n (by omega)] at hu
      have h4 : 4 ≤ n := by
        obtain ⟨u, hu⟩ := he
        omega
      have h16 : 16 ≤ 2 ^ n := by
        simpa using Nat.pow_le_pow_right (by decide : 0 < 2) h4
      omega
    by_cases h2 : k = 2
    · subst k
      exact canonical_run_two_nonunit he hc
    have h6 := hsix (by omega) (by omega)
    omega
  · exact canonical_run_last (by omega) he


end MathFleet.W104.Mersenne

namespace MathFleet.W104.Mersenne

open OMA.S_oeis_a401119

/-- Exact registered classification for all nonempty, nonconstant cyclic one-bit
runs, their Frobenius rotations, and their multiplicative inverses when defined. -/
theorem canonical_registered_runs_iff {n k d j : ℕ} (hn : 2 ≤ n) (he : Even n)
    (hk : 1 ≤ k) (hkn : k < n) (hd : d ∈ Finset.Icc 1 (2 ^ n - 2)) (hj : j < n)
    (hrot : d = (2 ^ j * (2 ^ k - 1)) % (2 ^ n - 1) ∨
      (d * (2 ^ k - 1)) % (2 ^ n - 1) = 2 ^ j) :
    d ∈ (Finset.Icc 1 (2 ^ n - 2)).filter
      (fun e => Nat.gcd e (2 ^ n - 1) = 1 ∧ diffUnif n e = 4) ↔ k + 1 = n := by
  apply registered_run_cases hn he hk hkn hd hj hrot
  obtain ⟨m, rfl⟩ := he
  exact fun h3 hmax => canonical_six_all_runs h3 (by omega)

/-- Specialization to the ordinary integer with its low `k` bits equal to one. -/
theorem canonical_registered_run_iff {n k : ℕ} (hn : 2 ≤ n) (he : Even n)
    (hk : 1 ≤ k) (hkn : k < n) :
    (2 ^ k - 1) ∈ (Finset.Icc 1 (2 ^ n - 2)).filter
      (fun e => Nat.gcd e (2 ^ n - 1) = 1 ∧ diffUnif n e = 4) ↔ k + 1 = n := by
  have hp : 2 ≤ 2 ^ k := by
    simpa using Nat.pow_le_pow_right (by decide : 0 < 2) hk
  have hlt := MathFleet.W23.A401119.power_lt_modulus (by omega : 2 ≤ n) hkn
  apply canonical_registered_runs_iff (j := 0) hn he hk hkn
    (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) (by omega)
  left
  rw [pow_zero, one_mul, Nat.mod_eq_of_lt (by omega)]

/-- The canonical representative of the negated run is the complementary
run rotated by `k` positions. Its only registered length is one. -/
theorem canonical_registered_negated_run_iff {n k : ℕ} (hn : 2 ≤ n) (he : Even n)
    (hk : 1 ≤ k) (hkn : k < n) :
    (2 ^ n - 2 ^ k) ∈ (Finset.Icc 1 (2 ^ n - 2)).filter
      (fun e => Nat.gcd e (2 ^ n - 1) = 1 ∧ diffUnif n e = 4) ↔ k = 1 := by
  have hp : 2 ≤ 2 ^ k := by
    simpa using Nat.pow_le_pow_right (by decide : 0 < 2) hk
  have hlt := MathFleet.W23.A401119.power_lt_modulus hn hkn
  have hpow : 2 ^ k * 2 ^ (n-k) = 2 ^ n := by
    rw [← pow_add, show k + (n-k) = n by omega]
  have heq : 2 ^ k * (2 ^ (n-k) - 1) = 2 ^ n - 2 ^ k := by
    rw [Nat.mul_sub, mul_one, hpow]
  have hrot : 2 ^ n - 2 ^ k = 2 ^ k * (2 ^ (n-k) - 1) % (2 ^ n - 1) := by
    rw [heq, Nat.mod_eq_of_lt (by omega)]
  rw [canonical_registered_runs_iff (k := n-k) (j := k) hn he (by omega) (by omega)
    (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) hkn (Or.inl hrot)]
  omega


end MathFleet.W104.Mersenne

namespace MathFleet.W104.Mersenne

private theorem square_pred (a : Nat) : ((a+1)*(a+1)) % (a+2) = 1 := by
  have hh : (a+1)*(a+1) = a*(a+2)+1 := by
    simp only [Nat.add_mul, Nat.one_mul, Nat.mul_succ, Nat.add_assoc]
  rw [hh, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by omega)]

private theorem gcd_order_pred_square (q : Nat) (hq : 3 ≤ q) :
    ((q-2)*(q-2)) % (q-1) = 1 := by
  have he : q-2 = q-3+1 := by omega
  have hm : q-1 = q-3+2 := by omega
  rw [he, hm]
  exact square_pred (q-3)

/-- Every rotation or rotated reciprocal of the last run is itself a rotation
of the ordinary inverse exponent. The shift is allowed to be unreduced. -/
theorem inverse_shift_of_last_run {n k d j : Nat} (hn : 2 ≤ n) (hk : k+1=n)
    (hd : d < 2^n-1)
    (rot : d = (2^j*(2^k-1)) % (2^n-1) ∨
      (d*(2^k-1)) % (2^n-1) = 2^j) :
    ∃ i : Nat, d = (2^i*(2^n-2)) % (2^n-1) := by
  let m := 2^n-1
  let e := 2^n-2
  let r := 2^k-1
  change d = (2^j*r)%m ∨ (d*r)%m = 2^j at rot
  have hpow : (2:Nat)^n = 2^k*2 := by rw [← hk, Nat.pow_succ]
  have hfour : 4 ≤ 2^n := Nat.pow_le_pow_right (by decide : 0 < 2) hn
  have hkpos := Nat.two_pow_pos k
  have hr : r < m := by dsimp [r,m]; omega
  have dbl : 2*r=e := by dsimp [e,r]; rw [Nat.mul_sub, Nat.mul_one, hpow, Nat.mul_comm 2]
  have hper : (2^n)%m=1 := by
    have sq : 2^n=m+1 := by dsimp [m]; omega
    have h1 : 1 < m := by dsimp [m]; omega
    calc
      (2^n)%m = (m+1)%m := congrArg (· % m) sq
      _ = 1 := by rw [Nat.add_comm, Nat.add_mod_right, Nat.mod_eq_of_lt h1]
  have base : (2^k*e)%m = r := by
    rw [← dbl, ← Nat.mul_assoc, ← hpow, ← Nat.mod_mul_mod, hper,
      Nat.one_mul, Nat.mod_eq_of_lt hr]
  have sq : (e*e)%m=1 := gcd_order_pred_square (2^n) (by omega)
  rcases rot with h | h
  · refine ⟨j+k, h.trans ?_⟩
    rw [← base, Nat.mul_mod_mod, ← Nat.mul_assoc, ← Nat.pow_add]
  · have hprod : (d*e)%m = (2^(j+1))%m := by
      rw [← dbl, Nat.mul_comm 2 r, ← Nat.mul_assoc, ← Nat.mod_mul_mod,
        h, Nat.pow_succ]
    have hshift : ((d*e)*e)%m=(2^(j+1)*e)%m := by
      rw [← Nat.mod_mul_mod (d*e) e, hprod, Nat.mod_mul_mod]
    have hback : ((d*e)*e)%m=d := by
      rw [Nat.mul_assoc, ← Nat.mul_mod_mod, sq, Nat.mul_one, Nat.mod_eq_of_lt hd]
    exact ⟨j+1, hback.symm.trans hshift⟩

end MathFleet.W104.Mersenne

namespace MathFleet.W104.Mersenne
open MathFleet.W23.A401119 OMA.S_oeis_a401119

/-- Every accepted run, including every accepted rotated reciprocal, contributes
the very same element of the registered finite set of Frobenius orbits. -/
theorem canonical_orbit_of_registered_run {n k d j : ℕ} (hn : 2 ≤ n) (he : Even n)
    (hk : 1 ≤ k) (hkn : k < n) (hj : j < n)
    (hrot : d = (2 ^ j * (2 ^ k - 1)) % (2 ^ n - 1) ∨
      (d * (2 ^ k - 1)) % (2 ^ n - 1) = 2 ^ j)
    (hreg : d ∈ (Finset.Icc 1 (2 ^ n - 2)).filter
      (fun e => Nat.gcd e (2 ^ n - 1) = 1 ∧ diffUnif n e = 4)) :
    orbit n d = orbit n (2 ^ n - 2) := by
  classical
  have hd := (Finset.mem_filter.mp hreg).1
  have last := (canonical_registered_runs_iff hn he hk hkn hd hj hrot).mp hreg
  have hfour : 4 ≤ 2 ^ n := Nat.pow_le_pow_right (by decide : 0 < 2) hn
  have upper := (Finset.mem_Icc.mp hd).2
  obtain ⟨i, hi⟩ := inverse_shift_of_last_run hn last (by omega : d < 2^n-1) hrot
  apply orbit_eq_of_mem (by omega : 0 < n)
  exact Finset.mem_image.mpr ⟨i % n, Finset.mem_range.mpr (Nat.mod_lt _ (by omega)),
    (power_index_remainder n (2^n-2) i).symm.trans hi.symm⟩

end MathFleet.W104.Mersenne

namespace A401119.MinpolyWeights

open Classical Polynomial
open scoped Polynomial BigOperators
noncomputable section

variable (F : Type*) {L : Type*} [Field F] [Field L] [Algebra F L] [Fintype L]
variable [Normal F L] [Algebra.IsSeparable F L]

/-- This parametrization uses polynomials over the ground field. -/
def conjugates (x : L) : Finset L :=
  Finset.univ.filter (fun y => minpoly F y = minpoly F x)

theorem mem_conjugates (x y : L) :
    y ∈ conjugates F x ↔ minpoly F y = minpoly F x := by
  simp [conjugates]

/-- Normality places every root of the minimal polynomial in L and
separability ensures that the degree counts distinct elements. -/
theorem card_conjugates (x : L) :
    (conjugates F x).card = (minpoly F x).natDegree := by
  classical
  let c := ConjRootClass.mk F x
  letI : Fintype c.carrier := Fintype.ofFinite _
  have he : conjugates F x = c.carrier.toFinset := by
    ext u
    simp [mem_conjugates, c, isConjRoot_def]
  rw [he, Finset.card, ← c.aroots_minpoly_eq_carrier_val]
  change (c.minpoly.map (algebraMap F L)).roots.card = _
  rw [← c.splits_minpoly.natDegree_eq_card_roots, Polynomial.natDegree_map] <;> rfl

def fibre (P : F[X]) (x b : L) : Finset L :=
  (conjugates F x).filter (fun y => aeval y P=b)

theorem mem_fibre (P : F[X]) (x b y : L) :
    y ∈ fibre F P x b ↔ minpoly F y = minpoly F x ∧ aeval y P=b := by
  simp only [fibre, Finset.mem_filter, mem_conjugates]

/-- Transport of every projected fibre under a ground-field automorphism. -/
theorem conjugate_fibre_card (P : F[X]) (x b : L) (σ : L ≃ₐ[F] L) :
    (fibre F P x b).card = (fibre F P x (σ b)).card := by
  classical
  have hmap (τ : L ≃ₐ[F] L) (z y : L) (hy : y ∈ fibre F P x z) :
      τ y ∈ fibre F P x (τ z) := by
    obtain ⟨hm, he⟩ := (mem_fibre F P x z y).mp hy
    apply (mem_fibre F P x (τ z) (τ y)).mpr
    exact ⟨(minpoly.algEquiv_eq τ y).trans hm, by rw [Polynomial.aeval_algHom_apply, he]⟩
  apply Finset.card_bij' (fun a _ => σ a) (fun a _ => σ.symm a)
  · exact fun a ha => hmap σ b a ha
  · intro a ha
    simpa using hmap σ.symm (σ b) a ha
  · intro a _
    exact σ.symm_apply_apply a
  · intro a _
    exact σ.apply_symm_apply a

/-- A source irreducible contributes exactly degree(source)/degree(image)
parameters above each root of the projected minimal polynomial. This
field-theoretic theorem requires neither a chosen Frobenius generator nor an
enumerated list of roots. -/
theorem fibre_card_eq_degree_ratio (P : F[X]) (x b : L)
    (hb : minpoly F b = minpoly F (aeval x P)) :
    (fibre F P x b).card = (minpoly F x).natDegree / (minpoly F b).natDegree := by
  classical
  have hmaps : ∀ y ∈ conjugates F x, aeval y P ∈ conjugates F b := by
    intro y hy
    obtain ⟨σ, hσ⟩ := isConjRoot_iff_exists_algEquiv.mp
      (isConjRoot_def.mpr ((mem_conjugates F x y).mp hy))
    rw [← hσ, Polynomial.aeval_algHom_apply]
    exact (mem_conjugates F b _).mpr ((minpoly.algEquiv_eq _ _).trans hb.symm)
  have hconstant (z : L) (hz : z ∈ conjugates F b) :
      (fibre F P x z).card = (fibre F P x b).card := by
    obtain ⟨σ, hσ⟩ := isConjRoot_iff_exists_algEquiv.mp
      (isConjRoot_def.mpr ((mem_conjugates F b z).mp hz))
    rw [← hσ]
    exact (conjugate_fibre_card F P x b σ).symm
  have hcount : (conjugates F x).card = (conjugates F b).card * (fibre F P x b).card := by
    calc
      _ = ∑ z ∈ conjugates F b, (fibre F P x z).card :=
          Finset.card_eq_sum_card_fiberwise hmaps
      _ = ∑ _z ∈ conjugates F b, (fibre F P x b).card :=
          Finset.sum_congr rfl hconstant
      _ = _ := by simp
  have hpos : 0 < (conjugates F b).card :=
    Finset.card_pos.mpr ⟨b, (mem_conjugates F b b).mpr rfl⟩
  rw [← card_conjugates F x, ← card_conjugates F b, hcount, Nat.mul_div_cancel_left _ hpos]

end
end A401119.MinpolyWeights

namespace A401119.GcdFibres

open Classical Polynomial A401119.MinpolyWeights
open scoped Polynomial BigOperators
noncomputable section

variable (F : Type*) {L : Type*} [Field F] [Field L] [Algebra F L] [Fintype L]
variable [Normal F L] [Algebra.IsSeparable F L]

def fullFibre (P : F[X]) (b : L) : Finset L :=
  Finset.univ.filter (fun y => aeval y P=b)

def classPreimage (P : F[X]) (b : L) : Finset L :=
  Finset.univ.filter (fun y => minpoly F (aeval y P)=minpoly F b)

theorem imageClass_card (P : F[X]) (b : L) :
    (classPreimage F P b).card =
    (minpoly F b).natDegree * (fullFibre F P b).card := by
  classical
  have transport (σ : L ≃ₐ[F] L) :
      (fullFibre F P b).card = (fullFibre F P (σ b)).card := by
    apply Finset.card_bij' (fun a _ => σ a) (fun a _ => σ.symm a)
    · intro a ha
      have h : aeval a P=b := (Finset.mem_filter.mp ha).2
      simp [fullFibre, Polynomial.aeval_algHom_apply, h]
    · intro a ha
      have h : aeval a P=σ b := (Finset.mem_filter.mp ha).2
      simp [fullFibre, Polynomial.aeval_algHom_apply, h]
    · exact fun a _ => σ.symm_apply_apply a
    · exact fun a _ => σ.apply_symm_apply a
  have hmaps : ∀ y ∈ classPreimage F P b, aeval y P ∈ conjugates F b :=
    fun y hy => (mem_conjugates F b _).mpr (Finset.mem_filter.mp hy).2
  have hc (z : L) (hz : z ∈ conjugates F b) :
      ((classPreimage F P b).filter (fun y => aeval y P=z)).card =
          (fullFibre F P b).card := by
    have hm := (mem_conjugates F b z).mp hz
    have hf : (classPreimage F P b).filter (fun y => aeval y P=z) = fullFibre F P z := by
      ext y
      by_cases he : aeval y P=z <;> simp [fullFibre, classPreimage, he, hm]
    obtain ⟨σ, hσ⟩ := isConjRoot_iff_exists_algEquiv.mp (isConjRoot_def.mpr hm)
    rw [hf, ← hσ]
    exact (transport σ).symm
  calc
    _ = ∑ z ∈ conjugates F b, ((classPreimage F P b).filter (fun y => aeval y P=z)).card :=
        Finset.card_eq_sum_card_fiberwise hmaps
    _ = ∑ _z ∈ conjugates F b, (fullFibre F P b).card := Finset.sum_congr rfl hc
    _ = _ := by simp [card_conjugates]

/-- The polynomial computation uses only coefficients in the ground field.
The only datum involving b is its irreducible minimal polynomial. -/
def obstructionPoly (q : ℕ) (h P : F[X]) : F[X] :=
  EuclideanDomain.gcd (X^q-X) (h.comp P)

theorem gcd_degree_eq_fibre_card (P : F[X]) (b : L) :
    (obstructionPoly F (Fintype.card L) (minpoly F b) P).natDegree =
    (minpoly F b).natDegree * (fullFibre F P b).card := by
  classical
  let q := Fintype.card L
  let g := obstructionPoly F q (minpoly F b) P
  let c := algebraMap F L
  have hq : 1 < q := Fintype.one_lt_card
  have hV0 : (X^q-X : L[X]) ≠ 0 := FiniteField.X_pow_card_sub_X_ne_zero L hq
  have hVR : (X^q-X : L[X]).roots = Finset.univ.val := FiniteField.roots_X_pow_card_sub_X L
  have hVS : (X^q-X : L[X]).Splits := by
    apply Polynomial.splits_iff_card_roots.mpr
    rw [hVR, FiniteField.X_pow_card_sub_X_natDegree_eq L hq]
    rfl
  have hd : g.map c ∣ (X^q-X : L[X]) := by
    have hd0 : g ∣ (X^q-X : F[X]) :=
      EuclideanDomain.gcd_dvd_left (X^q-X : F[X]) ((minpoly F b).comp P)
    simpa [c] using Polynomial.map_dvd (algebraMap F L) hd0
  have h0 : g.map c ≠ 0 := by
    intro hz
    rw [hz, zero_dvd_iff] at hd
    exact hV0 hd
  have hn : (g.map c).roots.Nodup := by
    apply Multiset.nodup_of_le (Polynomial.roots.le_of_dvd hV0 hd)
    rw [hVR]
    exact Finset.univ.nodup
  have hz (y : L) : aeval y g = 0 ↔ aeval (aeval y P) (minpoly F b)=0 := by
    rw [← Polynomial.aeval_comp, ← minpoly.dvd_iff, ← minpoly.dvd_iff]
    constructor
    · exact fun h => h.trans (EuclideanDomain.gcd_dvd_right _ _)
    · intro h
      refine EuclideanDomain.dvd_gcd ?_ h
      apply minpoly.dvd_iff.mpr
      simp [q, FiniteField.pow_card]
  have he : (g.map c).roots.toFinset = classPreimage F P b := by
    ext y
    simp only [Multiset.mem_toFinset, Polynomial.mem_roots h0, Polynomial.IsRoot.def,
      c, Polynomial.eval_map_algebraMap, hz, classPreimage, Finset.mem_filter,
      Finset.mem_univ, true_and]
    exact (isConjRoot_iff_aeval_eq_zero (Algebra.IsIntegral.isIntegral b)).symm.trans
      (isConjRoot_def.trans eq_comm)
  calc
    _ = (g.map c).natDegree := (Polynomial.natDegree_map c).symm
    _ = (g.map c).roots.card := (hVS.of_dvd hV0 hd).natDegree_eq_card_roots
    _ = (g.map c).roots.toFinset.card := (Multiset.toFinset_card_of_nodup hn).symm
    _ = _ := by rw [he, imageClass_card]

/-- The right side is a predicate entirely on polynomials over F and the
integer cardinality q. It quantifies over no elements of L. -/
def arithmeticBound (q : ℕ) (P : F[X]) (B : ℕ) : Prop :=
  ∀ h : F[X], h.Monic → Irreducible h → h ∣ X^q-X →
    (obstructionPoly F q h P).natDegree ≤ h.natDegree * B

theorem fibre_bound_iff_arithmetic (P : F[X]) (B : ℕ) :
    (∀ b : L, (fullFibre F P b).card ≤ B) ↔
      arithmeticBound F (Fintype.card L) P B := by
  classical
  let q := Fintype.card L
  have hq : 1 < q := Fintype.one_lt_card
  have hV0 : (X^q-X : L[X]) ≠ 0 := FiniteField.X_pow_card_sub_X_ne_zero L hq
  have hVS : (X^q-X : L[X]).Splits := by
    apply Polynomial.splits_iff_card_roots.mpr
    rw [FiniteField.roots_X_pow_card_sub_X L,
      FiniteField.X_pow_card_sub_X_natDegree_eq L hq]
    rfl
  constructor
  · intro H h hm hi hd
    have hd' : h.map (algebraMap F L) ∣ (X^q-X : L[X]) := by
      simpa using Polynomial.map_dvd (algebraMap F L) hd
    have hdn : (h.map (algebraMap F L)).degree ≠ 0 := by
      rw [Polynomial.degree_map]
      exact (Polynomial.degree_pos_of_irreducible hi).ne'
    obtain ⟨b, hb⟩ := (hVS.of_dvd hV0 hd').exists_eval_eq_zero hdn
    have he := minpoly.eq_of_irreducible_of_monic hi
      (show aeval b h = 0 by simpa only [Polynomial.eval_map_algebraMap] using hb) hm
    rw [he, gcd_degree_eq_fibre_card F P b]
    exact Nat.mul_le_mul_left _ (H b)
  · intro H b
    have hb := Algebra.IsIntegral.isIntegral (R:=F) b
    have hd : minpoly F b ∣ (X^q-X : F[X]) :=
      minpoly.dvd_iff.mpr (by simp [q, FiniteField.pow_card])
    have h := H (minpoly F b) (minpoly.monic hb) (minpoly.irreducible hb) hd
    rw [gcd_degree_eq_fibre_card F P b] at h
    exact Nat.le_of_mul_le_mul_left h (minpoly.natDegree_pos hb)

end
end A401119.GcdFibres

namespace A401119.CanonicalGcd

open Classical Polynomial A401119.GcdFibres MathFleet.W23.A401119 OMA.S_oeis_a401119
open scoped Polynomial

noncomputable section

def normalizedPolynomial (d : ℕ) : (ZMod 2)[X] := (X+1)^d+X^d

/-- The arithmetic right-hand side quantifies only over binary monic
irreducible polynomials dividing X^(2^n)-X. -/
theorem diffUnif_le_iff_binary_gcd (n d B : ℕ) (hn : n ≠ 0) :
    diffUnif n d ≤ B ↔ arithmeticBound (ZMod 2) (2^n) (normalizedPolynomial d) B := by
  classical
  let K := GaloisField 2 n
  letI : NeZero n := ⟨hn⟩
  letI : Fintype K := Fintype.ofFinite _
  have hq : Fintype.card K = 2^n := by
    rw [← Nat.card_eq_fintype_card]
    exact GaloisField.card 2 n hn
  have hc (b : K) : (fullFibre (ZMod 2) (normalizedPolynomial d) b).card =
      Set.ncard {x : K | (x+1)^d+x^d=b} := by
    rw [← Set.ncard_coe_finset]
    congr 1
    ext x
    simp [fullFibre, normalizedPolynomial]
  rw [← hq, ← fibre_bound_iff_arithmetic (ZMod 2) (L:=K) (normalizedPolynomial d) B]
  constructor
  · intro h b
    rw [hc]
    exact (ncard_differenceFiber_le_diffUnif n d 1 b one_ne_zero).trans h
  · intro h
    rw [diffUnif_eq_normalized]
    apply csSup_le
    · exact ⟨_,0,rfl⟩
    · rintro m ⟨b, rfl⟩
      exact (hc b) ▸ h b

end
end A401119.CanonicalGcd

open OMA.S_oeis_a401119 A401119.CanonicalGcd MathFleet.W104.Mersenne

theorem OMA.solution : OMA.R_oeis_a401119_R1_H4_R1_H2_R1.H1 := by
  intro n k d j hn he hk hkn hj hdr hu hrot
  classical
  let V : Polynomial (ZMod 2) := Polynomial.X^(2^n)-Polynomial.X
  let bd := fun (d B : ℕ) => ∀ h : Polynomial (ZMod 2), h.Monic → Irreducible h → h ∣ V →
    (EuclideanDomain.gcd V (h.comp ((Polynomial.X+1)^d+Polynomial.X^d))).natDegree ≤ h.natDegree*B
  have bridge (B : ℕ) : diffUnif n d ≤ B ↔ bd d B := by
    let criterion (dec : DecidableEq (Polynomial (ZMod 2))) : Prop :=
      ∀ h : Polynomial (ZMod 2), h.Monic → Irreducible h → h ∣ V →
        (@EuclideanDomain.gcd _ _ dec V (h.comp ((Polynomial.X+1)^d+Polynomial.X^d))).natDegree ≤ h.natDegree*B
    let i : DecidableEq (Polynomial (ZMod 2)) :=
      @Polynomial.instDecidableEq (ZMod 2) _ (fun x y => Classical.propDecidable (x=y))
    let j : DecidableEq (Polynomial (ZMod 2)) :=
      @Polynomial.instDecidableEq (ZMod 2) _ (ZMod.decidableEq 2)
    have hij : i = j := Subsingleton.elim _ _
    have same : criterion i ↔ criterion j := by rw [hij]
    exact (diffUnif_le_iff_binary_gcd n d B (by omega)).trans same
  change bd d 4 → ¬ bd d 3 → orbit n d=orbit n (2^n-2)
  intro hfour hthree
  have upper := (bridge 4).mpr hfour
  have lower : ¬ diffUnif n d ≤ 3 := fun h => hthree ((bridge 3).mp h)
  have uniform : diffUnif n d = 4 := by omega
  apply canonical_orbit_of_registered_run hn he hk hkn hj hrot
  exact Finset.mem_filter.mpr ⟨hdr, hu, uniform⟩

