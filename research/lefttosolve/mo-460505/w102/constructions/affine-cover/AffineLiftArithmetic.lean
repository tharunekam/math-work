prelude
import Init.Data.AC
import Init.RCases
import Init.Data.Nat.Lemmas
import Init.Data.Nat.Dvd
import Init.Data.List.Nat.Range
import Init.Data.List.Lemmas

namespace OMA.S_mo_460505.AffineLiftArithmetic

/-- The affine pencil bound in a base of order at most k is at most k². -/
theorem small_base {k q : Nat} (hk : 0 < k) (hq : q ≤ k) :
    1 + (q + 1) * (k - 1) ≤ k * k := by
  cases k with
  | zero => exact (Nat.not_lt_zero _ hk).elim
  | succ j =>
    simp only [Nat.succ_sub_one]
    have h := Nat.mul_le_mul_right j (Nat.succ_le_succ hq)
    calc
      1 + (q + 1) * j ≤ 1 + (j + 1 + 1) * j := Nat.add_le_add_left h 1
      _ = (j + 1) * (j + 1) := by
        simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]
        ac_rfl

/-- A nontrivial fibre has at least k points. If the transverse plane has
at most k−1 further points in each of q+1 directions, every strip is
larger than the plane. The strip size need not be constant. -/
theorem strip_descent {k q m strip : Nat} (hk : 0 < k) (hlarge : k * k < m)
    (hpencil : m ≤ 1 + (q + 1) * (k - 1)) (hstrip : k * q ≤ strip) :
    k < q ∧ m < strip := by
  have hq : k < q := Nat.lt_of_not_ge fun h =>
    Nat.not_lt_of_ge ((Nat.le_trans hpencil (small_base hk h))) hlarge
  refine ⟨hq, ?_⟩
  cases k with
  | zero => exact (Nat.not_lt_zero _ hk).elim
  | succ j =>
    simp only [Nat.succ_sub_one] at hpencil
    have hgap : 1 + (q + 1) * j < (j + 1) * q := by
      calc
        1 + (q + 1) * j = q * j + (j + 1) := by
          simp only [Nat.add_mul, Nat.one_mul]
          ac_rfl
        _ < q * j + q := Nat.add_lt_add_left hq _
        _ = (j + 1) * q := by rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm q j]
    exact Nat.lt_of_lt_of_le (Nat.lt_of_le_of_lt hpencil hgap) hstrip

/-- The partitions of a fibre and a strip by planes through a line
give these two divisibilities, eliminating the sheet number d. -/
theorem fibre_strip_residue {k d q M : Nat} (hk : k ≤ d) (hq : 0 < q)
    (hfibre : M ∣ d - k) (hstrip : M ∣ q * d - k) : M ∣ (q - 1) * k := by
  cases q with
  | zero => exact (Nat.not_lt_zero _ hq).elim
  | succ j =>
    simp only [Nat.succ_sub_one]
    obtain ⟨u, hu⟩ := hfibre
    have hd : d = k + M * u := (Nat.add_sub_of_le hk).symm.trans
      (congrArg (k + ·) hu)
    have he : (j + 1) * d - k = j * k + M * ((j + 1) * u) := by
      rw [hd, Nat.mul_add, Nat.add_mul, Nat.one_mul]
      have h : (j * k + k) + (j + 1) * (M * u) =
          k + (j * k + M * ((j + 1) * u)) := by ac_rfl
      rw [h, Nat.add_sub_cancel_left]
    rw [he] at hstrip
    exact (Nat.dvd_add_iff_left (Nat.dvd_mul_right M _)).mpr hstrip

/-- Double-count all strips through a base point. Equal strip sizes give
a common pencil sum, so all fibres have the same weight. -/
theorem uniform_weight {I : Type} {q v total : Nat} (hq : 0 < q) (w : I → Nat)
    (h : ∀ x, v + q * w x = total) (x y : I) : w x = w y :=
  Nat.mul_left_cancel hq (Nat.add_left_cancel ((h x).trans (h y).symm))

/-- When every strip through a repeated fibre is a plane, their union
has k+(q+1)M points, where M=m−k. The affine base needs q² points. -/
theorem branched_base_size {q k M v expected : Nat} (hM : 0 < M)
    (hcount : v = k + (q+1)*M) (hsize : q*q ≤ v)
    (hexpected : v = k + (expected+1)*M) (htoo_large : v < expected*expected) : False := by
  have h : q + 1 = expected + 1 :=
    Nat.mul_right_cancel hM (Nat.add_left_cancel (hcount.symm.trans hexpected))
  have he : q = expected := Nat.succ.inj h
  exact Nat.not_lt_of_ge (he ▸ hsize) htoo_large

theorem no_branched_quotient_133 {q : Nat} (hcount : 133 = 3+(q+1)*10)
    (hsize : q*q ≤ 133) : False :=
  branched_base_size (expected := 12) (by decide) hcount hsize (by decide) (by decide)

theorem no_branched_quotient_2187 {q : Nat} (hcount : 2187 = 3+(q+1)*24)
    (hsize : q*q ≤ 2187) : False :=
  branched_base_size (expected := 90) (by decide) hcount hsize (by decide) (by decide)

/-- In a bijective affine refinement with strip size q=m=k+M,
the full-space residue M ∣ q²−k would force M ∣ k²−k. -/
theorem no_bijective_plane_strips {k M : Nat} (hk : 1 < k) (hlarge : k*k < k+M)
    (hspace : M ∣ (k+M)*(k+M)-k) : False := by
  have hsq : k < k*k := by
    simpa only [Nat.mul_one] using Nat.mul_lt_mul_of_pos_left hk (Nat.zero_lt_of_lt hk)
  have hpos : 0 < k*k-k := Nat.sub_pos_of_lt hsq
  have hsmall : k*k-k < M := Nat.lt_of_add_lt_add_left
    (show k + (k*k-k) < k+M from (Nat.add_sub_of_le (Nat.le_of_lt hsq)).symm ▸ hlarge)
  have hpoly : (k+M)*(k+M) = k*k + M*(k+k+M) := by
    simp only [Nat.mul_add, Nat.add_mul]
    ac_rfl
  have he : (k+M)*(k+M)-k = (k*k-k) + M*(k+k+M) := by
    calc
      _ = (k + ((k*k-k) + M*(k+k+M))) - k := by
        rw [hpoly, ← Nat.add_assoc, Nat.add_sub_of_le (Nat.le_of_lt hsq)]
      _ = _ := Nat.add_sub_cancel_left _ _
  rw [he] at hspace
  have hdvd := (Nat.dvd_add_iff_left (Nat.dvd_mul_right M (k+k+M))).mpr hspace
  exact Nat.not_lt_of_ge (Nat.le_of_dvd hpos hdvd) hsmall

/-- The degree and strip constraints jointly exclude all affine base orders
of a regular cover at (v,k,m) = (2187,3,27). -/
theorem no_affine_quotient_2187 {q : Nat} (horder : 2 ≤ q) (hdegree : q*q ∣ 2187)
    (hpencil : 27 ≤ 1 + (q+1)*2) (hresidue : 24 ∣ (q-1)*3) : False := by
  have hq : q < 47 := by
    apply Nat.lt_of_not_ge
    intro h
    have hsq := Nat.mul_le_mul h h
    exact (show ¬ (47*47 ≤ 2187) by decide)
      (Nat.le_trans hsq (Nat.le_of_dvd (by decide) hdegree))
  let possible (n : Nat) := decide (2 ≤ n ∧ n*n ∣ 2187 ∧
    27 ≤ 1 + (n+1)*2 ∧ 24 ∣ (n-1)*3)
  have empty : (List.range 47).filter possible = [] := by decide
  have kept : q ∈ (List.range 47).filter possible :=
    List.mem_filter.mpr ⟨List.mem_range.mpr hq,
      decide_eq_true ⟨horder, hdegree, hpencil, hresidue⟩⟩
  rw [empty] at kept
  exact List.not_mem_nil kept

#print axioms no_bijective_plane_strips
#print axioms uniform_weight
#print axioms branched_base_size
#print axioms no_branched_quotient_133
#print axioms no_branched_quotient_2187
#print axioms no_affine_quotient_2187
#print axioms small_base
#print axioms strip_descent
#print axioms fibre_strip_residue

end OMA.S_mo_460505.AffineLiftArithmetic
