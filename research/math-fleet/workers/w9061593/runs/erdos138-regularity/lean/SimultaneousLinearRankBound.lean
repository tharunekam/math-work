import Mathlib

namespace E138Regularity.Higher

/-- One pigeonhole step handles all coefficients, with horizon Q raised
only to the number of coefficients. The integer shifts can be inspected
separately for use in the subsequent square/linear freezing step. -/
theorem simultaneous_linear_rank_bound (m : ℕ) (a : Fin m → ℝ) (Q : ℕ) (qp : 0<Q) :
    ∃ (d : ℕ) (z : Fin m → ℤ), 0<d ∧ d≤Q^m ∧
      ∀ i, |a i*(d:ℝ)-(z i:ℝ)| ≤ (Q:ℝ)⁻¹ := by
  classical
  have qr : 0<(Q:ℝ) := by exact_mod_cast qp
  let bucket (t : ℝ) : Fin Q := ⟨⌊(Q:ℝ)*Int.fract t⌋₊,
    (Nat.floor_lt' qp.ne').mpr (by simpa using mul_lt_mul_of_pos_left (Int.fract_lt_one t) qr)⟩
  have close (t v : ℝ) (same : bucket t=bucket v) : |Int.fract t-Int.fract v| ≤ (Q:ℝ)⁻¹ := by
    have eq : ⌊(Q:ℝ)*Int.fract t⌋₊=⌊(Q:ℝ)*Int.fract v⌋₊ := congrArg Fin.val same
    have loT := Nat.floor_le (mul_nonneg qr.le (Int.fract_nonneg t))
    have loV := Nat.floor_le (mul_nonneg qr.le (Int.fract_nonneg v))
    have hiT := Nat.lt_floor_add_one ((Q:ℝ)*Int.fract t)
    have hiV := Nat.lt_floor_add_one ((Q:ℝ)*Int.fract v)
    rw [eq] at loT hiT
    have scaled : |(Q:ℝ)*(Int.fract t-Int.fract v)| ≤ 1 := by
      apply abs_le.mpr
      constructor <;> linarith only [loT,loV,hiT,hiV]
    rw [abs_mul,abs_of_pos qr] at scaled
    rw [←one_div]
    exact (le_div_iff₀ qr).mpr (by simpa only [mul_comm] using scaled)
  let t (k : Fin (Q^m+1)) (i : Fin m) := (k.val:ℝ)*a i
  let boxes (k : Fin (Q^m+1)) (i : Fin m) := bucket (t k i)
  have room : Fintype.card (Fin m → Fin Q)<Fintype.card (Fin (Q^m+1)) := by simp
  obtain ⟨k,l,ne,same⟩ := Fintype.exists_ne_map_eq_of_card_lt boxes room
  have chosen : ∃ k l : Fin (Q^m+1), k<l ∧ boxes k=boxes l := by
    rcases lt_or_gt_of_ne ne with kl|lk
    · exact ⟨k,l,kl,same⟩
    · exact ⟨l,k,lk,same.symm⟩
  obtain ⟨u,v,uv,cell⟩ := chosen
  have order : u.val<v.val := uv
  refine ⟨v.val-u.val,fun i => ⌊t v i⌋-⌊t u i⌋,by omega,by have := v.isLt; omega,?_⟩
  intro i
  have diff : a i*((v.val-u.val:ℕ):ℝ)-((⌊t v i⌋-⌊t u i⌋:ℤ):ℝ)=
      Int.fract (t v i)-Int.fract (t u i) := by
    rw [Nat.cast_sub order.le,Int.cast_sub]
    simp only [Int.fract,t]
    ring
  rw [diff]
  exact close _ _ (congrFun cell.symm i)

end E138Regularity.Higher
