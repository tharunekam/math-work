import ClosedMesh

/-! Algebraic generic-point transfer. At most one value of a real parameter
can make a nonconstant affine functional vanish. A finite collection of
such excluded values is bounded by a single explicit finite sum. -/
namespace W160GenericMesh
open W160ClosedMesh
open scoped BigOperators

variable {I H D J : Type*} [Fintype I] [Nonempty I] [Fintype H] [Fintype D]

private theorem far_from_poles (u v : H → ℝ) (m : ℝ) :
    ∃ t : ℝ, m < t ∧ 0 < t ∧ ∀ h, |v h / u h| < t := by
  classical
  let s := ∑ h, |v h / u h|
  have hs : 0 ≤ s := Finset.sum_nonneg fun h _ => abs_nonneg _
  refine ⟨1 + |m| + s, by linarith only [le_abs_self m, hs], by positivity, ?_⟩
  intro h
  have hp : |v h / u h| ≤ s :=
    Finset.single_le_sum (fun k _ => abs_nonneg (v k / u k)) (Finset.mem_univ h)
  linarith only [hp, abs_nonneg m]

private theorem avoids_pole {t u v : ℝ} (h : |v/u| < t) (valid : u ≠ 0 ∨ v ≠ 0) :
    t * u + v ≠ 0 := by
  intro he
  rcases eq_or_ne u 0 with hz | hz
  · rcases valid with bad | bad
    · exact bad hz
    · apply bad
      simpa [hz] using he
  · have hv : t = -v / u := (eq_div_iff hz).mpr (by linarith only [he])
    have hle : t ≤ |v/u| := by simpa [hv, neg_div] using (neg_le_abs (v/u))
    exact (not_le_of_gt h) hle

theorem row_scale_add (a b r : I → ℝ) (t : ℝ) :
    row (fun i => t * a i + b i) r = t * row a r + row b r := by
  unfold row
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- A full-dimensional barycentric cone has a strictly positive point away
from any prescribed finite list of nonzero linear forms. -/
theorem seed (N : H → I → ℝ) (proper : ∀ h, ∃ i, N h i ≠ 0) :
    ∃ b : I → ℝ, (∀ i, 0 < b i) ∧ ∀ h, row b (N h) ≠ 0 := by
  classical
  have aux (s : Finset H) : ∃ b : I → ℝ, (∀ i, 0 < b i) ∧
      ∀ h ∈ s, row b (N h) ≠ 0 := by
    induction s using Finset.induction_on with
    | empty => exact ⟨fun _ => 1, fun _ => zero_lt_one, by simp⟩
    | @insert h s _ ih =>
      obtain ⟨b, hb, old⟩ := ih
      by_cases ok : row b (N h) ≠ 0
      · refine ⟨b, hb, ?_⟩
        intro k hk
        rcases Finset.mem_insert.mp hk with rfl | hk'
        · exact ok
        · exact old k hk'
      · obtain ⟨i, hi⟩ := proper h
        let e : I → ℝ := fun j => if j = i then 1 else 0
        have ep (r : I → ℝ) : row e r = r i := by simp [row, e]
        obtain ⟨t, _, ht, hp⟩ := far_from_poles (fun k => row b (N k))
          (fun k => row e (N k)) 0
        refine ⟨fun j => t * b j + e j, ?_, ?_⟩
        · intro j
          have he : 0 ≤ e j := by dsimp [e]; split <;> norm_num
          exact add_pos_of_pos_of_nonneg (mul_pos ht (hb j)) he
        · intro k hk
          rw [row_scale_add]
          apply avoids_pole (hp k)
          rcases Finset.mem_insert.mp hk with rfl | hk'
          · right
            rw [ep]
            exact hi
          · exact Or.inl (old k hk')
  obtain ⟨b, hb, h⟩ := aux Finset.univ
  exact ⟨b, hb, fun k => h k (Finset.mem_univ k)⟩

/-- Coverage on positive barycentric points avoiding finitely many proper
hyperplanes gives coverage on the whole closed simplex. -/
theorem boundary (A : D → J → I → ℝ) (N : H → I → ℝ)
    (proper : ∀ h, ∃ i, N h i ≠ 0)
    (cover : ∀ b : I → ℝ, (∀ i, 0 < b i) → (∑ i, b i) = 1 →
      (∀ h, row b (N h) ≠ 0) → ∃ d, Inside A d b)
    (a : I → ℝ) (ha : ∀ i, 0 ≤ a i) : ∃ d, Inside A d a := by
  classical
  by_contra bad
  have misses (d : D) : ∃ j, row a (A d j) < 0 := by
    by_contra! h
    exact bad ⟨d, h⟩
  choose j hj using misses
  obtain ⟨b, hb, generic⟩ := seed N proper
  let M : ℝ := ∑ d, |row b (A d (j d)) / row a (A d (j d))|
  obtain ⟨t, htM, ht, hp⟩ := far_from_poles (fun h => row a (N h)) (fun h => row b (N h)) M
  let y : I → ℝ := fun i => t * a i + b i
  have hy i : 0 < y i := add_pos_of_nonneg_of_pos (mul_nonneg ht.le (ha i)) (hb i)
  let L := ∑ i, y i
  have hL : 0 < L := Finset.sum_pos (fun i _ => hy i) Finset.univ_nonempty
  let c := fun i => L⁻¹ * y i
  have hc i : 0 < c i := mul_pos (inv_pos.mpr hL) (hy i)
  have normed : (∑ i, c i) = 1 := by
    change (∑ i, L⁻¹ * y i) = 1
    rw [← Finset.mul_sum]
    exact inv_mul_cancel₀ hL.ne'
  have mix (r : I → ℝ) : row c r = L⁻¹ * (t * row a r + row b r) := by
    rw [← row_scale_add]
    unfold row
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by dsimp [c, y]; ring
  have hg (h : H) : row c (N h) ≠ 0 := by
    rw [mix]
    exact mul_ne_zero (inv_ne_zero hL.ne') (avoids_pole (hp h) (Or.inr (generic h)))
  obtain ⟨d, hd⟩ := cover c hc normed hg
  let u := row a (A d (j d))
  let v := row b (A d (j d))
  have hm : |v/u| ≤ M := Finset.single_le_sum
    (fun k _ => abs_nonneg (row b (A k (j k)) / row a (A k (j k)))) (Finset.mem_univ d)
  have hh : v / (-u) < t := by
    rw [div_neg]
    exact lt_of_le_of_lt (neg_le_abs (v/u)) (lt_of_le_of_lt hm htM)
  have hneg : t * u + v < 0 := by
    have hl := (div_lt_iff₀ (neg_pos.mpr (hj d))).mp hh
    linarith only [hl]
  have hn : row c (A d (j d)) < 0 := (mix _).trans_lt
    (mul_neg_of_pos_of_neg (inv_pos.mpr hL) hneg)
  exact (not_lt_of_ge (hd (j d))) hn

end W160GenericMesh
