import CutRidgeExactness
import OMAReductions.R_mo_364725_R2

/-!
# The signed two-term condition for the registered simplex boundary

For any lower ridge and higher coface, restrict the intermediate chamber labels
by any injection. Two different surviving length-two paths have opposite
oriented signs. This supplies the physical hypothesis for the cut-ridge law.
-/

namespace W112.CutRidgeExactness

open OMA.S_mo_364725 OMA.R_mo_364725_R2

variable {m : ℕ}

abbrev PhysicalFace (m : ℕ) := Finset (Fin m)

/-- Literal coefficient in the registered boundary of an oriented simplex. -/
def simplexEntry (s t : PhysicalFace m) : ℤ :=
  bd (fun f => if t = f then 1 else 0) s

private theorem nonzero_insert {s t : PhysicalFace m} (hn : simplexEntry s t ≠ 0) :
    ∃ v, v ∉ s ∧ t = insert v s := by
  classical
  by_contra! no
  apply hn
  unfold simplexEntry bd
  apply Finset.sum_eq_zero
  intro v hv
  have ne := no v (Finset.mem_sdiff.mp hv).2
  simp [ne]

private theorem entry_insert (s : PhysicalFace m) {u : Fin m} (hu : u ∉ s) :
    simplexEntry s (insert u s) = sgn (insert u s) u := bd_unit_insert s hu

private theorem entry_square {s t : PhysicalFace m} (hn : simplexEntry s t ≠ 0) :
    simplexEntry s t * simplexEntry s t = 1 := by
  obtain ⟨v, hv, rfl⟩ := nonzero_insert hn
  rw [entry_insert s hv, sgn_square]

private theorem path_opposites {s t i j : PhysicalFace m} (hne : i ≠ j)
    (hi : simplexEntry s i * simplexEntry i t ≠ 0)
    (hj : simplexEntry s j * simplexEntry j t ≠ 0) :
    simplexEntry s i * simplexEntry i t = -(simplexEntry s j * simplexEntry j t) := by
  obtain ⟨hi₁, hi₂⟩ := mul_ne_zero_iff.mp hi
  obtain ⟨hj₁, hj₂⟩ := mul_ne_zero_iff.mp hj
  obtain ⟨u, hu, rfl⟩ := nonzero_insert hi₁
  obtain ⟨v, hv, rfl⟩ := nonzero_insert hi₂
  obtain ⟨w, hw, rfl⟩ := nonzero_insert hj₁
  have hwTop : w ∈ insert v (insert u s) :=
    (bd_unit_support hj₂).1 (Finset.mem_insert_self w s)
  have hcases : w = v ∨ w = u ∨ w ∈ s := by
    simpa only [Finset.mem_insert] using hwTop
  have hwv : w = v := by
    rcases hcases with h | h | h
    · exact h
    · exact (hne (by rw [h])).elim
    · exact (hw h).elim
  subst w
  have huv : u ≠ v := by
    rintro rfl
    exact hv (Finset.mem_insert_self u s)
  have hu' : u ∉ insert v s := by simp [hu, huv]
  have hlast : simplexEntry (insert v s) (insert v (insert u s)) =
      sgn (insert u (insert v s)) u := by
    rw [Finset.insert_comm v u s]
    exact entry_insert _ hu'
  rw [entry_insert s hu, entry_insert _ hv, entry_insert s hw, hlast]
  simp only [sgn_self_insert]
  rcases lt_or_gt_of_ne huv with h | h
  · rw [sgn_insert_before s hu h, sgn_insert_after s (not_lt.mpr h.le)]
    ring
  · rw [sgn_insert_before s hw h, sgn_insert_after s (not_lt.mpr h.le)]
    ring

private theorem twoTerm_of_unique_signs {α : Type*} (f : α → ℤ)
    (vals : ∀ i, f i = 0 ∨ f i = 1 ∨ f i = -1)
    (uniq : ∀ i j, f i ≠ 0 → f i = f j → i = j) : twoTerm f := by
  classical
  let mark (v : ℤ) : Option α := if h : ∃ i, f i = v then some h.choose else none
  have coeff (v : ℤ) (hv : v ≠ 0) (i : α) :
      (if mark v = some i then (1 : ℤ) else 0) = if f i = v then 1 else 0 := by
    by_cases h : ∃ i, f i = v
    · have hh := h.choose_spec
      have eqv : h.choose = i ↔ f i = v := by
        constructor
        · rintro rfl
          exact hh
        · intro hi
          exact uniq _ _ (fun hz => hv (hh.symm.trans hz)) (hh.trans hi.symm)
      simp [mark, h, eqv]
    · have hn : f i ≠ v := fun hi => h ⟨i, hi⟩
      simp [mark, h, hn]
  refine ⟨mark 1, mark (-1), fun i => ?_⟩
  change f i = (if mark 1 = some i then 1 else 0) - (if mark (-1) = some i then 1 else 0)
  rw [coeff 1 (by decide), coeff (-1) (by decide)]
  rcases vals i with h | h | h <;> simp [h]

/-- The literal length-two product on any selected intermediate chamber labels
has at most one positive and one negative term, even after arbitrary deletions. -/
theorem simplex_boundary_two_term {α : Type*} (select : α ↪ PhysicalFace m)
    (s t : PhysicalFace m) :
    twoTerm (fun i => simplexEntry s (select i) * simplexEntry (select i) t) := by
  apply twoTerm_of_unique_signs
  · intro i
    by_cases hz : simplexEntry s (select i) * simplexEntry (select i) t = 0
    · exact Or.inl hz
    right
    obtain ⟨h₁, h₂⟩ := mul_ne_zero_iff.mp hz
    have hsq : (simplexEntry s (select i) * simplexEntry (select i) t) *
        (simplexEntry s (select i) * simplexEntry (select i) t) = 1 := by
      calc
        _ = (simplexEntry s (select i) * simplexEntry s (select i)) *
          (simplexEntry (select i) t * simplexEntry (select i) t) := by ring
        _ = 1 := by rw [entry_square h₁, entry_square h₂, one_mul]
    have hz' : (simplexEntry s (select i) * simplexEntry (select i) t - 1) *
        (simplexEntry s (select i) * simplexEntry (select i) t + 1) = 0 := by
      nlinarith only [hsq]
    rcases mul_eq_zero.mp hz' with h | h <;> omega
  · intro i j hn he
    by_contra hij
    have hj : simplexEntry s (select j) * simplexEntry (select j) t ≠ 0 := by
      rwa [← he]
    have hop := path_opposites (fun h => hij (select.injective h)) hn hj
    omega

/-- The exact cut law for registered simplex coefficients on arbitrary
retained chamber labels, with the higher cofaces supplied by actual faces. -/
theorem simplex_positive_periods_eq_one {U V J K H : Type*}
    [Fintype J] [Fintype K] [Fintype H]
    {A : Side U J} {B : Side V K} {d : H → J → ℤ} {e : H → K → ℤ}
    (hex : exactPair A B d e) (select : J ⊕ K ↪ PhysicalFace m) (z : PhysicalFace m)
    (coface : H → PhysicalFace m)
    (cutL : ∀ j, A.cut j = simplexEntry z (select (.inl j)))
    (cutR : ∀ k, B.cut k = simplexEntry z (select (.inr k)))
    (nextL : ∀ h j, d h j = simplexEntry (select (.inl j)) (coface h))
    (nextR : ∀ h k, e h k = simplexEntry (select (.inr k)) (coface h))
    {p q : ℤ} (hp : 0 < p) (hq : 0 < q)
    (ha : period A p) (hb : period B q) : p = 1 ∧ q = 1 := by
  apply positive_periods_eq_one hex _ hp hq ha hb
  intro h
  have heq : Sum.elim (fun j => A.cut j * d h j) (fun k => B.cut k * e h k) =
      fun i => simplexEntry z (select i) * simplexEntry (select i) (coface h) := by
    funext i
    cases i with
    | inl j => exact congrArg₂ (· * ·) (cutL j) (nextL h j)
    | inr k => exact congrArg₂ (· * ·) (cutR k) (nextR h k)
  rw [heq]
  exact simplex_boundary_two_term select z (coface h)

end W112.CutRidgeExactness
