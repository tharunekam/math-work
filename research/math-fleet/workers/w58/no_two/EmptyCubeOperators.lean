import SaturatedEmptyLink

/-! The square of signed cube adjacency. Empty faces are counted once per
unordered direction pair using the ordinary order on Fin n. -/

open Finset SimpleGraph
open scoped BigOperators Classical

namespace MathFleet.W58.EmptyCubeOperators

open NoTwoDegree
open SaturatedEmptyLink (Cube FaceCondition)

abbrev Vector (n : ℕ) := Cube n → ℝ

noncomputable def sign {n : ℕ} (H : SimpleGraph (Cube n)) (x : Cube n) (i : Fin n) : ℝ :=
  2 * (edge H x i : ℝ) - 1

noncomputable def signedOp {n : ℕ} (H : SimpleGraph (Cube n)) (u : Vector n) : Vector n :=
  fun x => ∑ i : Fin n, sign H x i * u (flip x i)

noncomputable def emptyOp {n : ℕ} (H : SimpleGraph (Cube n)) (u : Vector n) : Vector n :=
  fun x => ∑ i : Fin n, ∑ j : Fin n, if i < j ∧ face H x i j = 0 then
    u (flip (flip x i) j) else 0

@[simp] theorem sign_flip {n : ℕ} (H : SimpleGraph (Cube n)) (x : Cube n) (i : Fin n) :
    sign H (flip x i) i = sign H x i := by simp only [sign, edge_flip]

theorem sign_mul_self {n : ℕ} (H : SimpleGraph (Cube n)) (x : Cube n) (i : Fin n) :
    sign H x i * sign H x i = 1 := by
  have hb := edge_le_one H x i
  have h : edge H x i = 0 ∨ edge H x i = 1 := by omega
  rcases h with h | h <;> norm_num [sign, h]

/-- Separate diagonal terms and pair the two orders of each distinct pair. -/
theorem pair_axes {n : ℕ} (f : Fin n → Fin n → ℝ) :
    (∑ i, ∑ j, f i j) =
      (∑ i, f i i) + ∑ i, ∑ j, if i < j then f i j + f j i else 0 := by
  have split (i j : Fin n) : f i j =
      (if j = i then f i i else 0) + (if i < j then f i j else 0) +
        (if j < i then f i j else 0) := by
    rcases lt_trichotomy i j with h | h | h
    · simp [h, ne_of_gt h, not_lt_of_ge (le_of_lt h)]
    · subst j
      simp
    · simp [h, ne_of_lt h, not_lt_of_ge (le_of_lt h)]
  have swap : (∑ i, ∑ j, if j < i then f i j else 0) =
      ∑ i, ∑ j, if i < j then f j i else 0 := Finset.sum_comm
  calc
    _ = ∑ i, ∑ j, ((if j = i then f i i else 0) +
          (if i < j then f i j else 0) + (if j < i then f i j else 0)) :=
      Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => split i j
    _ = (∑ i, f i i) + ((∑ i, ∑ j, if i < j then f i j else 0) +
          (∑ i, ∑ j, if j < i then f i j else 0)) := by
      simp [Finset.sum_add_distrib, add_assoc]
    _ = _ := by
      rw [swap, ← Finset.sum_add_distrib]
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j _
      by_cases h : i < j <;> simp [h]

private theorem path_signs (a b c d : ℕ)
    (ha : a ≤ 1) (hb : b ≤ 1) (hc : c ≤ 1) (hd : d ≤ 1)
    (h : EmptySquareRungs.Allowed (a+b+c+d)) :
    (2*(a:ℝ)-1)*(2*(c:ℝ)-1) + (2*(b:ℝ)-1)*(2*(d:ℝ)-1) =
      if a+b+c+d = 0 then 2 else 0 := by
  interval_cases a <;> interval_cases b <;> interval_cases c <;> interval_cases d <;>
    norm_num [EmptySquareRungs.Allowed] at *

/-- On a permitted face the two signed paths cancel unless it is empty. -/
theorem paired_paths {n : ℕ} (H : SimpleGraph (Cube n)) (hc : FaceCondition H)
    (x : Cube n) {i j : Fin n} (hne : i ≠ j) (u : Vector n) :
    sign H x i * (sign H (flip x i) j * u (flip (flip x i) j)) +
        sign H x j * (sign H (flip x j) i * u (flip (flip x j) i)) =
      2 * (if face H x i j = 0 then u (flip (flip x i) j) else 0) := by
  have hp : sign H x i * sign H (flip x i) j +
        sign H x j * sign H (flip x j) i = (if face H x i j = 0 then 2 else 0) :=
    path_signs _ _ _ _ (edge_le_one H x i) (edge_le_one H x j)
      (edge_le_one H (flip x i) j) (edge_le_one H (flip x j) i) (hc x i j hne)
  rw [flip_swap x hne.symm]
  calc
    _ = (sign H x i * sign H (flip x i) j +
          sign H x j * sign H (flip x j) i) * u (flip (flip x i) j) := by ring
    _ = _ := by
      rw [hp]
      by_cases hz : face H x i j = 0 <;> simp [hz]

/-- The equality A²u = n u + 2 B u on functions of the canonical cube. -/
theorem signed_square {n : ℕ} (H : SimpleGraph (Cube n)) (hc : FaceCondition H)
    (u : Vector n) (x : Cube n) :
    signedOp H (signedOp H u) x = (n : ℝ) * u x + 2 * emptyOp H u x := by
  let f (i j : Fin n) := sign H x i * (sign H (flip x i) j * u (flip (flip x i) j))
  have hdiag (i : Fin n) : f i i = u x := by
    simp only [f, sign_flip, flip_twice, ← mul_assoc, sign_mul_self, one_mul]
  have hpair (i j : Fin n) : (if i < j then f i j + f j i else 0) =
      2 * (if i < j ∧ face H x i j = 0 then u (flip (flip x i) j) else 0) := by
    by_cases h : i < j
    · simpa only [h, if_true, true_and, f] using paired_paths H hc x (ne_of_lt h) u
    · simp [h]
  calc
    _ = ∑ i, ∑ j, f i j := by simp only [signedOp, f, Finset.mul_sum]
    _ = _ := by
      rw [pair_axes]
      simp only [hdiag, hpair, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, emptyOp, Finset.mul_sum]


/-- Signed adjacency is self-adjoint under counting measure on vertices. -/
theorem signed_adjoint {n : ℕ} (H : SimpleGraph (Cube n)) (u v : Vector n) :
    signedOp H u ⬝ᵥ v = u ⬝ᵥ signedOp H v := by
  have reindex (i : Fin n) :
      (∑ x : Cube n, (sign H x i * u (flip x i)) * v x) =
        ∑ x : Cube n, u x * (sign H x i * v (flip x i)) := by
    let e : Cube n ≃ Cube n :=
      ⟨fun x => flip x i, fun x => flip x i, fun x => flip_twice x i, fun x => flip_twice x i⟩
    let g (x : Cube n) := u x * (sign H x i * v (flip x i))
    calc
      _ = ∑ x : Cube n, g (e x) := by
        apply Finset.sum_congr rfl
        intro x _
        change (sign H x i * u (flip x i)) * v x =
          u (flip x i) * (sign H (flip x i) i * v (flip (flip x i) i))
        rw [sign_flip, flip_twice]
        ring
      _ = _ := e.sum_comp g
  unfold dotProduct signedOp
  simp only [Finset.sum_mul, Finset.mul_sum]
  calc
    _ = ∑ i : Fin n, ∑ x : Cube n, (sign H x i * u (flip x i)) * v x :=
      Finset.sum_comm
    _ = ∑ i : Fin n, ∑ x : Cube n, u x * (sign H x i * v (flip x i)) :=
      Finset.sum_congr rfl fun i _ => reindex i
    _ = _ := Finset.sum_comm

theorem signed_linear {n : ℕ} (H : SimpleGraph (Cube n)) (a c : ℝ)
    (u v : Vector n) (x : Cube n) :
    signedOp H (fun y => a * u y + c * v y) x =
      a * signedOp H u x + c * signedOp H v x := by
  unfold signedOp
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- The empty-diagonal and signed cube actions commute, as a consequence
of the square identity and linearity. -/
theorem signed_empty_commute {n : ℕ} (H : SimpleGraph (Cube n)) (hc : FaceCondition H)
    (u : Vector n) (x : Cube n) :
    signedOp H (emptyOp H u) x = emptyOp H (signedOp H u) x := by
  have hfun : signedOp H (signedOp H u) =
      (fun y => (n : ℝ) * u y + 2 * emptyOp H u y) := funext (signed_square H hc u)
  have hopen := congrArg (fun w : Vector n => signedOp H w x) hfun
  change signedOp H (signedOp H (signedOp H u)) x =
    signedOp H (fun y => (n : ℝ) * u y + 2 * emptyOp H u y) x at hopen
  rw [signed_linear] at hopen
  linarith only [hopen, signed_square H hc (signedOp H u) x]

theorem face_flip_first {n : ℕ} (H : SimpleGraph (Cube n)) (x : Cube n)
    {i j : Fin n} (h : i ≠ j) : face H (flip x i) i j = face H x i j := by
  simp only [face, edge_flip, flip_twice, edge_pair_flip H x h]
  omega

theorem face_opposite {n : ℕ} (H : SimpleGraph (Cube n)) (x : Cube n)
    {i j : Fin n} (h : i ≠ j) : face H (flip (flip x i) j) i j = face H x i j := by
  calc
    _ = face H (flip (flip x i) j) j i := SaturatedEmptyLink.face_comm _ _ _ _
    _ = face H (flip x i) j i := face_flip_first _ _ h.symm
    _ = face H (flip x i) i j := SaturatedEmptyLink.face_comm _ _ _ _
    _ = _ := face_flip_first _ _ h

/-- Pointwise comparisons are only needed at the opposite corners of
empty faces incident with the chosen vertex. -/
theorem empty_mono_on_faces {n : ℕ} (H : SimpleGraph (Cube n)) (u v : Vector n)
    (x : Cube n) (h : ∀ i j : Fin n, i < j → face H x i j = 0 →
      u (flip (flip x i) j) ≤ v (flip (flip x i) j)) :
    emptyOp H u x ≤ emptyOp H v x := by
  apply Finset.sum_le_sum
  intro i _
  apply Finset.sum_le_sum
  intro j _
  by_cases hf : i < j ∧ face H x i j = 0
  · simpa only [if_pos hf] using h i j hf.1 hf.2
  · simp only [if_neg hf, le_refl]

theorem empty_const {n : ℕ} (H : SimpleGraph (Cube n)) (a : ℝ) (x : Cube n) :
    emptyOp H (fun _ => a) x = a * emptyOp H (fun _ => 1) x := by
  unfold emptyOp
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : i < j ∧ face H x i j = 0 <;> simp [h]

#print axioms signed_adjoint
#print axioms signed_empty_commute

#print axioms paired_paths
#print axioms signed_square

end MathFleet.W58.EmptyCubeOperators
