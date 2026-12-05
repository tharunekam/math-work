import Mathlib

/-! A separating Boolean outmap is uniform on every face. Its parity orientation
therefore satisfies the finite signed-degree bound by the absolute binomial
moment, with equality exactly when every vertex has at least half its incident
edges retained. -/

open Finset
open scoped BigOperators Classical

namespace MathFleet.W58.SinkOutmap

abbrev Cube (ι : Type*) := ι → Bool

variable {ι : Type*}

/-- Every distinct pair differs in both the input and output on a common axis. -/
def Separates (F : Cube ι → Cube ι) : Prop :=
  ∀ ⦃x y⦄, x ≠ y → ∃ i, x i ≠ y i ∧ F x i ≠ F y i

theorem injective_of_separates {F : Cube ι → Cube ι} (h : Separates F) :
    Function.Injective F := by
  intro x y e
  by_contra hn
  obtain ⟨i, _, hi⟩ := h hn
  exact hi (congrFun e i)

theorem separates_symm (e : Cube ι ≃ Cube ι) (h : Separates e) : Separates e.symm := by
  intro x y hxy
  have different : e.symm x ≠ e.symm y := fun he => hxy (e.symm.injective he)
  obtain ⟨i, hi, hj⟩ := h different
  exact ⟨i, by simpa only [e.apply_symm_apply] using hj, hi⟩

variable [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
theorem bijective_of_separates {F : Cube ι → Cube ι} (h : Separates F) :
    Function.Bijective F :=
  Finite.injective_iff_bijective.mp (injective_of_separates h)

noncomputable def outEquiv (F : Cube ι → Cube ι) (h : Separates F) : Cube ι ≃ Cube ι :=
  Equiv.ofBijective F (bijective_of_separates h)

/-- Keep the basepoint off S and fill its free coordinates from u. -/
def extend (S : Finset ι) (base : Cube ι) (u : Cube S) : Cube ι :=
  fun i => if hi : i ∈ S then u ⟨i, hi⟩ else base i

def faceOut (F : Cube ι → Cube ι) (S : Finset ι) (base : Cube ι) (u : Cube S) : Cube S :=
  fun i => F (extend S base u) i

omit [Fintype ι] in
theorem separates_face {F : Cube ι → Cube ι} (h : Separates F) (S : Finset ι)
    (base : Cube ι) : Separates (faceOut F S base) := by
  intro u v huv
  have he : extend S base u ≠ extend S base v := by
    intro eq
    apply huv
    funext i
    simpa only [extend, dif_pos i.property] using congrFun eq i.val
  obtain ⟨j, hj, hF⟩ := h he
  have hmem : j ∈ S := by
    by_contra hm
    exact hj (by simp only [extend, dif_neg hm])
  refine ⟨⟨j, hmem⟩, ?_, hF⟩
  simpa only [extend, dif_pos hmem] using hj

omit [Fintype ι] in
theorem face_unique_target {F : Cube ι → Cube ι} (h : Separates F)
    (S : Finset ι) (base : Cube ι) (target : Cube S) :
    ∃! u, faceOut F S base u = target := by
  obtain ⟨hi,hs⟩ := bijective_of_separates (separates_face h S base)
  obtain ⟨u,hu⟩ := hs target
  exact ⟨u, hu, fun v hv => hi (hv.trans hu.symm)⟩

/-- A separating outmap gives every face exactly one sink. -/
omit [Fintype ι] in
theorem face_unique_sink {F : Cube ι → Cube ι} (h : Separates F)
    (S : Finset ι) (base : Cube ι) :
    ∃! u, faceOut F S base u = fun _ => false :=
  face_unique_target h S base _

def supportEquiv : Cube ι ≃ Finset ι where
  toFun y := univ.filter fun i => y i = true
  invFun S i := decide (i ∈ S)
  left_inv y := by
    funext i
    cases hi : y i <;> simp [hi]
  right_inv S := by
    ext i
    simp

def weight (y : Cube ι) : ℕ := (supportEquiv y).card

def signedWeight (y : Cube ι) : ℤ := 2 * (weight y : ℤ) - (Fintype.card ι : ℤ)

/-- At even vertices, outgoing edges are retained. At odd vertices, incoming edges are retained. -/
noncomputable def retainedDegree (F : Cube ι → Cube ι) (x : Cube ι) : ℕ :=
  if Even (weight x) then weight (F x) else Fintype.card ι - weight (F x)

noncomputable def centeredDegree (F : Cube ι → Cube ι) (x : Cube ι) : ℤ :=
  2 * (retainedDegree F x : ℤ) - (Fintype.card ι : ℤ)

theorem abs_centeredDegree (F : Cube ι → Cube ι) (x : Cube ι) :
    |centeredDegree F x| = |signedWeight (F x)| := by
  by_cases he : Even (weight x)
  · simp [centeredDegree, retainedDegree, he, signedWeight]
  · have hw : weight (F x) ≤ Fintype.card ι := card_le_univ _
    have hn : centeredDegree F x = -signedWeight (F x) := by
      simp only [centeredDegree, retainedDegree, he, if_false, Nat.cast_sub hw, signedWeight]
      ring
    rw [hn, abs_neg]

theorem sum_abs_centeredDegree {F : Cube ι → Cube ι} (h : Separates F) :
    (∑ x, |centeredDegree F x|) = ∑ y : Cube ι, |signedWeight y| := by
  simp_rw [abs_centeredDegree]
  exact Equiv.sum_comp (outEquiv F h) (fun y => |signedWeight y|)

theorem signed_upper {F : Cube ι → Cube ι} (h : Separates F) :
    (∑ x, centeredDegree F x) ≤ ∑ y : Cube ι, |signedWeight y| := by
  rw [← sum_abs_centeredDegree h]
  exact sum_le_sum (fun x _ => le_abs_self (centeredDegree F x))

theorem signed_eq_iff {F : Cube ι → Cube ι} (h : Separates F) :
    (∑ x, centeredDegree F x) = (∑ y : Cube ι, |signedWeight y|) ↔
      ∀ x, 0 ≤ centeredDegree F x := by
  rw [← sum_abs_centeredDegree h]
  constructor
  · intro hs x
    by_contra! hn
    have hlt : (∑ z, centeredDegree F z) < ∑ z, |centeredDegree F z| := by
      apply Finset.sum_lt_sum (fun z _ => le_abs_self (centeredDegree F z))
      exact ⟨x, mem_univ _, by rw [abs_of_neg hn]; omega⟩
    exact (ne_of_lt hlt) hs
  · intro hx
    exact sum_congr rfl (fun x _ => (abs_of_nonneg (hx x)).symm)

theorem abs_moment_choose :
    (∑ y : Cube ι, |signedWeight y|) =
      ∑ k ∈ range (Fintype.card ι + 1),
        ((Fintype.card ι).choose k : ℤ) * |2 * (k : ℤ) - (Fintype.card ι : ℤ)| := by
  let f (k : ℕ) : ℤ := |2 * (k : ℤ) - (Fintype.card ι : ℤ)|
  calc
    _ = ∑ s : Finset ι, f s.card :=
      Equiv.sum_comp supportEquiv (fun s : Finset ι => f s.card)
    _ = _ := by
      simpa only [powerset_univ, card_univ, nsmul_eq_mul, f] using
        Finset.sum_powerset_apply_card (x := (univ : Finset ι)) f

theorem signed_binomial_upper {F : Cube ι → Cube ι} (h : Separates F) :
    (∑ x, centeredDegree F x) ≤
      ∑ k ∈ range (Fintype.card ι + 1),
        ((Fintype.card ι).choose k : ℤ) * |2 * (k : ℤ) - (Fintype.card ι : ℤ)| := by
  rw [← abs_moment_choose (ι := ι)]
  exact signed_upper h

#print axioms separates_symm
#print axioms face_unique_sink
#print axioms signed_eq_iff
#print axioms signed_binomial_upper

end MathFleet.W58.SinkOutmap
