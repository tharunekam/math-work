
/-!
Canonical unrooted coordinate squares. A square has a unique increasing
direction pair and a unique corner with both corresponding bits false.
The counting argument below implements these two factors, four and two,
before identifying the real-valued defect with two natural cardinalities.
-/

namespace MathFleet.W33.SignedFaceDefect

open MathFleet.W33.OddSigning MathFleet.W33.EvenFaceBound
open scoped BigOperators Classical SimpleGraph

variable {n : ℕ}

def lowerFaceRoot (v : Cube n) (i j : Fin n) : Prop := v i = false ∧ v j = false

noncomputable def canonicalFaceCount (P : Cube n → Fin n → Fin n → Prop) : ℕ :=
  ∑ i : Fin n, ∑ j : Fin n, if i < j then
    (Finset.univ.filter (fun v : Cube n => lowerFaceRoot v i j ∧ P v i j)).card else 0

def orbitSum (f : Cube n → ℝ) (v : Cube n) (i j : Fin n) : ℝ :=
  f v + f (flipCube v i) + f (flipCube v j) + f (opposite v i j)

lemma orbitSum_flip (f : Cube n → ℝ) (v : Cube n) {i j : Fin n} (hij : i ≠ j) :
    orbitSum f (flipCube v i) i j = orbitSum f v i j ∧
      orbitSum f (flipCube v j) i j = orbitSum f v i j := by
  have hi : flipCube (flipCube v i) i = v := OMA.R_Erdos86_erdos_86_R2.flip_invol v i
  have hj : flipCube (flipCube v j) j = v := OMA.R_Erdos86_erdos_86_R2.flip_invol v j
  have hc : flipCube (flipCube v j) i = opposite v i j :=
    (OMA.R_Erdos86_erdos_86_R2.flip_comm v hij).symm
  have hoi : opposite (flipCube v i) i j = flipCube v j :=
    congrArg (fun w => flipCube w j) hi
  have hoj : opposite (flipCube v j) i j = flipCube v i := by
    change flipCube (flipCube (flipCube v j) i) j = flipCube v i
    rw [hc]
    exact OMA.R_Erdos86_erdos_86_R2.flip_invol (flipCube v i) j
  constructor
  · unfold orbitSum
    rw [hi, hoi]
    change f (flipCube v i) + f v + f (opposite v i j) + f (flipCube v j) = _
    ring
  · unfold orbitSum
    rw [hc, hj, hoj]
    ring

lemma faceDefect_flip_root (H : SimpleGraph (Cube n))
    (hfree : ¬ SimpleGraph.cycleGraph 4 ⊑ H) (v : Cube n) {i j : Fin n} (hij : i ≠ j) :
    faceDefect H (flipCube v i) i j = faceDefect H v i j ∧
      faceDefect H (flipCube v j) i j = faceDefect H v i j := by
  let f : Cube n → ℝ := fun w => cornerSignProduct (edgeSign H) w i j
  have h (w : Cube n) : orbitSum f w i j / 4 = faceDefect H w i j :=
    four_corner_average_eq_defect H hfree w hij
  obtain ⟨hi,hj⟩ := orbitSum_flip f v hij
  exact ⟨(h _).symm.trans ((congrArg (fun x : ℝ => x / 4) hi).trans (h v)),
    (h _).symm.trans ((congrArg (fun x : ℝ => x / 4) hj).trans (h v))⟩

lemma sum_orbit_invariant_eq_four_lower_roots (f : Cube n → ℝ) {i j : Fin n}
    (hij : i ≠ j) (hf : ∀ v, f (flipCube v i) = f v ∧ f (flipCube v j) = f v) :
    (∑ v : Cube n, f v) =
      4 * ∑ v : Cube n, if lowerFaceRoot v i j then f v else 0 := by
  let g : Cube n → ℝ := fun v => if lowerFaceRoot v i j then f v else 0
  have hlocal (v : Cube n) : orbitSum g v i j = f v := by
    have hii : (flipCube v i) i = !v i := OMA.R_Erdos86_erdos_86_R2.flip_self v i
    have hjj : (flipCube v j) j = !v j := OMA.R_Erdos86_erdos_86_R2.flip_self v j
    have hji : (flipCube v j) i = v i := OMA.R_Erdos86_erdos_86_R2.flip_ne v hij
    have hij' : (flipCube v i) j = v j := OMA.R_Erdos86_erdos_86_R2.flip_ne v (Ne.symm hij)
    have hoi : (opposite v i j) i = !v i :=
      (OMA.R_Erdos86_erdos_86_R2.flip_ne (flipCube v i) hij).trans hii
    have hoj : (opposite v i j) j = !v j :=
      (OMA.R_Erdos86_erdos_86_R2.flip_self (flipCube v i) j).trans (congrArg Bool.not hij')
    have hfo : f (opposite v i j) = f v := ((hf (flipCube v i)).2).trans (hf v).1
    cases bi : v i <;> cases bj : v j <;>
      simp [orbitSum, g, lowerFaceRoot, hii, hjj, hji, hij', hoi, hoj,
        (hf v).1, (hf v).2, hfo, bi, bj]
  calc
    _ = ∑ v : Cube n, orbitSum g v i j :=
      Finset.sum_congr rfl fun v _ => (hlocal v).symm
    _ = 4 * ∑ v : Cube n, g v := by
      simp only [orbitSum, Finset.sum_add_distrib]
      rw [OMA.R_Erdos86_erdos_86_R2.sum_flip i g,
        OMA.R_Erdos86_erdos_86_R2.sum_flip j g, sum_opposite i j g]
      ring
    _ = _ := rfl

lemma sum_faceDefect_eq_four_canonical_difference (H : SimpleGraph (Cube n))
    (hfree : ¬ SimpleGraph.cycleGraph 4 ⊑ H) {i j : Fin n} (hij : i ≠ j) :
    (∑ v : Cube n, faceDefect H v i j) = 4 *
      (((Finset.univ.filter (fun v : Cube n => lowerFaceRoot v i j ∧ emptyFace H v i j)).card : ℝ) -
       ((Finset.univ.filter (fun v : Cube n => lowerFaceRoot v i j ∧ oppositeTwoFace H v i j)).card : ℝ)) := by
  rw [sum_orbit_invariant_eq_four_lower_roots (fun v => faceDefect H v i j) hij
    (fun v => faceDefect_flip_root H hfree v hij)]
  have hcard (p : Cube n → Prop) :
      ((Finset.univ.filter p).card : ℝ) = ∑ v : Cube n, if p v then (1 : ℝ) else 0 := by
    rw [Finset.card_filter]
    push_cast <;> rfl
  rw [hcard, hcard, ← Finset.sum_sub_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro v _
  by_cases hl : lowerFaceRoot v i j <;> by_cases he : emptyFace H v i j <;>
    by_cases ho : oppositeTwoFace H v i j <;> simp [faceDefect, hl, he, ho]

lemma ordered_sum_eq_twice_increasing (T : Fin n → Fin n → ℝ)
    (hsym : ∀ i j, i ≠ j → T i j = T j i) :
    (∑ i : Fin n, ∑ j : Fin n, if i = j then 0 else T i j) =
      2 * ∑ i : Fin n, ∑ j : Fin n, if i < j then T i j else 0 := by
  have hp (i j : Fin n) : (if i = j then 0 else T i j) =
      (if i < j then T i j else 0) + (if j < i then T i j else 0) := by
    rcases lt_trichotomy i j with h | h | h
    · simp [ne_of_lt h, h, not_lt_of_ge (le_of_lt h)]
    · subst j; simp
    · simp [ne_of_gt h, h, not_lt_of_ge (le_of_lt h)]
  have hswap :
      (∑ i : Fin n, ∑ j : Fin n, if j < i then T i j else 0) =
        ∑ i : Fin n, ∑ j : Fin n, if i < j then T i j else 0 := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    by_cases hij : i < j
    · simpa only [hij, if_true] using hsym j i (ne_of_gt hij)
    · simp [hij]
  simp_rw [hp, Finset.sum_add_distrib]
  rw [hswap]
  ring

theorem geometricDefect_eq_canonical_counts (H : SimpleGraph (Cube n))
    (hfree : ¬ SimpleGraph.cycleGraph 4 ⊑ H) :
    geometricDefect H = (canonicalFaceCount (emptyFace H) : ℝ) -
      (canonicalFaceCount (oppositeTwoFace H) : ℝ) := by
  let T : Fin n → Fin n → ℝ := fun i j => ∑ v : Cube n, faceDefect H v i j
  have hsym (i j : Fin n) (hij : i ≠ j) : T i j = T j i := by
    dsimp only [T]
    rw [← sum_edgeSign_product_eq_sum_faceDefect H hfree hij,
      ← sum_edgeSign_product_eq_sum_faceDefect H hfree (Ne.symm hij)]
    apply Finset.sum_congr rfl
    intro v _
    ring
  let C (P : Cube n → Fin n → Fin n → Prop) (i j : Fin n) : ℕ :=
    if i < j then (Finset.univ.filter (fun v : Cube n => lowerFaceRoot v i j ∧ P v i j)).card else 0
  have hrow (i j : Fin n) : (if i < j then T i j else 0) =
      4 * ((C (emptyFace H) i j : ℝ) - (C (oppositeTwoFace H) i j : ℝ)) := by
    by_cases hij : i < j
    · simpa only [C, T, hij, if_true] using
        sum_faceDefect_eq_four_canonical_difference H hfree (ne_of_lt hij)
    · simp [C, hij]
  have htotal :
      (∑ i : Fin n, ∑ j : Fin n, if i < j then T i j else 0) =
        4 * ((canonicalFaceCount (emptyFace H) : ℝ) -
          (canonicalFaceCount (oppositeTwoFace H) : ℝ)) := by
    simp only [hrow, ← Finset.mul_sum, Finset.sum_sub_distrib, canonicalFaceCount, Nat.cast_sum, C]
  change (∑ i : Fin n, ∑ j : Fin n, if i = j then 0 else T i j) / 8 = _
  rw [ordered_sum_eq_twice_increasing T hsym, htotal]
  ring

theorem signed_degree_energy_eq_canonical_counts (H : SimpleGraph (Cube n))
    (hH : H ≤ SimpleGraph.hypercube n) (hfree : ¬ SimpleGraph.cycleGraph 4 ⊑ H) :
    (∑ v : Cube n, (2 * (H.degree v : ℝ) - (n : ℝ)) ^ 2) =
      (n : ℝ) * (Fintype.card (Cube n) : ℝ) +
        8 * ((canonicalFaceCount (emptyFace H) : ℝ) - (canonicalFaceCount (oppositeTwoFace H) : ℝ)) := by
  rw [signed_degree_energy_eq_geometric_defect H hH hfree, geometricDefect_eq_canonical_counts H hfree]

end MathFleet.W33.SignedFaceDefect
