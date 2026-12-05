import SingleHoleSwap

open Finset

namespace Erdos19Packing

/-- Filling a deletion hole in a free color returns a proper coloring of K. -/
theorem fill_free_deletion_color {n : ℕ}
    (K : Finset (Finset (Fin n))) (x : Finset (Fin n)) (c : Finset (Fin n) → Fin n)
    (old : ∀ A ∈ K, ∀ B ∈ K, A ≠ x → B ≠ x → A ≠ B → c A = c B → Disjoint A B)
    (i : Fin n) (free : ∀ A ∈ K, A ≠ x → c A = i → Disjoint x A) :
    ∃ d : K → Fin n, ∀ A B : K, A ≠ B → (A.val ∩ B.val).Nonempty → d A ≠ d B := by
  classical
  let d (A : K) := if A.val = x then i else c A.val
  refine ⟨d, ?_⟩
  intro A B ne meet eqn
  apply not_disjoint_iff_nonempty_inter.mpr meet
  by_cases ax : A.val = x
  · have bx : B.val ≠ x := fun h => ne (Subtype.ext (ax.trans h.symm))
    rw [ax]
    exact free B.val B.property bx (by simpa only [d, if_pos ax, if_neg bx] using eqn.symm)
  by_cases bx : B.val = x
  · rw [bx]
    exact (free A.val A.property ax (by simpa only [d, if_neg ax, if_pos bx] using eqn)).symm
  exact old A.val A.property B.val B.property ax bx (fun h => ne (Subtype.ext h))
    (by simpa only [d, if_neg ax, if_neg bx] using eqn)

/-- Move x into the unique blocker's color and put that blocker in a free
color. The total coloring has exactly the same palette type as the input. -/
theorem fill_mobile_deletion_color {n : ℕ}
    (K : Finset (Finset (Fin n))) (x y : Finset (Fin n)) (c : Finset (Fin n) → Fin n)
    (hx : x ∈ K) (hy : y ∈ K) (xy : x ≠ y) (yn : y.Nonempty)
    (old : ∀ A ∈ K, ∀ B ∈ K, A ≠ x → B ≠ x → A ≠ B → c A = c B → Disjoint A B)
    (uniqueBlocker : ∀ A ∈ K, A ≠ x → A ≠ y → c A = c y → Disjoint x A)
    (i : Fin n) (free : ∀ A ∈ K, A ≠ x → c A = i → Disjoint y A) :
    ∃ d : K → Fin n, ∀ A B : K, A ≠ B → (A.val ∩ B.val).Nonempty → d A ≠ d B := by
  classical
  let X : K := ⟨x,hx⟩
  let Y : K := ⟨y,hy⟩
  have yHit : (y ∩ y).Nonempty := by simpa using yn
  have diff : i ≠ c y := fun e => not_disjoint_iff_nonempty_inter.mpr yHit
    (free y hy xy.symm e.symm)
  obtain ⟨d, proper⟩ := finish_single_hole_swap (fun A B : K => Disjoint A.val B.val)
    (fun _ _ h => h.symm) (fun A : K => c A.val) X Y (fun e => xy (congrArg Subtype.val e))
    i diff
    (fun A B ax bx ab => old A.val A.property B.val B.property
      (fun h => ax (Subtype.ext h)) (fun h => bx (Subtype.ext h)) (fun h => ab (Subtype.ext h)))
    (fun A ax ay => uniqueBlocker A.val A.property
      (fun h => ax (Subtype.ext h)) (fun h => ay (Subtype.ext h)))
    (fun A ax _ => free A.val A.property (fun h => ax (Subtype.ext h)))
  exact ⟨d, fun A B ne meet eqn => not_disjoint_iff_nonempty_inter.mpr meet (proper A B ne eqn)⟩

end Erdos19Packing
