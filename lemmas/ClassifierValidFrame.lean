import ClassifierForceSizes
import ClassifierRootDistance

/-! # Applying the component calculus to the actual incidence relation
Session sess-20261210-0059-a615. -/
namespace Cage70.Fiber
open Matrix Finset Erdos64Cage35 Cage70.Excess Cage70.Geometry

lemma sym_dist {R : V → V → Bool} {i j : V} (h : distant R i j) : distant R j i := by
  have sy {x y : V} (e : linked R x y) : linked R y x :=
    ⟨e.1.symm, let ⟨l,hx,hy⟩ := e.2; ⟨l,hy,hx⟩⟩
  exact ⟨h.1.symm, fun e => h.2.1 (sy e), fun _ e => h.2.2 _ ⟨sy e.2, sy e.1⟩⟩

lemma distance_regular {R : V → V → Bool} (h : ValidInc 35 R) :
    Regular (distantMatrix R) := by
  constructor
  · intro i j
    have s : distant R i j ↔ distant R j i := ⟨sym_dist,sym_dist⟩
    simp only [distantMatrix, Matrix.of_apply, s]
  · intro i j
    simp only [distantMatrix, Matrix.of_apply]
    split <;> norm_num
  · intro i
    simp only [distantMatrix, Matrix.of_apply, Finset.sum_boole, RootDistance.distant_card h]
    norm_num

theorem valid_frame {R : V → V → Bool} (h : ValidInc 35 R) :
    Frame (incidence R) (distantMatrix R) (distantMatrix (fun l x => R x l)) := by
  refine ⟨?_,?_,?_,distance_regular h,distance_regular h.transpose,
    distant_intertwines h,distant_intertwines h.transpose,?_⟩
  · intro i
    simp only [incidence, Matrix.of_apply, Finset.sum_boole, h.rows]
    norm_num
  · intro j
    simp only [incidence, Matrix.of_apply, Finset.sum_boole, h.cols]
    norm_num
  · intro i j
    simp only [incidence, Matrix.of_apply]
    split <;> simp
  · have e : adj (incidence R) = pointAdjacency (incidence R) := by
      unfold adj pointAdjacency
      norm_num [zsmul_eq_mul]
    rw [e, ← pointExcess_eq h, pointExcess]
    change _ = ones 35 + _ - _
    rw [show (5:ℤ) • (1 : Mat) = (5 : Mat) by norm_num [zsmul_eq_mul]]
    abel

end Cage70.Fiber
#print axioms Cage70.Fiber.valid_frame
