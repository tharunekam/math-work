import LeaveSymmetries
import PrimeReconstruction

namespace W68PrimeGraph

open SimpleGraph Matrix W18Defect W68LeaveSymmetry

/-- For odd prime order and degree at least three, a regular graph without
a four-cycle cannot have a zero-codegree leave invariant under all translations. -/
theorem prime_no_translation_leave {p k : ℕ} [Fact p.Prime] [NeZero p]
    (odd : Odd p) (G : SimpleGraph (Fin p)) [DecidableRel G.Adj]
    (hk : 3 ≤ k) (reg : ∀ i, G.degree i = k)
    (free : ¬ (cycleGraph 4).IsContained G)
    (shift : ∀ t : Fin p, defectGraph G ≃g defectGraph G)
    (acts : ∀ t i : Fin p, shift t i = i + t) : False := by
  let A := G.adjMatrix (ZMod p)
  have kp : k < p := by simpa [reg] using G.degree_lt_card_verts (0 : Fin p)
  have nz : (k : ZMod p) ≠ 0 := by
    intro h
    exact Nat.not_dvd_of_pos_of_lt (by omega : 0 < k) kp ((ZMod.natCast_eq_zero_iff k p).mp h)
  have tr : A.trace = 0 := by simp [A]
  have ev : A.mulVec (fun _ => 1) = (k : ZMod p) • (fun _ => 1) := by
    funext i
    simp [A, reg]
  have translations (t i j : Fin p) : (A ^ 2) (i + t) (j + t) = (A ^ 2) i j := by
    simpa only [A, pow_two, acts] using square_invariant_over G (ZMod p) reg free (shift t) i j
  apply free
  apply c4_of_circulant_matrix G (ZMod p) (by rwa [reg])
  intro t
  let perm : Equiv.Perm (Fin p) :=
    { toFun := fun i => i + t
      invFun := fun i => i - t
      left_inv := fun i => add_sub_cancel_right i t
      right_inv := fun i => sub_add_cancel i t }
  exact W68PrimeOrder.primeSquareSymmetry odd A (k : ZMod p) nz tr ev translations perm (translations t)

end W68PrimeGraph
