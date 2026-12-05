import RegisteredTwisted

open scoped MatrixGroups
open Matrix Matrix.SpecialLinearGroup

namespace CayleyGrowth.DiagonalLocalMaximum

open OMA.S_mo_515077
open CayleyGrowth.RegisteredTwisted

def diagonal {n : ℕ} (u : ZMod n) (hu : u*u = -1) : SL(2,ZMod n) :=
  ⟨!![u,0;0,-u], by simp [Matrix.det_fin_two_of,hu]⟩

private theorem rot_val (n : ℕ) : (rotation n).val = !![0,-1;1,0] := by
  change (Int.castRingHom (ZMod n)).mapMatrix (!![0,-1;1,0] : Matrix (Fin 2) (Fin 2) ℤ) = _
  ext i j
  fin_cases i <;> fin_cases j <;> simp [RingHom.mapMatrix_apply]

private theorem trans_val (n : ℕ) : (translation n).val = !![1,1;0,1] := by
  change (Int.castRingHom (ZMod n)).mapMatrix (!![1,1;0,1] : Matrix (Fin 2) (Fin 2) ℤ) = _
  ext i j
  fin_cases i <;> fin_cases j <;> simp [RingHom.mapMatrix_apply]

private theorem diagonal_val {n : ℕ} (u : ZMod n) (hu : u*u = -1) :
    (diagonal u hu).val = !![u,0;0,-u] := rfl

private theorem rot_twist {n : ℕ} (u : ZMod n) (hu : u*u = -1) :
    diagonal u hu * rotation n = (rotation n)⁻¹ * diagonal u hu := by
  apply Subtype.ext
  simp only [coe_mul,coe_inv,diagonal_val,rot_val,Matrix.adjugate_fin_two_of,
    Matrix.mul_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

private theorem trans_twist {n : ℕ} (u : ZMod n) (hu : u*u = -1) :
    diagonal u hu * translation n = (translation n)⁻¹ * diagonal u hu := by
  apply Subtype.ext
  simp only [coe_mul,coe_inv,diagonal_val,trans_val,Matrix.adjugate_fin_two_of,
    Matrix.mul_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

private theorem signed_directions {n : ℕ} (hn : 2 < n) :
    rotation n ≠ (rotation n)⁻¹ ∧ translation n ≠ (translation n)⁻¹ := by
  have h2 : (2:ZMod n) ≠ 0 := by
    intro h
    have hd := (ZMod.natCast_eq_zero_iff 2 n).mp h
    exact (Nat.not_dvd_of_pos_of_lt (by decide) hn) hd
  have h1 : (1:ZMod n) ≠ -1 := by
    intro h
    apply h2
    linear_combination h
  constructor
  · intro h
    apply h1
    have e := congrArg (fun x : SL(2,ZMod n) => x.val 0 1) h
    change (rotation n).val 0 1 = (rotation n).val.adjugate 0 1 at e
    rw [rot_val, Matrix.adjugate_fin_two_of] at e
    simpa using e.symm
  · intro h
    apply h1
    have e := congrArg (fun x : SL(2,ZMod n) => x.val 0 1) h
    change (translation n).val 0 1 = (translation n).val.adjugate 0 1 at e
    rw [trans_val, Matrix.adjugate_fin_two_of] at e
    simpa using e

/-- At every original modulus greater than two, the two-by-two diagonal
formed from a square root of minus one has a strict predecessor in each of
the four signed generating directions. -/
theorem four_neighbours {n D : ℕ} (hn : 2 < n) (u : ZMod n) (hu : u*u = -1)
    (word : HasWordOfLength n (diagonal u hu) D)
    (shortest : ∀ d, HasWordOfLength n (diagonal u hu) d → D ≤ d) :
    ∀ a ∈ generators n, ∃ d, D = d+1 ∧ HasWordOfLength n (diagonal u hu*a) d ∧
      ∀ e, HasWordOfLength n (diagonal u hu*a) e → d ≤ e := by
  let z := diagonal u hu
  have flipped (b : SL(2,ZMod n)) (h : z*b=b⁻¹*z) :
      z*b*z⁻¹=b⁻¹ ∧ z*b⁻¹*z⁻¹=(b⁻¹)⁻¹ := by
    have e : z*b*z⁻¹=b⁻¹ := by rw [h]; group
    refine ⟨e,?_⟩
    calc
      _ = (z*b*z⁻¹)⁻¹ := by group
      _ = _ := by rw [e]
  have rs := flipped (rotation n) (rot_twist u hu)
  have ts := flipped (translation n) (trans_twist u hu)
  obtain ⟨hs,ht⟩ := signed_directions hn
  apply marking_inverting_local_maximum word shortest _ hs ht
  intro a ha
  change a ∈ ({rotation n,(rotation n)⁻¹,translation n,(translation n)⁻¹} : Set _) at ha
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at ha
  rcases ha with rfl | rfl | rfl | rfl
  · exact rs.1
  · exact rs.2
  · exact ts.1
  · exact ts.2

end CayleyGrowth.DiagonalLocalMaximum

#print axioms CayleyGrowth.DiagonalLocalMaximum.four_neighbours
