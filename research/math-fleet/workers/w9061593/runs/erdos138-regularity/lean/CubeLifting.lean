import Mathlib

namespace E138Regularity

open Finset

/-- A cube in the integer interval [0,M], recorded by its vertices. Along any
coordinate the edge difference is independent of the other coordinates. -/
def IntegerCube (s M : ℕ) :=
  {v : Finset (Fin s) → Fin (M+1) //
    ∀ J i, i ∉ J → (v (insert i J)).val + (v ∅).val = (v J).val + (v {i}).val}

noncomputable instance (s M : ℕ) : Fintype (IntegerCube s M) := by
  classical
  unfold IntegerCube
  infer_instance

abbrev CyclicParameters (s P : ℕ) := Fin (P+1) × (Fin s → Fin (P+1))

def vertex {s P : ℕ} (c : CyclicParameters s P) (J : Finset (Fin s)) : Fin (P+1) :=
  c.1 + ∑ i ∈ J, c.2 i

def SupportedCube (s P M : ℕ) :=
  {c : CyclicParameters s P // ∀ J, (vertex c J).val ≤ M}

noncomputable instance (s P M : ℕ) : Fintype (SupportedCube s P M) := by
  classical
  unfold SupportedCube
  infer_instance

private theorem vertex_face {s P : ℕ} (c : CyclicParameters s P) (J : Finset (Fin s))
    (i : Fin s) (hi : i ∉ J) :
    vertex c (insert i J) + vertex c ∅ = vertex c J + vertex c {i} := by
  simp only [vertex, sum_insert hi, sum_empty, add_zero, sum_singleton]
  abel

def liftCube {s P M : ℕ} (hp : 2*M < P+1) (c : SupportedCube s P M) : IntegerCube s M := by
  let v (J : Finset (Fin s)) : Fin (M+1) := ⟨(vertex c.val J).val, by have := c.property J; omega⟩
  refine ⟨v,fun J i hi => ?_⟩
  have h := congrArg Fin.val (vertex_face c.val J i hi)
  have ha := c.property (insert i J)
  have hb := c.property ∅
  have hc := c.property J
  have hd := c.property {i}
  simp only [Fin.val_add] at h
  rw [Nat.mod_eq_of_lt (show (vertex c.val (insert i J)).val + (vertex c.val ∅).val < P+1 by omega),
      Nat.mod_eq_of_lt (show (vertex c.val J).val + (vertex c.val {i}).val < P+1 by omega)] at h
  exact h

private def residue {s P M : ℕ} (hp : 2*M < P+1) (c : IntegerCube s M)
    (J : Finset (Fin s)) : Fin (P+1) :=
  ⟨(c.val J).val, by have := (c.val J).isLt; omega⟩

private def lowerParams {s P M : ℕ} (hp : 2*M < P+1) (c : IntegerCube s M) :
    CyclicParameters s P := (residue hp c ∅,fun i => residue hp c {i} - residue hp c ∅)

private theorem lower_vertex {s P M : ℕ} (hp : 2*M < P+1) (c : IntegerCube s M)
    (J : Finset (Fin s)) : vertex (lowerParams hp c) J = residue hp c J := by
  induction J using Finset.induction_on with
  | empty => simp [vertex, lowerParams]
  | @insert i J hi ih =>
    have face : residue hp c (insert i J) + residue hp c ∅ = residue hp c J + residue hp c {i} := by
      apply Fin.ext
      simp only [Fin.val_add, residue]
      rw [c.property J i hi]
    have h : vertex (lowerParams hp c) (insert i J) =
        vertex (lowerParams hp c) J + (residue hp c {i} - residue hp c ∅) := by
      simp only [vertex, lowerParams, sum_insert hi]
      abel
    rw [h, ih]
    apply add_right_cancel (b := residue hp c ∅)
    rw [face]
    abel

def lowerCube {s P M : ℕ} (hp : 2*M < P+1) (c : IntegerCube s M) : SupportedCube s P M := by
  refine ⟨lowerParams hp c,fun J => ?_⟩
  rw [lower_vertex]
  exact Nat.le_of_lt_succ (c.val J).isLt

/-- Reduction modulo a modulus exceeding twice the interval diameter is a
bijection on supported cubes, in every dimension. -/
def supportedEquivInteger {s P M : ℕ} (hp : 2*M < P+1) : SupportedCube s P M ≃ IntegerCube s M where
  toFun := liftCube hp
  invFun := lowerCube hp
  left_inv c := by
    apply Subtype.ext
    apply Prod.ext
    · apply Fin.ext
      simp [lowerCube, lowerParams, liftCube, residue, vertex]
    · funext i
      change residue hp (liftCube hp c) {i} - residue hp (liftCube hp c) ∅ = c.val.2 i
      have eqr (J : Finset (Fin s)) : residue hp (liftCube hp c) J = vertex c.val J := by rfl
      simp [eqr, vertex]
  right_inv c := by
    apply Subtype.ext
    funext J
    apply Fin.ext
    change (vertex (lowerParams hp c) J).val = (c.val J).val
    rw [lower_vertex]
    rfl

end E138Regularity
