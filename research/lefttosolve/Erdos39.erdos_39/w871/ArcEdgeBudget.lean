module
prelude
public import ShiftedArcGeometry
public import Init.Data.Nat.Lemmas

public section

namespace Erdos39.ShiftedArcGeometry

private def triangle : Nat → Nat
  | 0 => 0
  | n+1 => triangle n + (n+1)

private theorem triangle_mono {a b : Nat} (h : a ≤ b) : triangle a ≤ triangle b := by
  induction b with
  | zero =>
    have hzero : a = 0 := by omega
    subst a
    exact Nat.le_refl _
  | succ b ih =>
    by_cases h' : a ≤ b
    · have := ih h'
      rw [triangle]
      omega
    · have : a = b+1 := by omega
      subst a
      exact Nat.le_refl _

private theorem triangle_formula (n : Nat) : triangle n = n*(n+1)/2 := by
  suffices 2*triangle n = n*(n+1) by omega
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [triangle, Nat.succ_mul, Nat.mul_succ] at *
    omega

/-- A bad edge across all origins is specified by its low-digit decrement
and its physical rank and origin. -/
structure BadEdge (p w d₀ : Int) where
  d : Int
  lower : d₀ ≤ d
  occurrence : Decrement p w d

private def row {p w d₀ : Int} (a : BadEdge p w d₀) : Nat := (w-1-a.d).toNat

private theorem row_lems {p w d₀ : Int} (a : BadEdge p w d₀) :
    w-1-a.d ≥ 0 ∧ row a < (w-d₀).toNat ∧
    (slot a.occurrence).val < row a+1 := by
  have hs := (slot a.occurrence).isLt
  have := a.lower
  unfold row
  omega

/-- The complete collection of disallowed (rank, origin) pairs injects into the
triangular budget, also when the arc is narrower than the minimum decrement. -/
def edgeCode {p w d₀ : Int} (a : BadEdge p w d₀) :
    Fin (((w-d₀).toNat * ((w-d₀).toNat+1))/2) := by
  refine ⟨triangle (row a) + (slot a.occurrence).val, ?_⟩
  obtain ⟨_,hr,hs⟩ := row_lems a
  have hmono := triangle_mono (show row a+1 ≤ (w-d₀).toNat by omega)
  rw [triangle] at hmono
  rw [← triangle_formula]
  omega

private theorem row_order {p w d₀ : Int} (a b : BadEdge p w d₀) (hab : row a < row b) :
    (edgeCode a).val < (edgeCode b).val := by
  have hmono := triangle_mono (show row a+1 ≤ row b by omega)
  rw [triangle] at hmono
  obtain ⟨_,_,ha⟩ := row_lems a
  change triangle (row a) + _ < triangle (row b) + _
  omega

theorem edgeCode_injective {p w d₀ : Int} (hp : p % 2 = 1)
    (a b : BadEdge p w d₀) (he : edgeCode a = edgeCode b) : a=b := by
  have hv := congrArg Fin.val he
  have hr : row a = row b := by
    by_cases h : row a < row b
    · have := row_order a b h; omega
    · by_cases h' : row b < row a
      · have := row_order b a h'; omega
      · omega
  have hda := (row_lems a).1
  have hdb := (row_lems b).1
  have hd : a.d=b.d := by unfold row at hr; omega
  cases a with
  | mk da la ea =>
    cases b with
    | mk db lb eb =>
      cases hd
      change triangle _ + (slot ea).val = triangle _ + (slot eb).val at hv
      have hs : slot ea = slot eb := Fin.eq_of_val_eq (Nat.add_left_cancel hv)
      have ha := slot_injective hp ea eb hs
      cases ha
      rfl

end Erdos39.ShiftedArcGeometry
