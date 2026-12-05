import Mathlib

/-! The lines of an affine plane over a field of characteristic different from
two, together with all pairs through either of two added points. -/

namespace Erdos19Packing.AffineTwoHubs

/-- The same type serves as the set of points and the set of colors. -/
inductive Point (K : Type*) where
  | affine (x y : K)
  | z
  | w

private def pointEquiv (K : Type*) : Point K ≃ (K × K) ⊕ Bool where
  toFun
    | .affine x y => .inl (x,y)
    | .z => .inr false
    | .w => .inr true
  invFun
    | .inl (x,y) => .affine x y
    | .inr false => .z
    | .inr true => .w
  left_inv
    | .affine _ _ => rfl
    | .z => rfl
    | .w => rfl
  right_inv
    | .inl (_,_) => rfl
    | .inr false => rfl
    | .inr true => rfl

instance (K : Type*) [Fintype K] : Fintype (Point K) :=
  Fintype.ofEquiv ((K × K) ⊕ Bool) (pointEquiv K).symm

theorem card_points_and_colors (K : Type*) [Fintype K] :
    Fintype.card (Point K) = Fintype.card K ^ 2 + 2 := by
  rw [Fintype.card_congr (pointEquiv K), Fintype.card_sum, Fintype.card_prod,
    Fintype.card_bool, pow_two]

/-- A diagonal line is indexed by its horizontal intercept and nonzero slope. -/
inductive Block (K : Type*) [Zero K] where
  | horizontal (b : K)
  | vertical (a : K)
  | diagonal (u : K) (m : {a : K // a ≠ 0})
  | spokeZ (x y : K)
  | spokeW (x y : K)
  | hubs

variable {K : Type*} [Field K]

def Incident : Point K → Block K → Prop
  | .affine _ y, .horizontal b => y = b
  | .affine x _, .vertical a => x = a
  | .affine x y, .diagonal u m => y = m.val * (x - u)
  | .affine x y, .spokeZ a b => x = a ∧ y = b
  | .affine x y, .spokeW a b => x = a ∧ y = b
  | .z, .spokeZ _ _ => True
  | .w, .spokeW _ _ => True
  | .z, .hubs => True
  | .w, .hubs => True
  | _, _ => False

def color : Block K → Point K
  | .horizontal _ => .z
  | .vertical _ => .w
  | .diagonal u m => .affine u m.val
  | .spokeZ x y => .affine x y
  | .spokeW x y => .affine (x + 1) y
  | .hubs => .z

/-- Recover the block incident to a given point that carries a specified color,
with an arbitrary value when no such block exists. -/
private noncomputable def recover (p c : Point K) : Block K := by
  classical
  exact match p, c with
  | .z, .affine u v => .spokeZ u v
  | .w, .affine u v => .spokeW (u - 1) v
  | .affine _ y, .z => .horizontal y
  | .affine x _, .w => .vertical x
  | .affine x y, .affine u v =>
    if u = x ∧ v = y then .spokeZ x y
    else if u = x+1 ∧ v = y then .spokeW x y
    else if hv : v ≠ 0 then .diagonal u ⟨v,hv⟩ else .hubs
  | _, _ => .hubs

private theorem recover_incident (two : (2 : K) ≠ 0) (p : Point K) (A : Block K)
    (hit : Incident p A) : recover p (color A) = A := by
  classical
  cases A with
  | horizontal b => cases p <;> simp_all [Incident, color, recover]
  | vertical a => cases p <;> simp_all [Incident, color, recover]
  | spokeZ a b => cases p <;> simp_all [Incident, color, recover]
  | spokeW a b => cases p <;> simp_all [Incident, color, recover]
  | hubs => cases p <;> simp_all [Incident, color, recover]
  | diagonal u m =>
    cases p with
    | z => exact False.elim hit
    | w => exact False.elim hit
    | affine x y =>
      change y = m.val * (x-u) at hit
      have offZ : ¬ (u = x ∧ m.val = y) := by
        intro h
        exact m.property (by simpa only [h.1, sub_self, mul_zero] using h.2.trans hit)
      have offW : ¬ (u = x+1 ∧ m.val = y) := by
        intro h
        have diff : x - u = -1 := by rw [h.1]; ring
        have opposite : m.val = -m.val := by
          simpa only [diff, mul_neg_one] using h.2.trans hit
        have zero : (2:K) * m.val = 0 := calc
          (2:K) * m.val = m.val + m.val := two_mul _
          _ = m.val + -m.val := congrArg (fun a : K => m.val + a) opposite
          _ = 0 := add_neg_cancel _
        exact (mul_ne_zero two m.property) zero
      simp only [color, recover, if_neg offZ, if_neg offW, dif_pos m.property]

/-- Blocks of the same color through the same point coincide. This gives a
proper coloring for every finite odd-characteristic field with exactly as
many available colors as points. -/
theorem eq_of_incident_of_color_eq (two : (2 : K) ≠ 0) {p : Point K} {A B : Block K}
    (hpA : Incident p A) (hpB : Incident p B) (same : color A = color B) : A = B := by
  calc
    A = recover p (color A) := (recover_incident two p A hpA).symm
    _ = recover p (color B) := congrArg (recover p) same
    _ = B := recover_incident two p B hpB

end Erdos19Packing.AffineTwoHubs
