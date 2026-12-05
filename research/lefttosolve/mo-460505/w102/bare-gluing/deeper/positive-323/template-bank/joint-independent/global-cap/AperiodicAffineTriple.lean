import Init

namespace W102.AperiodicAffineTriple

universe u v

/-- Two distinct planes containing a pair meet in a design line. -/
def IntersectsInLine {X : Type u}
    (isPlane isLine : (X → Prop) → Prop) : Prop :=
  ∀ (P Q : X → Prop) (a b : X),
    isPlane P → isPlane Q → P ≠ Q → a ≠ b →
    P a → Q a → P b → Q b →
    ∃ L, isLine L ∧ ∀ z, L z ↔ P z ∧ Q z

/-- The three points of a translation cycle lie on the common line of a plane
and its distinct pullback when the plane contains the full cycle. -/
theorem three_cycle_on_common_line {X : Type u}
    {isPlane isLine : (X → Prop) → Prop}
    (intersection : IntersectsInLine isPlane isLine)
    (P : X → Prop) (shift : X → X) (a b c : X)
    (hP : isPlane P) (hQ : isPlane (fun x => P (shift x)))
    (hdistinct : P ≠ fun x => P (shift x))
    (hab : a ≠ b) (ha : P a) (hb : P b) (hc : P c)
    (sab : shift a = b) (sbc : shift b = c) (sca : shift c = a) :
    ∃ L, isLine L ∧ L a ∧ L b ∧ L c := by
  have qa : P (shift a) := by rw [sab]; exact hb
  have qb : P (shift b) := by rw [sbc]; exact hc
  have qc : P (shift c) := by rw [sca]; exact ha
  obtain ⟨L, hL, on⟩ :=
    intersection P (fun x => P (shift x)) a b hP hQ hdistinct hab ha qa hb qb
  exact ⟨L, hL, (on a).2 ⟨ha, qa⟩, (on b).2 ⟨hb, qb⟩, (on c).2 ⟨hc, qc⟩⟩

abbrev Point (n : Nat) := Fin n → Fin 3

def zero (n : Nat) : Point n := fun _ => 0

def shift {n : Nat} (d x : Point n) : Point n := fun i => x i + d i

def total {n : Nat} (x y z : Point n) : Point n :=
  fun i => x i + y i + z i

private theorem shift_trit : ∀ a d : Fin 3, a + d + d + d = a := by decide

private theorem sum_trit : ∀ a d : Fin 3, a + (a+d) + (a+d+d) = 0 := by decide

private theorem cancel_trit : ∀ a d : Fin 3, a + d = a → d = 0 := by decide

theorem third_shift {n : Nat} (d x : Point n) :
    shift d (shift d (shift d x)) = x := by
  funext i
  exact shift_trit (x i) (d i)

theorem affine_triple_total {n : Nat} (d x : Point n) :
    total x (shift d x) (shift d (shift d x)) = zero n := by
  funext i
  exact sum_trit (x i) (d i)

/-- A nonzero translation whose full affine orbit lies in an aperiodic plane
has signed design label zero on its projective axis. The signed-line
hypothesis applies to every third point of a design line through the pair. -/
theorem affine_triple_forces_short {n : Nat} {Axis : Type v}
    {isPlane isLine : (Point n → Prop) → Prop}
    (intersection : IntersectsInLine isPlane isLine)
    (axis : Point n → Axis) (signed : Axis → Point n)
    (signed_line : ∀ (L : Point n → Prop) (a d c : Point n),
      isLine L → a ≠ shift d a → a ≠ c → shift d a ≠ c →
      L a → L (shift d a) → L c → signed (axis d) = total a (shift d a) c)
    (P : Point n → Prop) (d x : Point n) (hd : d ≠ zero n)
    (plane : isPlane P) (translated : isPlane (fun y => P (shift d y)))
    (aperiodic : P ≠ fun y => P (shift d y))
    (hx : P x) (hy : P (shift d x)) (hz : P (shift d (shift d x))) :
    signed (axis d) = zero n := by
  have hxy : x ≠ shift d x := by
    intro eq
    apply hd
    funext i
    exact cancel_trit (x i) (d i) (congrFun eq.symm i)
  have hthird := third_shift d x
  have hxz : x ≠ shift d (shift d x) := by
    intro eq
    apply hxy
    calc
      x = shift d (shift d (shift d x)) := hthird.symm
      _ = shift d x := congrArg (shift d) eq.symm
  have hyz : shift d x ≠ shift d (shift d x) := by
    intro eq
    apply hxz
    calc
      x = shift d (shift d (shift d x)) := hthird.symm
      _ = shift d (shift d x) := congrArg (shift d) eq.symm
  obtain ⟨L, isL, lx, ly, lz⟩ :=
    three_cycle_on_common_line intersection P (shift d) x (shift d x)
      (shift d (shift d x)) plane translated aperiodic hxy hx hy hz rfl rfl hthird
  exact (signed_line L x d (shift d (shift d x)) isL hxy hxz hyz lx ly lz).trans
    (affine_triple_total d x)

end W102.AperiodicAffineTriple
