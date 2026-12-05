prelude
import Init.Core

/-! Slices of a mixed projective line through the zero cell of an additive
incidence table. The operation equations used below hold in every additive
commutative group. The conclusion gives membership equivalence and closure
under zero and subtraction, the additive subgroup criterion. -/
namespace Erdos104LatinLines

theorem mixed_line_fibres {G Point Line : Type}
    (zero : G) (add sub : G → G → G)
    (zeroAdd : ∀ x, add zero x = x) (addZero : ∀ x, add x zero = x)
    (subZero : ∀ x, sub x zero = x)
    (solveLeft : ∀ z y, add (sub z y) y = z)
    (solveRight : ∀ z x, add x (sub z x) = z)
    (onLine : Point → Line → Prop)
    (uniqueJoin : ∀ {p q l m}, p ≠ q → onLine p l → onLine q l →
      onLine p m → onLine q m → l = m)
    (a b d : G → Point) (cell : G → G → Line)
    (ab : ∀ x y, a x ≠ b y) (bd : ∀ y z, b y ≠ d z) (ad : ∀ x z, a x ≠ d z)
    (aCell : ∀ x y, onLine (a x) (cell x y))
    (bCell : ∀ x y, onLine (b y) (cell x y))
    (dCell : ∀ x y, onLine (d (add x y)) (cell x y))
    (l : Line) (a0 : onLine (a zero) l) (b0 : onLine (b zero) l) :
    (∀ x, onLine (a x) l ↔ onLine (d x) l) ∧
    (∀ y, onLine (b y) l ↔ onLine (d y) l) ∧
    onLine (d zero) l ∧
    (∀ x y, onLine (d x) l → onLine (d y) l → onLine (d (add x y)) l) ∧
    (∀ z y, onLine (d z) l → onLine (d y) l → onLine (d (sub z y)) l) := by
  have addClosed {x y} (ax : onLine (a x) l) (by' : onLine (b y) l) :
      onLine (d (add x y)) l := by
    have eq := uniqueJoin (ab x y) (aCell x y) (bCell x y) ax by'
    exact eq ▸ dCell x y
  have toRow {z y} (dz : onLine (d z) l) (by' : onLine (b y) l) :
      onLine (a (sub z y)) l := by
    have h := dCell (sub z y) y
    rw [solveLeft] at h
    have eq := uniqueJoin (bd y z) (bCell (sub z y) y) h by' dz
    exact eq ▸ aCell (sub z y) y
  have toColumn {z x} (dz : onLine (d z) l) (ax : onLine (a x) l) :
      onLine (b (sub z x)) l := by
    have h := dCell x (sub z x)
    rw [solveRight] at h
    have eq := uniqueJoin (ad x z) (aCell x (sub z x)) h ax dz
    exact eq ▸ bCell x (sub z x)
  have row (x) : onLine (a x) l ↔ onLine (d x) l :=
    ⟨fun h => addZero x ▸ addClosed h b0, fun h => subZero x ▸ toRow h b0⟩
  have col (y) : onLine (b y) l ↔ onLine (d y) l :=
    ⟨fun h => zeroAdd y ▸ addClosed a0 h, fun h => subZero y ▸ toColumn h a0⟩
  exact ⟨row, col, (row zero).mp a0,
    fun x y hx hy => addClosed ((row x).mpr hx) ((col y).mpr hy),
    fun z y hz hy => (row _).mp (toRow hz ((col y).mpr hy))⟩

end Erdos104LatinLines
