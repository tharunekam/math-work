module
prelude
public import Init.Data.Nat.Lemmas
public import Init.Omega

@[expose] public section
namespace Erdos41.CubicIncrementRectangle

/-- Split a displaced forward gap across two rank intervals. All cross-pairs
then violate their cubic difference deadline simultaneously. -/
theorem rectangle_of_peak (a : Nat → Nat) (mono : ∀j k,j≤k → a j≤a k)
    (base i U V S : Nat) (fits : U+V≤S)
    (peak : (i+S)^3<a (base+U+i)-a (base+U)) :
    ∀u v,u≤U → v≤V →
      ((base+U+i+v)-(base+u))^3<a (base+U+i+v)-a (base+u) := by
  intro u v hu hv
  have top := mono (base+U+i) (base+U+i+v) (Nat.le_add_right _ _)
  have bot := mono (base+u) (base+U) (Nat.add_le_add_left hu base)
  have index : (base+U+i+v)-(base+u)≤i+S := by omega
  have power := Nat.pow_le_pow_left index 3
  omega

theorem square_of_peak (a : Nat → Nat) (mono : ∀j k,j≤k → a j≤a k)
    (base i S : Nat)
    (peak : (i+S)^3<a (base+S/2+i)-a (base+S/2)) :
    ∀u v,u≤S/2 → v≤S/2 →
      ((base+S/2+i+v)-(base+u))^3<a (base+S/2+i+v)-a (base+u) :=
  rectangle_of_peak a mono base i (S/2) (S/2) S (by omega) peak

end Erdos41.CubicIncrementRectangle
#print axioms Erdos41.CubicIncrementRectangle.rectangle_of_peak
#print axioms Erdos41.CubicIncrementRectangle.square_of_peak
