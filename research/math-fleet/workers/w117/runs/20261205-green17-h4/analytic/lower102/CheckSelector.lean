import LowerClass
namespace Green17Lower102
theorem collapse (known : ∀ p ∈ patterns, Denied p p)
    (classified : ∀ x y z : Nat, x<17 → y<17 → z<17 → entry x y z = true)
    (x y z : Nat) (hx : x<17) (hy : y<17) (hz : z<17) :
    Denied [x,17+y,34+z] [x,17+y,34+z] :=
  denied_of_entry x (17+y) (34+z) ((which x)[17*y+z]?.getD 0) (classified x y z hx hy hz) known
#print axioms collapse
end Green17Lower102
