prelude
import PolarCell

namespace FleetHelpers.E486EnvelopeForms
open FleetHelpers.PolarCell

def form00 : Form := ⟨1914, -834, -246, 1326, 432, -432, 432, 0, 0, 0⟩
theorem nonnegative00 (x y z : Int) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    0 ≤ value form00 x y z := by
  refine sound _ ?_ _ _ _ hx hy hz
  unfold Valid form00
  decide

def form01 : Form := ⟨1914, -834, -246, 1326, 648, -648, 648, 0, 0, 0⟩
theorem nonnegative01 (x y z : Int) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    0 ≤ value form01 x y z := by
  refine sound _ ?_ _ _ _ hx hy hz
  unfold Valid form01
  decide

def form02 : Form := ⟨2562, -1050, -462, 1974, 648, -648, 648, 0, 0, 0⟩
theorem nonnegative02 (x y z : Int) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    0 ≤ value form02 x y z := by
  refine sound _ ?_ _ _ _ hx hy hz
  unfold Valid form02
  decide

def form03 : Form := ⟨2562, -1050, -462, 1974, 864, -864, 864, 0, 0, 0⟩
theorem nonnegative03 (x y z : Int) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    0 ≤ value form03 x y z := by
  refine sound _ ?_ _ _ _ hx hy hz
  unfold Valid form03
  decide

def form04 : Form := ⟨2562, -618, -138, 1974, 864, -648, 864, 0, 0, 0⟩
theorem nonnegative04 (x y z : Int) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    0 ≤ value form04 x y z := by
  refine sound _ ?_ _ _ _ hx hy hz
  unfold Valid form04
  decide

def form05 : Form := ⟨2562, -618, -138, 1974, 1080, -108, 972, 756, 648, 972⟩
theorem nonnegative05 (x y z : Int) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    0 ≤ value form05 x y z := by
  refine sound _ ?_ _ _ _ hx hy hz
  unfold Valid form05
  decide

def form06 : Form := ⟨2562, -186, 186, 1974, 864, -432, 864, 0, 0, 0⟩
theorem nonnegative06 (x y z : Int) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    0 ≤ value form06 x y z := by
  refine sound _ ?_ _ _ _ hx hy hz
  unfold Valid form06
  decide

def form07 : Form := ⟨2562, -186, 186, 1974, 1512, 432, 1296, 1512, 1296, 1944⟩
theorem nonnegative07 (x y z : Int) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    0 ≤ value form07 x y z := by
  refine sound _ ?_ _ _ _ hx hy hz
  unfold Valid form07
  decide

def form08 : Form := ⟨2562, 192, 510, 1974, 864, -216, 864, 0, 0, 0⟩
theorem nonnegative08 (x y z : Int) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    0 ≤ value form08 x y z := by
  refine sound _ ?_ _ _ _ hx hy hz
  unfold Valid form08
  decide

def form09 : Form := ⟨2562, 246, 510, 1974, 864, -216, 864, 0, 0, 0⟩
theorem nonnegative09 (x y z : Int) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    0 ≤ value form09 x y z := by
  refine sound _ ?_ _ _ _ hx hy hz
  unfold Valid form09
  decide

def form10 : Form := ⟨2562, 246, 564, 1974, 864, -216, 864, 0, 0, 0⟩
theorem nonnegative10 (x y z : Int) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    0 ≤ value form10 x y z := by
  refine sound _ ?_ _ _ _ hx hy hz
  unfold Valid form10
  decide

def e485Canonical : Form := ⟨3858, 246, 186, 1326, 864, -216, 432, 0, 0, 0⟩
theorem e485_nonnegative (x y z : Int) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    0 ≤ value e485Canonical x y z := by
  refine sound _ ?_ _ _ _ hx hy hz
  unfold Valid e485Canonical
  decide

end FleetHelpers.E486EnvelopeForms

#print axioms FleetHelpers.E486EnvelopeForms.nonnegative00
#print axioms FleetHelpers.E486EnvelopeForms.nonnegative01
#print axioms FleetHelpers.E486EnvelopeForms.nonnegative02
#print axioms FleetHelpers.E486EnvelopeForms.nonnegative03
#print axioms FleetHelpers.E486EnvelopeForms.nonnegative04
#print axioms FleetHelpers.E486EnvelopeForms.nonnegative05
#print axioms FleetHelpers.E486EnvelopeForms.nonnegative06
#print axioms FleetHelpers.E486EnvelopeForms.nonnegative07
#print axioms FleetHelpers.E486EnvelopeForms.nonnegative08
#print axioms FleetHelpers.E486EnvelopeForms.nonnegative09
#print axioms FleetHelpers.E486EnvelopeForms.nonnegative10
#print axioms FleetHelpers.E486EnvelopeForms.e485_nonnegative
