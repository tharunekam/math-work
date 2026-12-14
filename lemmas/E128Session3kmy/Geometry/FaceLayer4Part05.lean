import FaceLayer3
set_option maxRecDepth 100000
set_option maxHeartbeats 12000000

namespace W160ConcreteFan
open scoped BigOperators
open W160ClosedMesh W160FaceFan W160MeshNodes W160SpanBasis W160SpanIntegers W160IntegerNode
def basis672 : Fin 5 → U := ![1,30,56,64,69]
def fs672 : Fin 7 → H := ![1,16,15,4,13,10,23]
def ix672 : Fin 7 → Fin 2 := ![0,0,0,0,0,0,1]
def cb672 : Fin 2 → Fin 4 → U := ![basis488,basis492]
def children672 : Fin 2 → List (List U) := ![out488,out492]
def dd672 : H → ℕ := ![10,1,10,10,1,10,5,10,10,10,1,1,1,1,1,1,1,1,1,1,2,1,1,1]
def du672 : H → Fin 7 → ℕ := ![![0,2,3,0,1,0,0],![1,0,0,0,0,0,0],![0,0,1,0,1,0,0],![0,0,1,0,1,0,2],![0,0,0,1,0,0,0],![0,0,1,0,1,2,0],![5,0,0,0,1,1,0],![0,2,1,0,1,0,0],![10,0,3,0,1,2,0],![0,0,1,0,1,0,0],![0,0,0,0,0,1,0],![0,0,0,0,1,1,0],![0,0,0,0,0,0,0],![0,0,0,0,1,0,0],![0,0,0,0,0,0,0],![0,0,1,0,0,0,0],![0,1,0,0,0,0,0],![0,0,0,0,0,0,0],![0,0,0,0,0,0,0],![5,1,1,0,1,0,0],![0,2,3,0,1,0,0],![5,0,1,0,0,0,1],![0,0,0,0,0,0,0],![0,0,0,0,0,0,1]]
def kd672 : Fin 2 → Fin 5 → ℕ := ![![1,1,1,1,1],![1,1,1,1,1]]
def ka672 : Fin 2 → Fin 5 → ℤ := ![![0,0,1,0,0],![2,2,1,0,0]]
def ku672 : Fin 2 → Fin 5 → Fin 4 → ℤ := ![![![1,0,0,0],![0,1,0,0],![0,0,0,0],![0,0,1,0],![0,0,0,1]],![![0,3,-4,0],![0,0,-4,3],![0,0,0,0],![1,0,0,0],![0,1,0,0]]]
def out672 : List (List U) := output (56 : U) children672
theorem cover672 (w : X → ℝ) (hw : w ∈ space vertices basis672) (hv : good w) : Located chart out672 w := by
  apply W160IntegerNode.internal vertices rows basis672 (56 : U) fs672 ix672 cb672 children672 1 (![0,0,1,0,0] : Fin 5 → ℤ) (by decide +kernel) (vertices_ok _) (by decide +kernel)
    dd672 du672 (by decide +kernel) kd672 ka672 ku672 (by decide +kernel) (by decide +kernel) _ w hw hv
  intro j
  fin_cases j
  · exact cover488
  · exact cover492

def basis673 : Fin 5 → U := ![40,49,53,64,69]
def fs673 : Fin 7 → H := ![1,16,15,4,13,10,14]
def ix673 : Fin 7 → Fin 2 := ![0,0,0,0,0,1,0]
def cb673 : Fin 2 → Fin 4 → U := ![basis449,basis491]
def children673 : Fin 2 → List (List U) := ![out449,out491]
def dd673 : H → ℕ := ![15,1,10,10,1,10,15,15,10,10,1,1,1,1,1,1,1,1,1,1,1,1,1,1]
def du673 : H → Fin 7 → ℕ := ![![5,2,4,0,2,1,0],![1,0,0,0,0,0,0],![0,0,1,0,1,0,1],![0,0,1,0,1,0,1],![0,0,0,1,0,0,0],![0,0,1,0,1,2,1],![5,2,1,0,2,1,0],![5,2,1,0,2,1,0],![10,0,3,0,1,2,1],![0,0,1,0,1,0,1],![0,0,0,0,0,1,0],![0,0,0,0,1,1,0],![0,0,0,0,0,0,0],![0,0,0,0,1,0,0],![0,0,0,0,0,0,1],![0,0,1,0,0,0,0],![0,1,0,0,0,0,0],![0,0,0,0,0,0,0],![0,0,0,0,0,0,0],![5,1,1,0,1,0,0],![5,0,1,0,1,1,0],![5,0,1,0,0,0,0],![0,0,0,0,0,0,0],![0,0,0,0,0,0,0]]
def kd673 : Fin 2 → Fin 5 → ℕ := ![![1,1,1,1,1],![1,1,2,1,3]]
def ka673 : Fin 2 → Fin 5 → ℤ := ![![0,0,0,1,0],![1,0,1,1,1]]
def ku673 : Fin 2 → Fin 5 → Fin 4 → ℤ := ![![![1,0,0,0],![0,1,0,0],![0,0,1,0],![0,0,0,0],![0,0,0,1]],![![1,0,0,-1],![1,0,0,0],![0,2,0,-1],![0,0,0,0],![3,-4,4,-1]]]
def out673 : List (List U) := output (64 : U) children673
theorem cover673 (w : X → ℝ) (hw : w ∈ space vertices basis673) (hv : good w) : Located chart out673 w := by
  apply W160IntegerNode.internal vertices rows basis673 (64 : U) fs673 ix673 cb673 children673 1 (![0,0,0,1,0] : Fin 5 → ℤ) (by decide +kernel) (vertices_ok _) (by decide +kernel)
    dd673 du673 (by decide +kernel) kd673 ka673 ku673 (by decide +kernel) (by decide +kernel) _ w hw hv
  intro j
  fin_cases j
  · exact cover449
  · exact cover491

def basis674 : Fin 5 → U := ![11,15,18,20,63]
def fs674 : Fin 9 → H := ![0,19,21,16,5,3,18,13,10]
def ix674 : Fin 9 → Fin 3 := ![0,0,0,0,1,0,2,0,0]
def cb674 : Fin 3 → Fin 4 → U := ![basis319,basis477,basis486]
def children674 : Fin 3 → List (List U) := ![out319,out477,out486]
def dd674 : H → ℕ := ![1,15,5,1,5,1,15,15,5,5,1,1,1,1,1,1,1,1,1,1,1,1,1,1]
def du674 : H → Fin 9 → ℕ := ![![1,0,0,0,0,0,0,0,0],![0,1,0,1,0,0,0,1,1],![0,0,0,0,5,0,0,1,0],![0,0,0,0,0,1,0,0,0],![0,0,0,0,0,5,0,0,1],![0,0,0,0,1,0,0,0,0],![0,1,0,1,0,0,0,1,1],![0,1,0,1,0,0,0,1,1],![5,0,0,0,0,5,0,0,1],![0,0,0,0,5,0,0,1,0],![0,0,0,0,0,0,0,0,1],![0,0,0,0,0,0,0,0,0],![0,0,0,0,0,0,0,1,1],![0,0,0,0,0,0,0,1,0],![0,0,0,0,0,0,0,0,0],![0,0,0,0,5,5,0,0,0],![0,0,0,1,0,0,0,0,0],![0,0,0,0,0,0,0,0,0],![0,0,0,0,0,0,1,0,0],![0,1,0,0,0,0,0,0,0],![5,0,0,0,0,0,0,0,0],![0,0,1,0,0,0,0,0,0],![0,0,0,0,0,0,0,0,0],![0,0,0,0,0,0,0,0,0]]
def kd674 : Fin 3 → Fin 5 → ℕ := ![![1,1,1,1,2],![3,3,2,1,1],![1,1,2,1,1]]
def ka674 : Fin 3 → Fin 5 → ℤ := ![![0,0,0,0,1],![1,1,1,0,0],![0,1,1,0,0]]
def ku674 : Fin 3 → Fin 5 → Fin 4 → ℤ := ![![![1,0,0,0],![0,1,0,0],![0,0,1,0],![0,0,0,1],![-2,-1,0,4]],![![6,-2,0,-2],![0,4,0,-2],![2,0,1,-2],![1,0,0,0],![0,0,0,1]],![![1,0,0,0],![-2,4,0,-2],![0,2,1,-2],![0,1,0,0],![0,0,0,1]]]
def out674 : List (List U) := output (72 : U) children674
theorem cover674 (w : X → ℝ) (hw : w ∈ space vertices basis674) (hv : good w) : Located chart out674 w := by
  apply W160IntegerNode.internal vertices rows basis674 (72 : U) fs674 ix674 cb674 children674 1 (![2,1,0,-4,2] : Fin 5 → ℤ) (by decide +kernel) (vertices_ok _) (by decide +kernel)
    dd674 du674 (by decide +kernel) kd674 ka674 ku674 (by decide +kernel) (by decide +kernel) _ w hw hv
  intro j
  fin_cases j
  · exact cover319
  · exact cover477
  · exact cover486

def basis675 : Fin 5 → U := ![5,11,28,30,73]
def fs675 : Fin 6 → H := ![0,16,9,22,23,10]
def ix675 : Fin 6 → Fin 1 := ![0,0,0,0,0,0]
def cb675 : Fin 1 → Fin 4 → U := ![basis494]
def children675 : Fin 1 → List (List U) := ![out494]
def dd675 : H → ℕ := ![1,5,5,5,5,5,5,15,5,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]
def du675 : H → Fin 6 → ℕ := ![![1,0,0,0,0,0],![0,1,5,0,1,0],![0,0,5,1,0,0],![0,0,5,0,1,0],![0,0,5,0,1,1],![0,0,5,1,0,0],![0,1,5,0,1,0],![5,2,0,2,0,1],![5,0,5,0,1,1],![0,0,1,0,0,0],![0,0,0,0,0,1],![0,0,0,0,0,0],![0,0,0,0,0,1],![0,0,0,0,0,0],![0,0,0,0,0,0],![0,0,10,0,0,0],![0,1,0,0,0,0],![0,0,0,0,0,0],![0,0,0,0,0,0],![5,1,0,0,1,0],![5,0,0,1,0,0],![0,1,15,0,2,0],![0,0,0,1,0,0],![0,0,0,0,1,0]]
def kd675 : Fin 1 → Fin 5 → ℕ := ![![1,1,1,1,1]]
def ka675 : Fin 1 → Fin 5 → ℤ := ![![0,0,0,1,0]]
def ku675 : Fin 1 → Fin 5 → Fin 4 → ℤ := ![![![1,0,0,0],![0,1,0,0],![0,0,1,0],![0,0,0,0],![0,0,0,1]]]
def out675 : List (List U) := output (30 : U) children675
theorem cover675 (w : X → ℝ) (hw : w ∈ space vertices basis675) (hv : good w) : Located chart out675 w := by
  apply W160IntegerNode.internal vertices rows basis675 (30 : U) fs675 ix675 cb675 children675 1 (![0,0,0,1,0] : Fin 5 → ℤ) (by decide +kernel) (vertices_ok _) (by decide +kernel)
    dd675 du675 (by decide +kernel) kd675 ka675 ku675 (by decide +kernel) (by decide +kernel) _ w hw hv
  intro j
  fin_cases j
  · exact cover494

def basis676 : Fin 5 → U := ![5,11,28,31,49]
def fs676 : Fin 6 → H := ![0,16,15,22,14,10]
def ix676 : Fin 6 → Fin 2 := ![0,0,0,0,0,1]
def cb676 : Fin 2 → Fin 4 → U := ![basis485,basis495]
def children676 : Fin 2 → List (List U) := ![out485,out495]
def dd676 : H → ℕ := ![1,10,10,10,10,10,10,15,10,10,1,1,1,1,1,1,1,1,1,1,1,2,1,1]
def du676 : H → Fin 6 → ℕ := ![![1,0,0,0,0,0],![0,2,1,0,3,0],![0,0,1,2,1,0],![0,0,1,0,1,0],![0,0,1,0,1,2],![0,0,1,2,1,0],![0,2,1,0,1,0],![5,2,0,2,1,1],![10,0,1,0,3,2],![0,0,1,0,1,0],![0,0,0,0,0,1],![0,0,0,0,0,0],![0,0,0,0,0,1],![0,0,0,0,0,0],![0,0,0,0,1,0],![0,0,1,0,0,0],![0,1,0,0,0,0],![0,0,0,0,0,0],![0,0,0,0,0,0],![5,1,0,0,1,0],![5,0,0,1,1,0],![0,2,3,0,3,0],![0,0,0,1,0,0],![0,0,0,0,0,0]]
def kd676 : Fin 2 → Fin 5 → ℕ := ![![1,1,1,1,1],![1,1,1,3,1]]
def ka676 : Fin 2 → Fin 5 → ℤ := ![![1,0,0,0,0],![1,1,1,1,0]]
def ku676 : Fin 2 → Fin 5 → Fin 4 → ℤ := ![![![0,0,0,0],![1,0,0,0],![0,1,0,0],![0,0,1,0],![0,0,0,1]],![![0,0,0,0],![0,-1,1,0],![0,-1,0,1],![3,-1,0,0],![1,0,0,0]]]
def out676 : List (List U) := output (5 : U) children676
theorem cover676 (w : X → ℝ) (hw : w ∈ space vertices basis676) (hv : good w) : Located chart out676 w := by
  apply W160IntegerNode.internal vertices rows basis676 (5 : U) fs676 ix676 cb676 children676 1 (![1,0,0,0,0] : Fin 5 → ℤ) (by decide +kernel) (vertices_ok _) (by decide +kernel)
    dd676 du676 (by decide +kernel) kd676 ka676 ku676 (by decide +kernel) (by decide +kernel) _ w hw hv
  intro j
  fin_cases j
  · exact cover485
  · exact cover495

def basis677 : Fin 5 → U := ![5,11,20,28,63]
def fs677 : Fin 7 → H := ![0,16,5,15,22,13,10]
def ix677 : Fin 7 → Fin 2 := ![0,0,0,0,0,1,0]
def cb677 : Fin 2 → Fin 4 → U := ![basis486,basis494]
def children677 : Fin 2 → List (List U) := ![out486,out494]
def dd677 : H → ℕ := ![1,10,5,10,10,1,10,15,10,10,1,1,1,1,1,1,1,1,1,1,1,2,1,1]
def du677 : H → Fin 7 → ℕ := ![![1,0,0,0,0,0,0],![0,2,0,1,0,1,0],![0,0,5,0,0,1,0],![0,0,0,1,0,1,0],![0,0,0,1,0,1,2],![0,0,1,0,0,0,0],![0,2,0,1,0,1,0],![5,2,0,0,2,2,1],![10,0,0,1,0,1,2],![0,0,0,1,0,1,0],![0,0,0,0,0,0,1],![0,0,0,0,0,0,0],![0,0,0,0,0,1,1],![0,0,0,0,0,1,0],![0,0,0,0,0,0,0],![0,0,0,1,0,0,0],![0,1,0,0,0,0,0],![0,0,0,0,0,0,0],![0,0,0,0,0,0,0],![5,1,0,0,0,1,0],![5,0,0,0,1,0,0],![0,2,0,3,0,1,0],![0,0,0,0,1,0,0],![0,0,0,0,0,0,0]]
def kd677 : Fin 2 → Fin 5 → ℕ := ![![1,1,1,1,1],![1,1,4,1,4]]
def ka677 : Fin 2 → Fin 5 → ℤ := ![![2,0,0,0,0],![0,0,2,0,2]]
def ku677 : Fin 2 → Fin 5 → Fin 4 → ℤ := ![![![3,-4,0,0],![1,0,0,0],![0,1,0,0],![0,0,1,0],![0,0,0,1]],![![1,0,0,0],![0,1,0,0],![-1,3,0,0],![0,0,1,0],![-3,3,0,2]]]
def out677 : List (List U) := output (25 : U) children677
theorem cover677 (w : X → ℝ) (hw : w ∈ space vertices basis677) (hv : good w) : Located chart out677 w := by
  apply W160IntegerNode.internal vertices rows basis677 (25 : U) fs677 ix677 cb677 children677 2 (![1,-3,4,0,0] : Fin 5 → ℤ) (by decide +kernel) (vertices_ok _) (by decide +kernel)
    dd677 du677 (by decide +kernel) kd677 ka677 ku677 (by decide +kernel) (by decide +kernel) _ w hw hv
  intro j
  fin_cases j
  · exact cover486
  · exact cover494

def basis678 : Fin 5 → U := ![0,5,11,28,42]
def fs678 : Fin 8 → H := ![0,19,1,16,3,22,11,12]
def ix678 : Fin 8 → Fin 2 := ![0,0,0,0,0,0,0,1]
def cb678 : Fin 2 → Fin 4 → U := ![basis489,basis497]
def children678 : Fin 2 → List (List U) := ![out489,out497]
def dd678 : H → ℕ := ![1,1,5,1,5,5,5,15,5,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]
def du678 : H → Fin 8 → ℕ := ![![1,0,0,0,0,0,0,0],![0,0,1,0,0,0,0,0],![0,0,0,0,5,1,0,0],![0,0,0,0,1,0,0,0],![0,0,0,0,5,0,0,1],![0,0,0,0,5,1,1,0],![0,0,5,0,0,0,1,0],![5,0,0,2,0,2,0,1],![5,0,0,0,5,0,0,1],![0,0,0,0,1,0,0,0],![0,0,0,0,0,0,1,1],![0,0,0,0,0,0,1,0],![0,0,0,0,0,0,0,1],![0,0,0,0,0,0,0,0],![0,0,0,0,0,0,0,0],![0,0,0,0,10,0,0,0],![0,0,0,1,0,0,0,0],![0,0,0,0,0,0,0,0],![0,0,0,0,0,0,0,0],![0,1,0,0,0,0,0,0],![5,0,0,0,0,1,0,0],![0,0,5,0,10,0,0,0],![0,0,0,0,0,1,0,0],![0,0,0,0,0,0,0,0]]
def kd678 : Fin 2 → Fin 5 → ℕ := ![![1,1,1,1,1],![1,1,1,1,3]]
def ka678 : Fin 2 → Fin 5 → ℤ := ![![0,1,0,0,0],![1,1,1,1,2]]
def ku678 : Fin 2 → Fin 5 → Fin 4 → ℤ := ![![![1,0,0,0],![0,0,0,0],![0,1,0,0],![0,0,1,0],![0,0,0,1]],![![1,0,-1,0],![0,0,0,0],![0,0,-1,1],![1,-3,-1,3],![0,3,-2,0]]]
def out678 : List (List U) := output (5 : U) children678
theorem cover678 (w : X → ℝ) (hw : w ∈ space vertices basis678) (hv : good w) : Located chart out678 w := by
  apply W160IntegerNode.internal vertices rows basis678 (5 : U) fs678 ix678 cb678 children678 1 (![0,1,0,0,0] : Fin 5 → ℤ) (by decide +kernel) (vertices_ok _) (by decide +kernel)
    dd678 du678 (by decide +kernel) kd678 ka678 ku678 (by decide +kernel) (by decide +kernel) _ w hw hv
  intro j
  fin_cases j
  · exact cover489
  · exact cover497

def basis679 : Fin 5 → U := ![40,49,64,69,73]
def fs679 : Fin 6 → H := ![1,16,15,22,10,14]
def ix679 : Fin 6 → Fin 1 := ![0,0,0,0,0,0]
def cb679 : Fin 1 → Fin 4 → U := ![basis490]
def children679 : Fin 1 → List (List U) := ![out490]
def dd679 : H → ℕ := ![15,1,10,10,10,10,15,15,10,10,1,1,1,1,1,1,1,1,1,1,1,1,1,1]
def du679 : H → Fin 6 → ℕ := ![![5,2,4,3,1,0],![1,0,0,0,0,0],![0,0,1,2,0,1],![0,0,1,0,0,1],![0,0,1,0,0,1],![0,0,1,2,2,1],![5,2,1,0,1,0],![5,2,1,3,1,0],![10,0,3,2,2,1],![0,0,1,0,0,1],![0,0,0,0,1,0],![0,0,0,0,1,0],![0,0,0,0,0,0],![0,0,0,0,0,0],![0,0,0,0,0,1],![0,0,1,0,0,0],![0,1,0,0,0,0],![0,0,0,0,0,0],![0,0,0,0,0,0],![5,1,1,1,0,0],![5,0,1,2,1,0],![5,0,1,0,0,0],![0,0,0,1,0,0],![0,0,0,0,0,0]]
def kd679 : Fin 1 → Fin 5 → ℕ := ![![1,1,1,1,1]]
def ka679 : Fin 1 → Fin 5 → ℤ := ![![0,0,0,0,1]]
def ku679 : Fin 1 → Fin 5 → Fin 4 → ℤ := ![![![1,0,0,0],![0,1,0,0],![0,0,1,0],![0,0,0,1],![0,0,0,0]]]
def out679 : List (List U) := output (73 : U) children679
theorem cover679 (w : X → ℝ) (hw : w ∈ space vertices basis679) (hv : good w) : Located chart out679 w := by
  apply W160IntegerNode.internal vertices rows basis679 (73 : U) fs679 ix679 cb679 children679 1 (![0,0,0,0,1] : Fin 5 → ℤ) (by decide +kernel) (vertices_ok _) (by decide +kernel)
    dd679 du679 (by decide +kernel) kd679 ka679 ku679 (by decide +kernel) (by decide +kernel) _ w hw hv
  intro j
  fin_cases j
  · exact cover490

def basis680 : Fin 5 → U := ![15,16,24,35,63]
def fs680 : Fin 9 → H := ![0,21,16,5,15,3,22,18,12]
def ix680 : Fin 9 → Fin 3 := ![0,0,0,0,0,0,0,1,2]
def cb680 : Fin 3 → Fin 4 → U := ![basis453,basis496,basis498]
def children680 : Fin 3 → List (List U) := ![out453,out496,out498]
def dd680 : H → ℕ := ![1,15,5,1,1,1,15,15,1,10,1,1,1,1,1,1,1,1,1,1,1,1,1,1]
def du680 : H → Fin 9 → ℕ := ![![1,0,0,0,0,0,0,0,0],![0,1,2,0,0,0,0,0,1],![0,0,0,5,0,0,0,0,1],![0,0,0,0,0,1,0,0,0],![0,0,0,0,0,1,0,0,0],![0,0,0,1,0,0,0,0,0],![0,1,2,0,0,0,0,0,1],![0,1,2,0,0,0,3,0,1],![1,0,0,0,0,1,0,0,0],![0,0,0,0,1,0,0,1,1],![0,0,0,0,0,0,0,0,0],![0,0,0,0,0,0,0,0,0],![0,0,0,0,0,0,0,0,1],![0,0,0,0,0,0,0,0,1],![0,0,0,0,0,0,0,0,0],![0,0,0,0,1,0,0,0,0],![0,0,1,0,0,0,0,0,0],![0,0,0,0,0,0,0,0,0],![0,0,0,0,0,0,0,1,0],![0,1,1,0,0,0,1,0,0],![5,0,0,0,0,0,1,0,0],![0,1,0,0,0,0,0,0,0],![0,0,0,0,0,0,1,0,0],![0,0,0,0,0,0,0,0,0]]
def kd680 : Fin 3 → Fin 5 → ℕ := ![![1,1,1,1,1],![3,3,2,1,1],![1,3,2,1,2]]
def ka680 : Fin 3 → Fin 5 → ℤ := ![![0,0,0,1,0],![3,1,1,1,0],![1,3,2,1,1]]
def ku680 : Fin 3 → Fin 5 → Fin 4 → ℤ := ![![![1,0,0,0],![0,1,0,0],![0,0,1,0],![0,0,0,0],![0,0,0,1]],![![-2,4,1,-3],![2,0,1,-1],![0,2,0,-1],![0,0,0,0],![0,1,0,0]],![![0,0,1,-1],![-2,2,3,-3],![-1,0,3,-2],![0,0,0,0],![-1,0,3,-1]]]
def out680 : List (List U) := output (35 : U) children680
theorem cover680 (w : X → ℝ) (hw : w ∈ space vertices basis680) (hv : good w) : Located chart out680 w := by
  apply W160IntegerNode.internal vertices rows basis680 (35 : U) fs680 ix680 cb680 children680 1 (![0,0,0,1,0] : Fin 5 → ℤ) (by decide +kernel) (vertices_ok _) (by decide +kernel)
    dd680 du680 (by decide +kernel) kd680 ka680 ku680 (by decide +kernel) (by decide +kernel) _ w hw hv
  intro j
  fin_cases j
  · exact cover453
  · exact cover496
  · exact cover498

def basis681 : Fin 5 → U := ![71,72,73,75,77]
def out681 : List (List U) := [List.ofFn basis681]
theorem cover681 (w : X → ℝ) (hw : w ∈ space vertices basis681) (hv : good w) : Located chart out681 w :=
  terminal vertices rows basis681 (![11,18,22,4,16] : Fin 5 → H) (by decide +kernel) w hw hv

def basis682 : Fin 5 → U := ![8,36,37,55,56]
def fs682 : Fin 8 → H := ![16,1,21,17,18,3,14,23]
def ix682 : Fin 8 → Fin 3 := ![0,0,0,0,0,1,0,2]
def cb682 : Fin 3 → Fin 4 → U := ![basis481,basis499,basis500]
def children682 : Fin 3 → List (List U) := ![out481,out499,out500]
def dd682 : H → ℕ := ![5,1,5,1,1,5,10,5,5,5,1,1,1,1,1,1,1,1,1,1,1,1,1,1]
def du682 : H → Fin 8 → ℕ := ![![0,0,1,1,0,0,0,0],![0,1,0,0,0,0,0,0],![0,0,0,0,0,0,1,1],![0,0,0,0,0,1,0,0],![0,0,0,0,0,0,0,0],![0,0,0,0,0,0,1,1],![1,0,1,0,0,5,0,1],![0,0,1,1,0,0,0,0],![0,0,1,0,0,0,1,0],![0,0,0,1,0,0,1,1],![0,0,0,0,0,0,0,0],![0,0,0,0,0,5,0,0],![0,0,0,0,0,0,0,0],![0,0,0,0,0,5,0,0],![0,0,0,0,0,0,1,0],![0,0,0,0,0,0,0,0],![1,0,0,0,0,0,0,0],![0,0,0,1,0,0,0,0],![0,0,0,0,1,0,0,0],![0,0,2,1,0,0,0,0],![0,0,1,0,0,0,1,0],![0,0,1,0,0,0,0,0],![0,0,0,0,0,0,0,0],![0,0,0,0,0,0,0,1]]
def kd682 : Fin 3 → Fin 5 → ℕ := ![![1,1,1,1,1],![1,1,1,2,2],![1,1,1,1,2]]
def ka682 : Fin 3 → Fin 5 → ℤ := ![![1,1,2,0,0],![1,0,0,2,2],![1,0,1,0,1]]
def ku682 : Fin 3 → Fin 5 → Fin 4 → ℤ := ![![![0,0,0,0],![0,-2,2,0],![-2,-2,2,1],![1,0,0,0],![0,1,0,0]],![![0,0,0,0],![1,0,0,0],![0,1,0,0],![1,-2,1,0],![0,-1,0,1]],![![0,0,0,0],![1,0,0,0],![1,-2,0,1],![0,1,0,0],![-1,0,2,0]]]
def out682 : List (List U) := output (8 : U) children682
theorem cover682 (w : X → ℝ) (hw : w ∈ space vertices basis682) (hv : good w) : Located chart out682 w := by
  apply W160IntegerNode.internal vertices rows basis682 (8 : U) fs682 ix682 cb682 children682 1 (![1,0,0,0,0] : Fin 5 → ℤ) (by decide +kernel) (vertices_ok _) (by decide +kernel)
    dd682 du682 (by decide +kernel) kd682 ka682 ku682 (by decide +kernel) (by decide +kernel) _ w hw hv
  intro j
  fin_cases j
  · exact cover481
  · exact cover499
  · exact cover500

def basis683 : Fin 5 → U := ![9,24,25,35,63]
def fs683 : Fin 8 → H := ![0,16,20,17,18,22,15,2]
def ix683 : Fin 8 → Fin 3 := ![0,0,0,0,0,1,0,2]
def cb683 : Fin 3 → Fin 4 → U := ![basis476,basis501,basis502]
def children683 : Fin 3 → List (List U) := ![out476,out501,out502]
def dd683 : H → ℕ := ![1,5,1,5,5,1,5,10,5,10,1,1,1,1,1,1,1,1,1,1,1,1,1,1]
def du683 : H → Fin 8 → ℕ := ![![1,0,0,0,0,0,0,0],![0,0,1,0,1,0,0,0],![0,0,0,0,0,0,0,1],![0,0,0,0,0,1,1,0],![0,0,0,0,0,1,1,0],![0,0,0,0,0,0,0,0],![0,0,1,0,1,0,0,0],![0,1,1,0,0,1,0,5],![0,0,1,0,0,0,1,0],![0,0,0,1,1,0,1,5],![0,0,0,0,0,0,0,0],![0,0,0,0,0,0,0,0],![0,0,0,0,0,0,0,5],![0,0,0,0,0,0,0,5],![0,0,0,0,0,0,0,0],![0,0,0,0,0,0,1,0],![0,1,0,0,0,0,0,0],![0,0,0,1,0,0,0,0],![0,0,0,0,1,0,0,0],![0,0,2,0,1,0,0,0],![0,0,1,0,0,0,0,0],![0,0,1,0,0,0,1,0],![0,0,0,0,0,1,0,0],![0,0,0,0,0,0,0,0]]
def kd683 : Fin 3 → Fin 5 → ℕ := ![![1,1,1,1,1],![1,1,2,1,1],![1,2,2,1,2]]
def ka683 : Fin 3 → Fin 5 → ℤ := ![![1,0,0,0,0],![1,0,1,0,0],![1,2,2,1,1]]
def ku683 : Fin 3 → Fin 5 → Fin 4 → ℤ := ![![![0,0,0,0],![1,0,0,0],![0,1,0,0],![0,0,1,0],![0,0,0,1]],![![0,0,0,0],![1,0,0,0],![0,0,2,-1],![0,1,0,0],![0,0,1,0]],![![0,0,0,0],![1,-2,1,0],![0,-1,0,1],![0,-1,1,0],![1,-1,0,1]]]
def out683 : List (List U) := output (9 : U) children683
theorem cover683 (w : X → ℝ) (hw : w ∈ space vertices basis683) (hv : good w) : Located chart out683 w := by
  apply W160IntegerNode.internal vertices rows basis683 (9 : U) fs683 ix683 cb683 children683 1 (![1,0,0,0,0] : Fin 5 → ℤ) (by decide +kernel) (vertices_ok _) (by decide +kernel)
    dd683 du683 (by decide +kernel) kd683 ka683 ku683 (by decide +kernel) (by decide +kernel) _ w hw hv
  intro j
  fin_cases j
  · exact cover476
  · exact cover501
  · exact cover502

def basis684 : Fin 5 → U := ![35,37,72,76,77]
def out684 : List (List U) := [List.ofFn basis684]
theorem cover684 (w : X → ℝ) (hw : w ∈ space vertices basis684) (hv : good w) : Located chart out684 w :=
  terminal vertices rows basis684 (![12,23,15,17,21] : Fin 5 → H) (by decide +kernel) w hw hv

def basis685 : Fin 5 → U := ![18,23,28,61,72]
def fs685 : Fin 7 → H := ![19,20,21,17,5,4,13]
def ix685 : Fin 7 → Fin 2 := ![0,0,0,0,0,0,1]
def cb685 : Fin 2 → Fin 4 → U := ![basis384,basis505]
def children685 : Fin 2 → List (List U) := ![out384,out505]
def dd685 : H → ℕ := ![5,10,5,1,1,1,10,10,5,5,1,1,1,1,1,1,2,1,1,1,1,1,1,1]
def du685 : H → Fin 7 → ℕ := ![![0,1,0,1,0,0,0],![1,0,0,1,0,5,1],![0,0,0,0,5,0,1],![0,0,0,0,0,0,0],![0,0,0,0,0,1,0],![0,0,0,0,1,0,0],![1,0,0,1,0,5,1],![1,0,0,1,0,5,1],![0,1,0,0,0,5,0],![0,0,0,1,5,0,1],![0,0,0,0,0,5,0],![0,0,0,0,0,0,0],![0,0,0,0,0,5,1],![0,0,0,0,0,0,1],![0,0,0,0,0,0,0],![0,0,0,0,5,0,0],![1,0,0,3,0,5,1],![0,0,0,1,0,0,0],![0,0,0,1,5,0,1],![1,0,0,0,0,0,0],![0,1,0,0,0,0,0],![0,0,1,0,0,0,0],![0,0,0,0,0,0,0],![0,0,0,0,0,0,0]]
def kd685 : Fin 2 → Fin 5 → ℕ := ![![1,1,1,1,1],![1,2,1,1,1]]
def ka685 : Fin 2 → Fin 5 → ℤ := ![![0,0,1,0,0],![0,1,0,0,0]]
def ku685 : Fin 2 → Fin 5 → Fin 4 → ℤ := ![![![1,0,0,0],![0,1,0,0],![2,-2,0,0],![0,0,1,0],![0,0,0,1]],![![1,0,0,0],![2,-1,0,0],![0,1,0,0],![0,0,1,0],![0,0,0,1]]]
def out685 : List (List U) := output (35 : U) children685
theorem cover685 (w : X → ℝ) (hw : w ∈ space vertices basis685) (hv : good w) : Located chart out685 w := by
  apply W160IntegerNode.internal vertices rows basis685 (35 : U) fs685 ix685 cb685 children685 1 (![-2,2,1,0,0] : Fin 5 → ℤ) (by decide +kernel) (vertices_ok _) (by decide +kernel)
    dd685 du685 (by decide +kernel) kd685 ka685 ku685 (by decide +kernel) (by decide +kernel) _ w hw hv
  intro j
  fin_cases j
  · exact cover384
  · exact cover505

def basis686 : Fin 5 → U := ![7,35,66,71,72]
def fs686 : Fin 7 → H := ![1,21,18,17,5,3,12]
def ix686 : Fin 7 → Fin 2 := ![0,0,0,0,0,0,1]
def cb686 : Fin 2 → Fin 4 → U := ![basis503,basis506]
def children686 : Fin 2 → List (List U) := ![out503,out506]
def dd686 : H → ℕ := ![5,1,5,1,1,1,1,1,5,5,1,1,1,1,1,1,1,1,1,1,1,1,1,1]
def du686 : H → Fin 7 → ℕ := ![![0,1,0,1,5,0,0],![1,0,0,0,0,0,0],![0,0,0,0,5,0,1],![0,0,0,0,0,1,0],![0,0,0,0,0,0,0],![0,0,0,0,1,0,0],![1,0,0,0,0,1,0],![1,0,0,0,0,1,0],![0,1,0,0,5,0,0],![0,0,1,0,0,5,0],![0,0,0,0,0,0,0],![0,0,0,0,0,5,0],![0,0,0,0,0,0,1],![0,0,0,0,0,5,1],![0,0,0,0,0,0,0],![0,0,0,0,5,0,0],![5,0,0,1,0,0,0],![0,0,0,1,0,0,0],![0,0,1,0,0,0,0],![5,1,0,0,0,5,0],![0,1,0,0,5,0,0],![0,1,0,0,0,0,0],![0,0,0,0,0,0,0],![0,0,0,0,0,0,0]]
def kd686 : Fin 2 → Fin 5 → ℕ := ![![1,1,1,2,1],![1,1,1,1,1]]
def ka686 : Fin 2 → Fin 5 → ℤ := ![![1,0,1,1,0],![1,1,0,0,0]]
def ku686 : Fin 2 → Fin 5 → Fin 4 → ℤ := ![![![0,0,0,0],![1,0,0,0],![-1,0,1,0],![-1,1,0,1],![0,1,0,0]],![![0,0,0,0],![-1,0,0,1],![1,0,0,0],![0,1,0,0],![0,0,1,0]]]
def out686 : List (List U) := output (7 : U) children686
theorem cover686 (w : X → ℝ) (hw : w ∈ space vertices basis686) (hv : good w) : Located chart out686 w := by
  apply W160IntegerNode.internal vertices rows basis686 (7 : U) fs686 ix686 cb686 children686 1 (![1,0,0,0,0] : Fin 5 → ℤ) (by decide +kernel) (vertices_ok _) (by decide +kernel)
    dd686 du686 (by decide +kernel) kd686 ka686 ku686 (by decide +kernel) (by decide +kernel) _ w hw hv
  intro j
  fin_cases j
  · exact cover503
  · exact cover506

def basis687 : Fin 5 → U := ![8,37,56,66,71]
def fs687 : Fin 7 → H := ![1,21,18,17,15,3,23]
def ix687 : Fin 7 → Fin 2 := ![0,0,0,0,0,1,0]
def cb687 : Fin 2 → Fin 4 → U := ![basis483,basis504]
def children687 : Fin 2 → List (List U) := ![out483,out504]
def dd687 : H → ℕ := ![5,1,5,1,1,5,1,5,5,10,1,1,1,1,1,1,1,1,1,1,1,1,1,1]
def du687 : H → Fin 7 → ℕ := ![![0,1,0,1,1,0,0],![1,0,0,0,0,0,0],![0,0,0,0,1,0,1],![0,0,0,0,0,1,0],![0,0,0,0,0,0,0],![0,0,0,0,1,0,1],![1,0,0,0,0,1,0],![0,1,0,1,0,0,0],![0,1,0,0,1,0,0],![0,0,1,1,1,5,0],![0,0,0,0,0,0,0],![0,0,0,0,0,5,0],![0,0,0,0,0,0,0],![0,0,0,0,0,5,0],![0,0,0,0,0,0,0],![0,0,0,0,1,0,0],![5,0,0,1,0,0,0],![0,0,0,1,0,0,0],![0,0,1,0,0,0,0],![0,2,0,1,0,0,0],![0,1,0,0,1,0,0],![0,1,0,0,0,0,0],![0,0,0,0,0,0,0],![0,0,0,0,0,0,1]]
def kd687 : Fin 2 → Fin 5 → ℕ := ![![1,1,1,1,1],![1,1,2,1,2]]
def ka687 : Fin 2 → Fin 5 → ℤ := ![![0,0,0,1,0],![1,0,2,1,1]]
def ku687 : Fin 2 → Fin 5 → Fin 4 → ℤ := ![![![1,0,0,0],![0,1,0,0],![0,0,1,0],![0,0,0,0],![0,0,0,1]],![![1,0,-1,0],![1,0,0,0],![1,0,-2,1],![0,0,0,0],![0,1,-1,1]]]
def out687 : List (List U) := output (66 : U) children687
theorem cover687 (w : X → ℝ) (hw : w ∈ space vertices basis687) (hv : good w) : Located chart out687 w := by
  apply W160IntegerNode.internal vertices rows basis687 (66 : U) fs687 ix687 cb687 children687 1 (![0,0,0,1,0] : Fin 5 → ℤ) (by decide +kernel) (vertices_ok _) (by decide +kernel)
    dd687 du687 (by decide +kernel) kd687 ka687 ku687 (by decide +kernel) (by decide +kernel) _ w hw hv
  intro j
  fin_cases j
  · exact cover483
  · exact cover504

def basis688 : Fin 5 → U := ![35,72,73,76,77]
def out688 : List (List U) := [List.ofFn basis688]
theorem cover688 (w : X → ℝ) (hw : w ∈ space vertices basis688) (hv : good w) : Located chart out688 w :=
  terminal vertices rows basis688 (![12,15,22,17,21] : Fin 5 → H) (by decide +kernel) w hw hv

def basis689 : Fin 5 → U := ![5,18,19,28,61]
def fs689 : Fin 8 → H := ![0,19,20,21,17,22,15,4]
def ix689 : Fin 8 → Fin 3 := ![0,0,0,0,0,1,0,2]
def cb689 : Fin 3 → Fin 4 → U := ![basis454,basis505,basis508]
def children689 : Fin 3 → List (List U) := ![out454,out505,out508]
def dd689 : H → ℕ := ![1,5,5,1,1,5,5,10,10,5,1,1,1,1,1,1,1,1,1,1,1,1,1,1]
def du689 : H → Fin 8 → ℕ := ![![1,0,0,0,0,0,0,0],![0,0,0,1,1,0,0,0],![0,0,0,0,0,1,1,0],![0,0,0,0,0,0,0,0],![0,0,0,0,0,0,0,1],![0,0,0,0,0,1,1,0],![0,0,0,1,1,0,0,0],![0,1,0,0,1,1,0,5],![0,0,1,1,0,0,1,5],![0,0,0,0,1,0,1,0],![0,0,0,0,0,0,0,5],![0,0,0,0,0,0,0,0],![0,0,0,0,0,0,0,5],![0,0,0,0,0,0,0,0],![0,0,0,0,0,0,0,0],![0,0,0,0,0,0,1,0],![0,0,0,1,2,0,0,0],![0,0,0,0,1,0,0,0],![0,0,0,0,1,0,1,0],![0,1,0,0,0,0,0,0],![0,0,1,0,0,0,0,0],![0,0,0,1,0,0,0,0],![0,0,0,0,0,1,0,0],![0,0,0,0,0,0,0,0]]
def kd689 : Fin 3 → Fin 5 → ℕ := ![![1,1,1,1,1],![1,1,2,1,1],![1,2,2,1,2]]
def ka689 : Fin 3 → Fin 5 → ℤ := ![![1,0,0,0,0],![1,0,1,0,0],![1,2,2,1,1]]
def ku689 : Fin 3 → Fin 5 → Fin 4 → ℤ := ![![![0,0,0,0],![1,0,0,0],![0,1,0,0],![0,0,1,0],![0,0,0,1]],![![0,0,0,0],![1,0,0,0],![0,0,2,-1],![0,1,0,0],![0,0,1,0]],![![0,0,0,0],![1,-2,0,1],![0,-1,1,0],![0,-1,0,1],![1,-1,1,0]]]
def out689 : List (List U) := output (5 : U) children689
theorem cover689 (w : X → ℝ) (hw : w ∈ space vertices basis689) (hv : good w) : Located chart out689 w := by
  apply W160IntegerNode.internal vertices rows basis689 (5 : U) fs689 ix689 cb689 children689 1 (![1,0,0,0,0] : Fin 5 → ℤ) (by decide +kernel) (vertices_ok _) (by decide +kernel)
    dd689 du689 (by decide +kernel) kd689 ka689 ku689 (by decide +kernel) (by decide +kernel) _ w hw hv
  intro j
  fin_cases j
  · exact cover454
  · exact cover505
  · exact cover508

def basis690 : Fin 5 → U := ![15,24,35,63,67]
def fs690 : Fin 9 → H := ![19,16,20,21,18,17,5,3,12]
def ix690 : Fin 9 → Fin 3 := ![0,0,0,0,0,1,0,2,0]
def cb690 : Fin 3 → Fin 4 → U := ![basis473,basis493,basis503]
def children690 : Fin 3 → List (List U) := ![out473,out493,out503]
def dd690 : H → ℕ := ![5,15,5,1,1,1,15,15,5,5,1,1,1,1,1,1,1,1,1,1,1,1,1,1]
def du690 : H → Fin 9 → ℕ := ![![0,0,1,0,0,1,0,0,0],![1,1,0,0,0,0,0,0,1],![0,0,0,0,0,0,5,0,1],![0,0,0,0,0,0,0,1,0],![0,0,0,0,0,0,0,1,0],![0,0,0,0,0,0,1,0,0],![1,1,0,0,0,0,0,0,1],![1,1,0,0,0,0,0,0,1],![0,0,1,0,0,0,0,5,0],![0,0,0,0,1,0,0,5,0],![0,0,0,0,0,0,0,0,0],![0,0,0,0,0,0,0,0,0],![0,0,0,0,0,0,0,0,1],![0,0,0,0,0,0,0,0,1],![0,0,0,0,0,0,0,0,0],![0,0,0,0,0,0,5,5,0],![0,1,0,0,0,0,0,0,0],![0,0,0,0,0,1,0,0,0],![0,0,0,0,1,0,0,0,0],![1,0,0,0,0,0,0,0,0],![0,0,1,0,0,0,0,0,0],![0,0,0,1,0,0,0,0,0],![0,0,0,0,0,0,0,0,0],![0,0,0,0,0,0,0,0,0]]
def kd690 : Fin 3 → Fin 5 → ℕ := ![![1,2,1,2,1],![1,1,1,1,1],![3,2,1,2,1]]
def ka690 : Fin 3 → Fin 5 → ℤ := ![![0,1,0,2,1],![0,0,0,0,1],![1,1,0,1,1]]
def ku690 : Fin 3 → Fin 5 → Fin 4 → ℤ := ![![![1,0,0,0],![1,1,0,-1],![0,1,0,0],![-1,2,1,-2],![0,0,0,0]],![![1,0,0,0],![0,1,0,0],![0,0,1,0],![0,0,0,1],![0,0,0,0]],![![3,1,-1,-1],![2,0,-1,0],![1,0,0,0],![1,0,-1,1],![0,0,0,0]]]
def out690 : List (List U) := output (67 : U) children690
theorem cover690 (w : X → ℝ) (hw : w ∈ space vertices basis690) (hv : good w) : Located chart out690 w := by
  apply W160IntegerNode.internal vertices rows basis690 (67 : U) fs690 ix690 cb690 children690 1 (![0,0,0,0,1] : Fin 5 → ℤ) (by decide +kernel) (vertices_ok _) (by decide +kernel)
    dd690 du690 (by decide +kernel) kd690 ka690 ku690 (by decide +kernel) (by decide +kernel) _ w hw hv
  intro j
  fin_cases j
  · exact cover473
  · exact cover493
  · exact cover503

def basis691 : Fin 5 → U := ![67,68,72,73,74]
def fs691 : Fin 11 → H := ![1,19,16,20,21,18,17,2,15,3,22]
def ix691 : Fin 11 → Fin 4 := ![0,0,0,0,0,0,1,0,2,3,0]
def cb691 : Fin 4 → Fin 4 → U := ![basis474,basis498,basis507,basis508]
def children691 : Fin 4 → List (List U) := ![out474,out498,out507,out508]
def dd691 : H → ℕ := ![1,1,1,1,1,1,1,5,10,5,1,1,1,1,1,1,1,1,1,1,1,1,1,1]
def du691 : H → Fin 11 → ℕ := ![![1,0,0,0,0,0,0,1,0,1,0],![1,0,0,0,0,0,0,0,0,0,0],![0,0,0,0,0,0,0,1,0,0,0],![0,0,0,0,0,0,0,0,0,1,0],![0,0,0,0,0,0,0,0,0,1,0],![0,0,0,0,0,0,0,1,0,0,0],![1,0,0,0,0,0,0,0,0,0,0],![5,0,0,0,0,0,0,0,0,0,1],![0,0,0,1,1,0,0,0,1,0,0],![0,0,0,0,0,1,0,0,0,5,0],![0,0,0,0,0,0,0,0,0,0,0],![0,0,0,0,0,0,0,0,0,0,0],![0,0,0,0,0,0,0,0,0,0,0],![0,0,0,0,0,0,0,0,0,0,0],![0,0,0,0,0,0,0,0,0,0,0],![0,0,0,0,0,0,0,0,1,0,0],![0,0,1,0,0,0,0,0,0,0,0],![0,0,0,0,0,0,1,0,0,0,0],![0,0,0,0,0,1,0,0,0,0,0],![0,1,0,0,0,0,0,0,0,0,0],![0,0,0,1,0,0,0,0,0,0,0],![0,0,0,0,1,0,0,0,0,0,0],![0,0,0,0,0,0,0,0,0,0,1],![0,0,0,0,0,0,0,0,0,0,0]]
def kd691 : Fin 4 → Fin 5 → ℕ := ![![1,1,1,1,1],![1,1,1,1,1],![1,1,1,1,3],![1,1,1,1,3]]
def ka691 : Fin 4 → Fin 5 → ℤ := ![![1,0,0,0,0],![1,2,0,0,1],![1,0,1,0,2],![1,1,0,0,1]]
def ku691 : Fin 4 → Fin 5 → Fin 4 → ℤ := ![![![0,0,0,0],![1,0,0,0],![0,1,0,0],![0,0,1,0],![0,0,0,1]],![![0,0,0,0],![0,1,-3,1],![1,0,0,0],![0,1,0,0],![1,0,-2,1]],![![0,0,0,0],![1,0,0,0],![-1,1,1,-1],![0,1,0,0],![-1,1,3,-2]],![![0,0,0,0],![-1,1,1,-1],![1,0,0,0],![0,1,0,0],![1,0,2,-1]]]
def out691 : List (List U) := output (67 : U) children691
theorem cover691 (w : X → ℝ) (hw : w ∈ space vertices basis691) (hv : good w) : Located chart out691 w := by
  apply W160IntegerNode.internal vertices rows basis691 (67 : U) fs691 ix691 cb691 children691 1 (![1,0,0,0,0] : Fin 5 → ℤ) (by decide +kernel) (vertices_ok _) (by decide +kernel)
    dd691 du691 (by decide +kernel) kd691 ka691 ku691 (by decide +kernel) (by decide +kernel) _ w hw hv
  intro j
  fin_cases j
  · exact cover474
  · exact cover498
  · exact cover507
  · exact cover508

end W160ConcreteFan
