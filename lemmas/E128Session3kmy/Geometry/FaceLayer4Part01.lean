import FaceLayer3
set_option maxRecDepth 100000
set_option maxHeartbeats 12000000

namespace W160ConcreteFan
open scoped BigOperators
open W160ClosedMesh W160FaceFan W160MeshNodes W160SpanBasis W160SpanIntegers W160IntegerNode
def basis547 : Fin 5 → U := ![5,11,12,13,38]
def fs547 : Fin 7 → H := ![0,16,15,23,20,1,10]
def ix547 : Fin 7 → Fin 2 := ![0,0,0,0,0,0,1]
def cb547 : Fin 2 → Fin 4 → U := ![basis363,basis364]
def children547 : Fin 2 → List (List U) := ![out363,out364]
def dd547 : H → ℕ := ![1,1,15,5,5,15,1,15,15,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]
def du547 : H → Fin 7 → ℕ := ![![1,0,0,0,0,0,0],![0,0,0,0,0,1,0],![0,0,0,1,2,0,1],![5,0,0,1,0,5,0],![5,0,0,1,0,5,1],![0,0,0,1,2,0,1],![0,0,0,0,0,1,0],![0,3,0,1,2,0,1],![0,0,3,2,1,0,2],![1,0,0,0,0,1,0],![0,0,0,0,0,0,1],![0,0,0,0,0,0,0],![0,0,0,0,0,0,1],![0,0,0,0,0,0,0],![0,0,0,0,0,0,0],![0,0,1,0,0,0,0],![0,1,0,0,0,0,0],![5,1,0,1,0,0,0],![0,0,0,0,0,0,0],![0,0,0,0,0,0,0],![0,0,0,0,1,0,0],![0,0,1,1,0,5,0],![0,1,0,1,1,0,0],![0,0,0,1,0,0,0]]
def kd547 : Fin 2 → Fin 5 → ℕ := ![![1,1,1,1,1],![1,3,3,3,1]]
def ka547 : Fin 2 → Fin 5 → ℤ := ![![1,0,0,0,0],![1,3,3,1,0]]
def ku547 : Fin 2 → Fin 5 → Fin 4 → ℤ := ![![![0,0,0,0],![1,0,0,0],![0,1,0,0],![0,0,1,0],![0,0,0,1]],![![0,0,0,0],![4,-6,2,0],![4,-6,0,2],![4,-2,0,0],![1,0,0,0]]]
def out547 : List (List U) := output (5 : U) children547
theorem cover547 (w : X → ℝ) (hw : w ∈ space vertices basis547) (hv : good w) : Located chart out547 w := by
  apply W160IntegerNode.internal vertices rows basis547 (5 : U) fs547 ix547 cb547 children547 1 (![1,0,0,0,0] : Fin 5 → ℤ) (by decide +kernel) (vertices_ok _) (by decide +kernel)
    dd547 du547 (by decide +kernel) kd547 ka547 ku547 (by decide +kernel) (by decide +kernel) _ w hw hv
  intro j
  fin_cases j
  · exact cover363
  · exact cover364

def basis548 : Fin 5 → U := ![8,43,51,65,68]
def fs548 : Fin 6 → H := ![15,2,22,10,14,23]
def ix548 : Fin 6 → Fin 1 := ![0,0,0,0,0,0]
def cb548 : Fin 1 → Fin 4 → U := ![basis365]
def children548 : Fin 1 → List (List U) := ![out365]
def dd548 : H → ℕ := ![10,1,1,5,10,10,10,10,10,5,1,2,1,1,1,1,1,2,1,1,1,1,1,1]
def du548 : H → Fin 6 → ℕ := ![![3,0,2,1,1,0],![0,0,0,0,0,0],![0,1,0,0,0,0],![1,0,1,0,2,1],![1,0,2,1,1,0],![1,0,0,1,1,2],![1,0,0,1,1,2],![1,0,2,1,1,0],![1,0,0,1,1,0],![2,0,1,0,2,1],![0,0,0,1,0,0],![1,0,0,1,3,2],![0,0,0,0,0,0],![0,5,0,0,1,0],![0,0,0,0,1,0],![1,0,0,0,0,0],![1,0,1,1,0,0],![3,0,4,1,3,0],![1,0,0,0,0,1],![0,0,0,0,0,0],![0,0,0,0,0,0],![0,0,0,0,0,0],![0,0,1,0,0,0],![0,0,0,0,0,1]]
def kd548 : Fin 1 → Fin 5 → ℕ := ![![1,1,1,1,1]]
def ka548 : Fin 1 → Fin 5 → ℤ := ![![0,0,0,0,1]]
def ku548 : Fin 1 → Fin 5 → Fin 4 → ℤ := ![![![1,0,0,0],![0,1,0,0],![0,0,1,0],![0,0,0,1],![0,0,0,0]]]
def out548 : List (List U) := output (68 : U) children548
theorem cover548 (w : X → ℝ) (hw : w ∈ space vertices basis548) (hv : good w) : Located chart out548 w := by
  apply W160IntegerNode.internal vertices rows basis548 (68 : U) fs548 ix548 cb548 children548 1 (![0,0,0,0,1] : Fin 5 → ℤ) (by decide +kernel) (vertices_ok _) (by decide +kernel)
    dd548 du548 (by decide +kernel) kd548 ka548 ku548 (by decide +kernel) (by decide +kernel) _ w hw hv
  intro j
  fin_cases j
  · exact cover365

def basis549 : Fin 5 → U := ![7,9,43,47,66]
def fs549 : Fin 6 → H := ![16,15,22,19,12,14]
def ix549 : Fin 6 → Fin 1 := ![0,0,0,0,0,0]
def cb549 : Fin 1 → Fin 4 → U := ![basis368]
def children549 : Fin 1 → List (List U) := ![out368]
def dd549 : H → ℕ := ![10,1,10,5,10,10,10,10,10,5,1,2,1,2,1,1,1,2,1,1,1,1,1,1]
def du549 : H → Fin 6 → ℕ := ![![2,1,0,0,0,1],![0,0,0,0,0,0],![0,1,0,0,2,1],![1,0,0,0,1,2],![0,1,2,0,0,1],![0,1,0,0,0,1],![0,1,0,2,0,1],![1,0,1,1,1,1],![0,1,0,0,0,1],![1,1,0,0,1,2],![0,0,0,0,0,0],![0,1,0,2,0,3],![0,0,0,0,1,0],![0,1,0,2,2,3],![0,0,0,0,0,1],![0,1,0,0,0,0],![1,0,0,0,0,0],![2,1,2,0,0,3],![0,1,0,0,0,0],![0,0,0,1,0,0],![0,0,0,0,0,0],![0,0,0,0,0,0],![0,0,1,0,0,0],![0,0,0,0,0,0]]
def kd549 : Fin 1 → Fin 5 → ℕ := ![![1,1,1,1,1]]
def ka549 : Fin 1 → Fin 5 → ℤ := ![![0,0,1,0,0]]
def ku549 : Fin 1 → Fin 5 → Fin 4 → ℤ := ![![![1,0,0,0],![0,1,0,0],![0,0,0,0],![0,0,1,0],![0,0,0,1]]]
def out549 : List (List U) := output (43 : U) children549
theorem cover549 (w : X → ℝ) (hw : w ∈ space vertices basis549) (hv : good w) : Located chart out549 w := by
  apply W160IntegerNode.internal vertices rows basis549 (43 : U) fs549 ix549 cb549 children549 1 (![0,0,1,0,0] : Fin 5 → ℤ) (by decide +kernel) (vertices_ok _) (by decide +kernel)
    dd549 du549 (by decide +kernel) kd549 ka549 ku549 (by decide +kernel) (by decide +kernel) _ w hw hv
  intro j
  fin_cases j
  · exact cover368

def basis550 : Fin 5 → U := ![0,6,7,9,47]
def fs550 : Fin 8 → H := ![0,16,15,2,22,19,10,12]
def ix550 : Fin 8 → Fin 3 := ![0,0,0,0,0,0,1,2]
def cb550 : Fin 3 → Fin 4 → U := ![basis343,basis368,basis369]
def children550 : Fin 3 → List (List U) := ![out343,out368,out369]
def dd550 : H → ℕ := ![1,1,1,10,10,10,10,15,10,1,1,2,1,1,1,1,1,1,1,1,1,1,1,1]
def du550 : H → Fin 8 → ℕ := ![![1,0,0,0,0,0,0,0],![0,0,0,0,0,0,0,0],![0,0,0,1,0,0,0,0],![5,0,0,5,1,1,0,0],![0,0,1,0,2,0,1,0],![0,0,1,0,0,0,1,0],![0,0,1,0,0,2,1,0],![5,0,0,0,2,2,1,1],![0,0,1,0,0,0,1,0],![1,0,0,1,0,0,0,0],![0,0,0,0,0,0,1,0],![0,0,1,0,0,2,1,0],![0,0,0,0,0,0,0,1],![0,0,0,5,0,1,0,0],![0,0,0,0,0,0,0,0],![0,0,1,0,0,0,0,0],![0,1,0,0,0,0,0,0],![5,0,0,0,1,0,0,0],![0,0,1,0,0,0,0,0],![0,0,0,0,0,1,0,0],![0,0,0,0,0,0,0,0],![0,0,0,0,0,0,0,0],![0,0,0,0,1,0,0,0],![0,0,0,0,0,0,0,0]]
def kd550 : Fin 3 → Fin 5 → ℕ := ![![1,1,1,1,1],![1,4,1,1,1],![1,1,1,1,3]]
def ka550 : Fin 3 → Fin 5 → ℤ := ![![1,0,0,0,0],![1,1,0,0,0],![1,1,1,1,2]]
def ku550 : Fin 3 → Fin 5 → Fin 4 → ℤ := ![![![0,0,0,0],![1,0,0,0],![0,1,0,0],![0,0,1,0],![0,0,0,1]],![![0,0,0,0],![1,0,3,-1],![1,0,0,0],![0,1,0,0],![0,0,1,0]],![![0,0,0,0],![-3,0,0,3],![-4,1,0,3],![-4,0,1,3],![-8,0,0,9]]]
def out550 : List (List U) := output (0 : U) children550
theorem cover550 (w : X → ℝ) (hw : w ∈ space vertices basis550) (hv : good w) : Located chart out550 w := by
  apply W160IntegerNode.internal vertices rows basis550 (0 : U) fs550 ix550 cb550 children550 1 (![1,0,0,0,0] : Fin 5 → ℤ) (by decide +kernel) (vertices_ok _) (by decide +kernel)
    dd550 du550 (by decide +kernel) kd550 ka550 ku550 (by decide +kernel) (by decide +kernel) _ w hw hv
  intro j
  fin_cases j
  · exact cover343
  · exact cover368
  · exact cover369

def basis551 : Fin 5 → U := ![43,52,65,66,68]
def fs551 : Fin 6 → H := ![15,2,22,19,10,14]
def ix551 : Fin 6 → Fin 1 := ![0,0,0,0,0,0]
def cb551 : Fin 1 → Fin 4 → U := ![basis366]
def children551 : Fin 1 → List (List U) := ![out366]
def dd551 : H → ℕ := ![10,1,1,5,10,10,10,10,10,5,1,2,1,1,1,1,1,2,1,1,1,1,1,1]
def du551 : H → Fin 6 → ℕ := ![![3,0,2,2,1,1],![0,0,0,0,0,0],![0,1,0,0,0,0],![1,0,1,1,0,2],![1,0,2,0,1,1],![1,0,0,0,1,1],![1,0,0,2,1,1],![1,0,2,2,1,1],![1,0,0,0,1,1],![2,0,1,1,0,2],![0,0,0,0,1,0],![1,0,0,2,1,3],![0,0,0,0,0,0],![0,5,0,1,0,1],![0,0,0,0,0,1],![1,0,0,0,0,0],![1,0,1,1,1,0],![3,0,4,2,1,3],![1,0,0,0,0,0],![0,0,0,1,0,0],![0,0,0,0,0,0],![0,0,0,0,0,0],![0,0,1,0,0,0],![0,0,0,0,0,0]]
def kd551 : Fin 1 → Fin 5 → ℕ := ![![1,1,1,1,1]]
def ka551 : Fin 1 → Fin 5 → ℤ := ![![0,0,0,1,0]]
def ku551 : Fin 1 → Fin 5 → Fin 4 → ℤ := ![![![1,0,0,0],![0,1,0,0],![0,0,1,0],![0,0,0,0],![0,0,0,1]]]
def out551 : List (List U) := output (66 : U) children551
theorem cover551 (w : X → ℝ) (hw : w ∈ space vertices basis551) (hv : good w) : Located chart out551 w := by
  apply W160IntegerNode.internal vertices rows basis551 (66 : U) fs551 ix551 cb551 children551 1 (![0,0,0,1,0] : Fin 5 → ℤ) (by decide +kernel) (vertices_ok _) (by decide +kernel)
    dd551 du551 (by decide +kernel) kd551 ka551 ku551 (by decide +kernel) (by decide +kernel) _ w hw hv
  intro j
  fin_cases j
  · exact cover366

def basis552 : Fin 5 → U := ![53,55,56,64,71]
def fs552 : Fin 6 → H := ![15,16,17,10,23,14]
def ix552 : Fin 6 → Fin 1 := ![0,0,0,0,0,0]
def cb552 : Fin 1 → Fin 4 → U := ![basis370]
def children552 : Fin 1 → List (List U) := ![out370]
def dd552 : H → ℕ := ![5,1,5,5,1,5,5,5,5,5,1,1,1,1,1,1,1,1,1,1,1,1,1,1]
def du552 : H → Fin 6 → ℕ := ![![2,1,0,0,1,1],![0,0,0,0,0,0],![1,0,0,0,1,1],![1,0,1,0,2,1],![0,0,0,0,0,0],![1,0,0,1,1,1],![1,1,0,0,2,1],![1,1,0,0,1,1],![2,0,0,1,1,1],![1,0,1,0,1,1],![0,0,0,1,0,0],![1,1,0,0,2,2],![0,0,0,0,0,0],![1,0,1,0,2,1],![0,0,0,0,0,1],![1,0,0,0,0,0],![0,1,0,0,0,0],![0,0,1,0,0,0],![0,0,0,0,0,0],![2,1,0,0,2,1],![2,0,0,1,1,1],![1,0,0,0,1,0],![0,0,0,0,0,0],![0,0,0,0,1,0]]
def kd552 : Fin 1 → Fin 5 → ℕ := ![![1,1,1,1,1]]
def ka552 : Fin 1 → Fin 5 → ℤ := ![![0,0,1,0,0]]
def ku552 : Fin 1 → Fin 5 → Fin 4 → ℤ := ![![![1,0,0,0],![0,1,0,0],![0,0,0,0],![0,0,1,0],![0,0,0,1]]]
def out552 : List (List U) := output (56 : U) children552
theorem cover552 (w : X → ℝ) (hw : w ∈ space vertices basis552) (hv : good w) : Located chart out552 w := by
  apply W160IntegerNode.internal vertices rows basis552 (56 : U) fs552 ix552 cb552 children552 1 (![0,0,1,0,0] : Fin 5 → ℤ) (by decide +kernel) (vertices_ok _) (by decide +kernel)
    dd552 du552 (by decide +kernel) kd552 ka552 ku552 (by decide +kernel) (by decide +kernel) _ w hw hv
  intro j
  fin_cases j
  · exact cover370

def basis553 : Fin 5 → U := ![2,3,5,6,40]
def fs553 : Fin 6 → H := ![0,18,21,14,13,22]
def ix553 : Fin 6 → Fin 1 := ![0,0,0,0,0,0]
def cb553 : Fin 1 → Fin 4 → U := ![basis376]
def children553 : Fin 1 → List (List U) := ![out376]
def dd553 : H → ℕ := ![1,1,5,10,10,10,10,10,10,5,2,2,1,1,1,1,1,1,1,1,1,1,1,1]
def du553 : H → Fin 6 → ℕ := ![![1,0,0,0,0,0],![0,0,0,0,0,0],![5,0,0,0,1,1],![0,0,1,1,1,0],![0,0,3,1,1,2],![10,0,1,3,1,2],![0,0,1,1,1,0],![0,0,1,1,1,2],![10,0,3,3,1,2],![5,0,0,0,1,0],![0,0,3,3,1,2],![0,0,1,3,1,0],![0,0,1,0,1,1],![0,0,0,0,1,0],![0,0,0,1,0,0],![0,1,1,0,0,0],![0,0,0,0,0,0],![0,0,0,0,0,0],![0,1,0,0,0,0],![0,0,0,0,0,0],![5,0,0,1,0,1],![0,0,1,0,0,0],![0,0,0,0,0,1],![0,0,0,0,0,0]]
def kd553 : Fin 1 → Fin 5 → ℕ := ![![1,1,1,1,1]]
def ka553 : Fin 1 → Fin 5 → ℤ := ![![0,0,1,0,0]]
def ku553 : Fin 1 → Fin 5 → Fin 4 → ℤ := ![![![1,0,0,0],![0,1,0,0],![0,0,0,0],![0,0,1,0],![0,0,0,1]]]
def out553 : List (List U) := output (5 : U) children553
theorem cover553 (w : X → ℝ) (hw : w ∈ space vertices basis553) (hv : good w) : Located chart out553 w := by
  apply W160IntegerNode.internal vertices rows basis553 (5 : U) fs553 ix553 cb553 children553 1 (![0,0,1,0,0] : Fin 5 → ℤ) (by decide +kernel) (vertices_ok _) (by decide +kernel)
    dd553 du553 (by decide +kernel) kd553 ka553 ku553 (by decide +kernel) (by decide +kernel) _ w hw hv
  intro j
  fin_cases j
  · exact cover376

def basis554 : Fin 5 → U := ![1,8,41,46,72]
def out554 : List (List U) := [List.ofFn basis554]
theorem cover554 (w : X → ℝ) (hw : w ∈ space vertices basis554) (hv : good w) : Located chart out554 w :=
  terminal vertices rows basis554 (![21,13,16,22,15] : Fin 5 → H) (by decide +kernel) w hw hv

def basis555 : Fin 5 → U := ![5,6,9,15,47]
def fs555 : Fin 7 → H := ![0,20,17,11,1,22,10]
def ix555 : Fin 7 → Fin 1 := ![0,0,0,0,0,0,0]
def cb555 : Fin 1 → Fin 4 → U := ![basis377]
def children555 : Fin 1 → List (List U) := ![out377]
def dd555 : H → ℕ := ![1,1,5,5,5,5,5,5,5,5,1,1,1,1,1,1,1,1,1,1,1,1,1,1]
def du555 : H → Fin 7 → ℕ := ![![1,0,0,0,0,0,0],![0,0,0,0,1,0,0],![5,0,1,1,20,0,1],![0,0,1,1,5,0,0],![0,0,1,0,5,0,1],![5,0,0,0,5,0,1],![0,0,0,1,5,0,0],![0,0,1,0,5,0,1],![5,0,0,0,5,0,1],![5,0,1,2,20,0,0],![0,0,0,0,0,0,1],![0,0,0,1,0,0,0],![0,0,1,1,15,0,1],![0,0,1,2,15,0,0],![0,0,0,0,0,0,0],![5,0,0,1,10,0,0],![0,0,0,0,0,0,0],![0,0,1,0,0,0,0],![5,0,0,1,15,0,0],![0,0,0,0,0,0,0],![0,1,0,0,0,0,0],![0,0,0,0,0,0,0],![0,0,0,0,0,1,0],![0,0,0,0,0,0,0]]
def kd555 : Fin 1 → Fin 5 → ℕ := ![![1,1,1,1,1]]
def ka555 : Fin 1 → Fin 5 → ℤ := ![![0,0,0,1,0]]
def ku555 : Fin 1 → Fin 5 → Fin 4 → ℤ := ![![![1,0,0,0],![0,1,0,0],![0,0,1,0],![0,0,0,0],![0,0,0,1]]]
def out555 : List (List U) := output (15 : U) children555
theorem cover555 (w : X → ℝ) (hw : w ∈ space vertices basis555) (hv : good w) : Located chart out555 w := by
  apply W160IntegerNode.internal vertices rows basis555 (15 : U) fs555 ix555 cb555 children555 1 (![0,0,0,1,0] : Fin 5 → ℤ) (by decide +kernel) (vertices_ok _) (by decide +kernel)
    dd555 du555 (by decide +kernel) kd555 ka555 ku555 (by decide +kernel) (by decide +kernel) _ w hw hv
  intro j
  fin_cases j
  · exact cover377

def basis556 : Fin 5 → U := ![2,4,5,6,40]
def fs556 : Fin 10 → H := ![0,20,15,17,14,22,13,10,6,12]
def ix556 : Fin 10 → Fin 3 := ![0,1,2,0,0,0,0,0,0,0]
def cb556 : Fin 3 → Fin 4 → U := ![basis309,basis344,basis347]
def children556 : Fin 3 → List (List U) := ![out309,out344,out347]
def dd556 : H → ℕ := ![1,1,5,5,15,5,1,15,5,5,1,1,1,1,1,1,1,1,1,1,1,1,1,1]
def du556 : H → Fin 10 → ℕ := ![![1,0,0,0,0,0,0,0,0,0],![0,0,0,0,0,0,0,0,0,0],![5,0,0,0,0,0,0,0,0,1],![0,0,0,1,0,0,0,0,5,0],![0,0,0,1,0,1,0,1,0,1],![5,0,0,0,0,0,0,1,0,0],![0,0,0,0,0,0,0,0,1,0],![0,0,0,1,0,1,0,1,0,1],![5,0,0,0,0,0,0,1,0,0],![5,0,0,0,0,0,1,0,0,0],![0,0,0,0,0,0,0,1,0,0],![0,0,0,0,1,0,0,0,5,0],![0,0,0,0,0,0,0,0,0,1],![0,0,0,0,0,0,1,0,0,0],![0,0,0,0,1,0,0,0,0,0],![0,0,1,0,0,0,0,0,0,0],![0,0,0,0,0,0,0,0,0,0],![0,0,0,1,0,0,0,0,0,0],![0,0,1,0,0,0,0,0,0,0],![0,0,0,0,0,0,0,0,0,0],![0,1,0,0,0,0,0,0,0,0],![0,0,0,0,0,0,0,0,0,0],![0,0,0,0,0,1,0,0,0,0],![0,0,0,0,0,0,0,0,0,0]]
def kd556 : Fin 3 → Fin 5 → ℕ := ![![1,1,1,1,3],![2,1,1,1,1],![1,1,1,2,1]]
def ka556 : Fin 3 → Fin 5 → ℤ := ![![0,0,0,0,1],![1,0,1,0,1],![0,0,0,1,0]]
def ku556 : Fin 3 → Fin 5 → Fin 4 → ℤ := ![![![1,0,0,0],![0,1,0,0],![0,0,1,0],![0,0,0,1],![4,0,0,-2]],![![6,-2,0,-3],![1,0,0,0],![4,-2,1,-3],![0,1,0,0],![4,-2,0,-2]],![![1,0,0,0],![0,1,0,0],![0,0,1,0],![4,0,0,-3],![0,0,0,1]]]
def out556 : List (List U) := output (72 : U) children556
theorem cover556 (w : X → ℝ) (hw : w ∈ space vertices basis556) (hv : good w) : Located chart out556 w := by
  apply W160IntegerNode.internal vertices rows basis556 (72 : U) fs556 ix556 cb556 children556 1 (![-4,0,0,2,3] : Fin 5 → ℤ) (by decide +kernel) (vertices_ok _) (by decide +kernel)
    dd556 du556 (by decide +kernel) kd556 ka556 ku556 (by decide +kernel) (by decide +kernel) _ w hw hv
  intro j
  fin_cases j
  · exact cover309
  · exact cover344
  · exact cover347

def basis557 : Fin 5 → U := ![5,9,15,17,39]
def fs557 : Fin 7 → H := ![0,15,23,17,1,13,10]
def ix557 : Fin 7 → Fin 1 := ![0,0,0,0,0,0,0]
def cb557 : Fin 1 → Fin 4 → U := ![basis381]
def children557 : Fin 1 → List (List U) := ![out381]
def dd557 : H → ℕ := ![1,1,5,15,15,5,1,15,5,5,1,1,1,1,1,1,1,1,1,1,1,1,1,1]
def du557 : H → Fin 7 → ℕ := ![![1,0,0,0,0,0,0],![0,0,0,0,1,0,0],![5,0,1,0,5,1,1],![0,0,1,2,0,1,0],![0,0,1,2,0,1,3],![5,0,1,0,5,0,1],![0,0,0,0,1,0,0],![0,0,1,2,0,1,3],![5,0,0,0,5,0,1],![5,0,0,0,5,1,0],![0,0,0,0,0,0,1],![0,0,0,0,0,0,0],![0,0,0,0,0,1,1],![0,0,0,0,0,1,0],![0,0,0,0,0,0,0],![0,1,0,0,0,0,0],![0,0,0,0,0,0,0],![0,0,0,1,0,0,0],![5,0,0,0,15,0,0],![0,0,0,0,0,0,0],![5,0,1,0,0,0,1],![0,0,0,0,0,0,0],![0,0,1,1,0,0,1],![0,0,1,0,0,0,0]]
def kd557 : Fin 1 → Fin 5 → ℕ := ![![1,1,1,1,1]]
def ka557 : Fin 1 → Fin 5 → ℤ := ![![1,0,0,0,0]]
def ku557 : Fin 1 → Fin 5 → Fin 4 → ℤ := ![![![0,0,0,0],![1,0,0,0],![0,1,0,0],![0,0,1,0],![0,0,0,1]]]
def out557 : List (List U) := output (5 : U) children557
theorem cover557 (w : X → ℝ) (hw : w ∈ space vertices basis557) (hv : good w) : Located chart out557 w := by
  apply W160IntegerNode.internal vertices rows basis557 (5 : U) fs557 ix557 cb557 children557 1 (![1,0,0,0,0] : Fin 5 → ℤ) (by decide +kernel) (vertices_ok _) (by decide +kernel)
    dd557 du557 (by decide +kernel) kd557 ka557 ku557 (by decide +kernel) (by decide +kernel) _ w hw hv
  intro j
  fin_cases j
  · exact cover381

def basis558 : Fin 5 → U := ![5,39,46,59,72]
def out558 : List (List U) := [List.ofFn basis558]
theorem cover558 (w : X → ℝ) (hw : w ∈ space vertices basis558) (hv : good w) : Located chart out558 w :=
  terminal vertices rows basis558 (![12,1,11,17,15] : Fin 5 → H) (by decide +kernel) w hw hv

def basis559 : Fin 5 → U := ![5,6,8,9,46]
def fs559 : Fin 10 → H := ![0,20,15,17,22,23,6,13,12,10]
def ix559 : Fin 10 → Fin 3 := ![0,0,0,0,0,0,1,2,0,0]
def cb559 : Fin 3 → Fin 4 → U := ![basis377,basis380,basis382]
def children559 : Fin 3 → List (List U) := ![out377,out380,out382]
def dd559 : H → ℕ := ![1,1,5,5,5,5,1,5,5,5,1,1,1,1,1,1,1,1,1,1,1,1,1,1]
def du559 : H → Fin 10 → ℕ := ![![1,0,0,0,0,0,0,0,0,0],![0,0,0,0,0,0,0,0,0,0],![5,0,0,1,0,0,5,0,0,1],![0,0,0,1,0,0,5,0,0,0],![0,0,0,1,0,0,0,0,0,1],![5,0,0,0,0,1,0,0,0,1],![0,0,0,0,0,0,1,0,0,0],![0,0,0,1,0,0,0,0,0,1],![5,0,0,0,0,0,0,0,0,1],![5,0,0,0,0,0,0,1,0,0],![0,0,0,0,0,0,0,0,0,1],![0,0,0,0,0,0,5,0,0,0],![0,0,0,0,0,0,0,0,1,0],![0,0,0,0,0,0,0,1,0,0],![0,0,0,0,0,0,0,0,0,0],![0,0,1,0,0,0,0,0,0,0],![0,0,0,0,0,0,0,0,0,0],![0,0,0,1,0,0,0,0,0,0],![5,0,0,0,0,0,5,0,0,0],![0,0,0,0,0,0,0,0,0,0],![0,1,0,0,0,0,0,0,0,0],![0,0,0,0,0,0,0,0,0,0],![0,0,0,0,1,0,0,0,0,0],![0,0,0,0,0,1,0,0,0,0]]
def kd559 : Fin 3 → Fin 5 → ℕ := ![![1,1,1,1,3],![1,2,1,1,3],![1,2,1,1,1]]
def ka559 : Fin 3 → Fin 5 → ℤ := ![![0,0,1,0,2],![0,1,1,0,1],![0,2,1,1,0]]
def ku559 : Fin 3 → Fin 5 → Fin 4 → ℤ := ![![![1,0,0,0],![0,1,0,0],![0,0,0,0],![0,0,1,0],![3,-4,-1,3]],![![1,0,0,0],![1,1,-2,1],![0,0,0,0],![0,1,0,0],![1,-1,2,0]],![![1,0,0,0],![2,-3,0,1],![0,0,0,0],![1,-3,2,0],![0,1,0,0]]]
def out559 : List (List U) := output (8 : U) children559
theorem cover559 (w : X → ℝ) (hw : w ∈ space vertices basis559) (hv : good w) : Located chart out559 w := by
  apply W160IntegerNode.internal vertices rows basis559 (8 : U) fs559 ix559 cb559 children559 1 (![0,0,1,0,0] : Fin 5 → ℤ) (by decide +kernel) (vertices_ok _) (by decide +kernel)
    dd559 du559 (by decide +kernel) kd559 ka559 ku559 (by decide +kernel) (by decide +kernel) _ w hw hv
  intro j
  fin_cases j
  · exact cover377
  · exact cover380
  · exact cover382

def basis560 : Fin 5 → U := ![5,40,46,54,72]
def fs560 : Fin 6 → H := ![15,17,23,14,6,12]
def ix560 : Fin 6 → Fin 1 := ![0,0,0,0,0,0]
def cb560 : Fin 1 → Fin 4 → U := ![basis383]
def children560 : Fin 1 → List (List U) := ![out383]
def dd560 : H → ℕ := ![5,1,5,5,5,5,1,5,5,5,1,1,1,1,1,1,1,1,1,1,1,1,1,1]
def du560 : H → Fin 6 → ℕ := ![![1,1,0,0,5,0],![0,0,0,0,0,0],![1,1,1,0,5,1],![0,1,0,0,5,0],![0,1,0,0,5,1],![1,2,0,0,20,1],![0,0,0,0,1,0],![0,1,0,0,5,1],![1,1,0,1,10,1],![1,1,0,0,5,0],![0,0,0,1,5,1],![0,0,0,1,5,0],![0,0,0,0,0,1],![0,0,0,0,0,0],![0,0,0,1,0,0],![1,0,0,0,0,0],![0,0,0,0,0,0],![0,1,0,0,0,0],![1,0,1,0,0,0],![0,0,0,0,0,0],![1,2,0,0,15,1],![0,0,0,0,0,0],![0,1,1,0,0,1],![0,0,1,0,0,0]]
def kd560 : Fin 1 → Fin 5 → ℕ := ![![1,1,1,1,1]]
def ka560 : Fin 1 → Fin 5 → ℤ := ![![1,0,0,0,0]]
def ku560 : Fin 1 → Fin 5 → Fin 4 → ℤ := ![![![0,0,0,0],![1,0,0,0],![0,1,0,0],![0,0,1,0],![0,0,0,1]]]
def out560 : List (List U) := output (5 : U) children560
theorem cover560 (w : X → ℝ) (hw : w ∈ space vertices basis560) (hv : good w) : Located chart out560 w := by
  apply W160IntegerNode.internal vertices rows basis560 (5 : U) fs560 ix560 cb560 children560 1 (![1,0,0,0,0] : Fin 5 → ℤ) (by decide +kernel) (vertices_ok _) (by decide +kernel)
    dd560 du560 (by decide +kernel) kd560 ka560 ku560 (by decide +kernel) (by decide +kernel) _ w hw hv
  intro j
  fin_cases j
  · exact cover383

def basis561 : Fin 5 → U := ![5,9,54,59,72]
def fs561 : Fin 6 → H := ![15,23,11,13,10,12]
def ix561 : Fin 6 → Fin 1 := ![0,0,0,0,0,0]
def cb561 : Fin 1 → Fin 4 → U := ![basis379]
def children561 : Fin 1 → List (List U) := ![out379]
def dd561 : H → ℕ := ![5,1,5,5,5,5,1,5,5,5,1,1,1,1,1,1,1,1,1,1,1,1,1,1]
def du561 : H → Fin 6 → ℕ := ![![1,1,1,0,0,0],![0,0,0,0,0,0],![1,2,1,0,0,1],![0,1,1,1,0,0],![0,1,1,0,0,1],![1,2,1,0,1,0],![0,0,0,0,0,0],![0,1,1,0,0,1],![1,1,1,0,1,0],![1,1,1,1,0,0],![0,0,0,0,1,0],![0,0,1,0,0,0],![0,0,0,0,0,1],![0,0,0,1,0,0],![0,0,1,0,0,0],![1,0,0,0,0,0],![0,0,0,0,0,0],![0,1,1,1,0,0],![1,1,0,0,0,0],![0,0,0,0,0,0],![1,2,1,0,1,0],![0,0,0,0,0,0],![0,2,1,0,0,1],![0,1,0,0,0,0]]
def kd561 : Fin 1 → Fin 5 → ℕ := ![![1,1,1,1,1]]
def ka561 : Fin 1 → Fin 5 → ℤ := ![![0,0,0,1,0]]
def ku561 : Fin 1 → Fin 5 → Fin 4 → ℤ := ![![![1,0,0,0],![0,1,0,0],![0,0,1,0],![0,0,0,0],![0,0,0,1]]]
def out561 : List (List U) := output (59 : U) children561
theorem cover561 (w : X → ℝ) (hw : w ∈ space vertices basis561) (hv : good w) : Located chart out561 w := by
  apply W160IntegerNode.internal vertices rows basis561 (59 : U) fs561 ix561 cb561 children561 1 (![0,0,0,1,0] : Fin 5 → ℤ) (by decide +kernel) (vertices_ok _) (by decide +kernel)
    dd561 du561 (by decide +kernel) kd561 ka561 ku561 (by decide +kernel) (by decide +kernel) _ w hw hv
  intro j
  fin_cases j
  · exact cover379

def basis562 : Fin 5 → U := ![5,18,19,23,61]
def fs562 : Fin 6 → H := ![0,20,17,13,22,21]
def ix562 : Fin 6 → Fin 1 := ![0,0,0,0,0,0]
def cb562 : Fin 1 → Fin 4 → U := ![basis385]
def children562 : Fin 1 → List (List U) := ![out385]
def dd562 : H → ℕ := ![1,5,5,1,5,5,5,5,5,5,1,1,1,1,1,1,1,1,1,1,1,1,1,1]
def du562 : H → Fin 6 → ℕ := ![![1,0,0,0,0,0],![0,0,1,1,0,1],![5,0,0,2,1,1],![0,0,0,0,0,0],![0,0,1,1,1,2],![5,0,0,1,1,1],![0,0,1,1,0,1],![0,0,1,1,1,1],![5,0,0,1,1,2],![5,0,1,2,0,1],![0,0,1,1,1,2],![0,0,0,0,0,0],![0,0,1,2,1,2],![0,0,0,1,0,0],![0,0,0,0,0,0],![5,0,0,1,0,1],![0,0,2,1,0,1],![0,0,1,0,0,0],![5,0,1,2,0,1],![0,0,0,0,0,0],![0,1,0,0,0,0],![0,0,0,0,0,1],![0,0,0,0,1,0],![0,0,0,0,0,0]]
def kd562 : Fin 1 → Fin 5 → ℕ := ![![1,1,1,1,1]]
def ka562 : Fin 1 → Fin 5 → ℤ := ![![0,1,0,0,0]]
def ku562 : Fin 1 → Fin 5 → Fin 4 → ℤ := ![![![1,0,0,0],![0,0,0,0],![0,1,0,0],![0,0,1,0],![0,0,0,1]]]
def out562 : List (List U) := output (18 : U) children562
theorem cover562 (w : X → ℝ) (hw : w ∈ space vertices basis562) (hv : good w) : Located chart out562 w := by
  apply W160IntegerNode.internal vertices rows basis562 (18 : U) fs562 ix562 cb562 children562 1 (![0,1,0,0,0] : Fin 5 → ℤ) (by decide +kernel) (vertices_ok _) (by decide +kernel)
    dd562 du562 (by decide +kernel) kd562 ka562 ku562 (by decide +kernel) (by decide +kernel) _ w hw hv
  intro j
  fin_cases j
  · exact cover385

def basis563 : Fin 5 → U := ![5,19,23,32,61]
def fs563 : Fin 6 → H := ![0,20,17,14,13,22]
def ix563 : Fin 6 → Fin 1 := ![0,0,0,0,0,0]
def cb563 : Fin 1 → Fin 4 → U := ![basis386]
def children563 : Fin 1 → List (List U) := ![out386]
def dd563 : H → ℕ := ![1,5,5,1,5,5,5,5,5,5,1,1,1,1,1,1,1,1,1,1,1,1,1,1]
def du563 : H → Fin 6 → ℕ := ![![1,0,0,0,0,0],![0,0,1,1,1,0],![5,0,0,1,2,1],![0,0,0,0,0,0],![0,0,1,0,1,1],![5,0,0,1,1,1],![0,0,1,0,1,0],![0,0,1,0,1,1],![5,0,0,1,1,1],![5,0,1,1,2,0],![0,0,1,0,1,1],![0,0,0,0,0,0],![0,0,1,0,2,1],![0,0,0,0,1,0],![0,0,0,1,0,0],![5,0,0,0,1,0],![0,0,2,0,1,0],![0,0,1,0,0,0],![5,0,1,1,2,0],![0,0,0,0,0,0],![0,1,0,0,0,0],![0,0,0,0,0,0],![0,0,0,0,0,1],![0,0,0,0,0,0]]
def kd563 : Fin 1 → Fin 5 → ℕ := ![![1,1,1,1,1]]
def ka563 : Fin 1 → Fin 5 → ℤ := ![![0,0,1,0,0]]
def ku563 : Fin 1 → Fin 5 → Fin 4 → ℤ := ![![![1,0,0,0],![0,1,0,0],![0,0,0,0],![0,0,1,0],![0,0,0,1]]]
def out563 : List (List U) := output (23 : U) children563
theorem cover563 (w : X → ℝ) (hw : w ∈ space vertices basis563) (hv : good w) : Located chart out563 w := by
  apply W160IntegerNode.internal vertices rows basis563 (23 : U) fs563 ix563 cb563 children563 1 (![0,0,1,0,0] : Fin 5 → ℤ) (by decide +kernel) (vertices_ok _) (by decide +kernel)
    dd563 du563 (by decide +kernel) kd563 ka563 ku563 (by decide +kernel) (by decide +kernel) _ w hw hv
  intro j
  fin_cases j
  · exact cover386

def basis564 : Fin 5 → U := ![11,15,21,67,72]
def fs564 : Fin 6 → H := ![20,17,23,13,10,7]
def ix564 : Fin 6 → Fin 1 := ![0,0,0,0,0,0]
def cb564 : Fin 1 → Fin 4 → U := ![basis373]
def children564 : Fin 1 → List (List U) := ![out373]
def dd564 : H → ℕ := ![5,5,5,5,5,5,5,1,5,5,1,1,1,1,1,1,1,1,1,1,1,1,1,1]
def du564 : H → Fin 6 → ℕ := ![![1,1,0,0,0,0],![0,0,1,0,0,5],![1,0,1,1,0,5],![0,1,1,0,0,5],![0,1,1,0,1,5],![1,0,1,0,0,5],![0,0,1,0,0,5],![0,0,0,0,0,1],![1,1,1,0,1,5],![1,1,1,1,0,5],![0,0,0,0,1,0],![0,0,0,0,0,0],![0,0,1,0,0,15],![0,0,0,1,0,0],![0,0,0,0,0,0],![1,1,1,0,0,10],![0,0,0,0,0,0],![0,1,0,0,0,0],![1,0,1,1,0,0],![0,0,0,0,0,0],![1,0,0,0,0,0],![0,1,1,0,1,0],![0,0,0,0,0,0],![0,0,1,0,0,0]]
def kd564 : Fin 1 → Fin 5 → ℕ := ![![1,1,1,1,1]]
def ka564 : Fin 1 → Fin 5 → ℤ := ![![0,0,0,1,0]]
def ku564 : Fin 1 → Fin 5 → Fin 4 → ℤ := ![![![1,0,0,0],![0,1,0,0],![0,0,1,0],![0,0,0,0],![0,0,0,1]]]
def out564 : List (List U) := output (67 : U) children564
theorem cover564 (w : X → ℝ) (hw : w ∈ space vertices basis564) (hv : good w) : Located chart out564 w := by
  apply W160IntegerNode.internal vertices rows basis564 (67 : U) fs564 ix564 cb564 children564 1 (![0,0,0,1,0] : Fin 5 → ℤ) (by decide +kernel) (vertices_ok _) (by decide +kernel)
    dd564 du564 (by decide +kernel) kd564 ka564 ku564 (by decide +kernel) (by decide +kernel) _ w hw hv
  intro j
  fin_cases j
  · exact cover373

def basis565 : Fin 5 → U := ![21,22,26,27,67]
def fs565 : Fin 6 → H := ![0,20,17,22,13,10]
def ix565 : Fin 6 → Fin 1 := ![0,0,0,0,0,0]
def cb565 : Fin 1 → Fin 4 → U := ![basis389]
def children565 : Fin 1 → List (List U) := ![out389]
def dd565 : H → ℕ := ![1,5,5,5,5,5,5,1,5,5,1,1,1,1,1,1,1,1,1,1,1,1,1,1]
def du565 : H → Fin 6 → ℕ := ![![1,0,0,0,0,0],![0,0,0,1,1,1],![0,1,0,1,2,1],![0,0,1,1,1,1],![0,0,1,1,1,2],![0,1,0,1,1,1],![0,0,0,1,1,1],![0,0,0,0,0,0],![5,0,0,1,1,2],![5,0,0,1,2,1],![0,0,0,0,0,1],![0,0,0,0,0,0],![0,0,0,0,1,1],![0,0,0,0,1,0],![0,0,0,0,0,0],![5,0,0,0,1,1],![0,0,0,0,0,0],![0,0,1,0,0,0],![0,1,0,1,2,1],![0,0,0,0,0,0],![0,1,0,0,0,0],![0,0,1,1,1,2],![0,0,0,1,0,0],![0,0,0,2,1,1]]
def kd565 : Fin 1 → Fin 5 → ℕ := ![![1,1,1,1,1]]
def ka565 : Fin 1 → Fin 5 → ℤ := ![![1,0,0,0,0]]
def ku565 : Fin 1 → Fin 5 → Fin 4 → ℤ := ![![![0,0,0,0],![1,0,0,0],![0,1,0,0],![0,0,1,0],![0,0,0,1]]]
def out565 : List (List U) := output (21 : U) children565
theorem cover565 (w : X → ℝ) (hw : w ∈ space vertices basis565) (hv : good w) : Located chart out565 w := by
  apply W160IntegerNode.internal vertices rows basis565 (21 : U) fs565 ix565 cb565 children565 1 (![1,0,0,0,0] : Fin 5 → ℤ) (by decide +kernel) (vertices_ok _) (by decide +kernel)
    dd565 du565 (by decide +kernel) kd565 ka565 ku565 (by decide +kernel) (by decide +kernel) _ w hw hv
  intro j
  fin_cases j
  · exact cover389

def basis566 : Fin 5 → U := ![9,15,47,67,72]
def out566 : List (List U) := [List.ofFn basis566]
theorem cover566 (w : X → ℝ) (hw : w ∈ space vertices basis566) (hv : good w) : Located chart out566 w :=
  terminal vertices rows basis566 (![22,1,11,21,20] : Fin 5 → H) (by decide +kernel) w hw hv

def basis567 : Fin 5 → U := ![3,5,6,9,42]
def fs567 : Fin 9 → H := ![0,18,20,17,21,6,13,10,22]
def ix567 : Fin 9 → Fin 3 := ![0,0,0,0,0,0,0,1,2]
def cb567 : Fin 3 → Fin 4 → U := ![basis354,basis391,basis392]
def children567 : Fin 3 → List (List U) := ![out354,out391,out392]
def dd567 : H → ℕ := ![1,1,5,5,5,10,1,5,5,5,1,1,1,1,1,1,1,1,1,1,1,1,1,1]
def du567 : H → Fin 9 → ℕ := ![![1,0,0,0,0,0,0,0,0],![0,0,0,0,0,0,0,0,0],![0,1,0,0,0,5,0,0,1],![0,0,0,1,0,5,0,0,0],![0,0,0,1,0,0,0,1,0],![0,1,1,0,0,0,0,1,0],![0,0,0,0,0,1,0,0,0],![0,0,0,0,0,5,0,0,1],![5,0,0,0,0,0,0,1,0],![5,0,0,0,0,0,1,0,0],![0,0,0,0,0,0,0,1,0],![0,0,0,0,0,5,0,0,0],![0,0,0,0,0,10,0,0,1],![0,0,0,0,0,0,1,0,0],![0,0,0,0,0,0,0,0,0],![5,0,0,0,0,5,0,0,0],![0,0,0,0,0,0,0,0,0],![0,0,0,1,0,0,0,0,0],![0,1,0,0,0,0,0,0,0],![0,0,0,0,0,0,0,0,0],![0,0,1,0,0,0,0,0,0],![0,0,0,0,1,0,0,0,0],![0,0,0,0,0,0,0,0,1],![0,0,0,0,0,0,0,0,0]]
def kd567 : Fin 3 → Fin 5 → ℕ := ![![1,1,1,1,3],![2,1,2,1,3],![1,1,1,1,1]]
def ka567 : Fin 3 → Fin 5 → ℤ := ![![0,1,0,0,1],![2,1,1,0,3],![0,1,0,1,0]]
def ku567 : Fin 3 → Fin 5 → Fin 4 → ℤ := ![![![1,0,0,0],![0,0,0,0],![0,1,0,0],![0,0,1,0],![4,-4,-1,3]],![![-2,3,1,-2],![0,0,0,0],![-1,3,0,-1],![1,0,0,0],![-3,3,2,-2]],![![1,0,0,0],![0,0,0,0],![0,1,0,0],![4,-4,-3,3],![0,0,1,0]]]
def out567 : List (List U) := output (5 : U) children567
theorem cover567 (w : X → ℝ) (hw : w ∈ space vertices basis567) (hv : good w) : Located chart out567 w := by
  apply W160IntegerNode.internal vertices rows basis567 (5 : U) fs567 ix567 cb567 children567 1 (![0,1,0,0,0] : Fin 5 → ℤ) (by decide +kernel) (vertices_ok _) (by decide +kernel)
    dd567 du567 (by decide +kernel) kd567 ka567 ku567 (by decide +kernel) (by decide +kernel) _ w hw hv
  intro j
  fin_cases j
  · exact cover354
  · exact cover391
  · exact cover392

def basis568 : Fin 5 → U := ![3,6,11,42,47]
def fs568 : Fin 8 → H := ![18,20,17,21,11,13,10,1]
def ix568 : Fin 8 → Fin 2 := ![0,0,0,1,0,0,0,0]
def cb568 : Fin 2 → Fin 4 → U := ![basis375,basis378]
def children568 : Fin 2 → List (List U) := ![out375,out378]
def dd568 : H → ℕ := ![5,1,5,5,5,15,5,5,15,5,1,1,1,1,1,3,1,1,1,1,1,1,1,1]
def du568 : H → Fin 8 → ℕ := ![![0,1,1,0,0,0,0,0],![0,0,0,0,0,0,0,1],![1,0,0,0,1,0,0,5],![0,0,1,0,1,0,0,5],![0,0,1,0,0,0,1,5],![1,2,0,0,1,0,1,0],![0,0,0,0,1,0,0,5],![0,0,0,0,1,0,0,5],![1,2,1,2,0,0,2,0],![1,0,1,0,1,0,0,5],![0,0,0,0,0,0,1,0],![0,0,0,0,1,0,0,0],![0,0,0,0,2,0,0,15],![0,0,0,0,0,1,0,0],![0,0,0,0,0,0,0,0],![2,1,2,1,0,0,1,0],![0,0,0,0,0,0,0,0],![0,0,1,0,0,0,0,0],![1,0,0,0,0,0,0,0],![0,0,0,0,0,0,0,0],![0,1,0,0,0,0,0,0],![0,0,0,1,0,0,0,0],![0,0,0,0,0,0,0,0],![0,0,0,0,0,0,0,0]]
def kd568 : Fin 2 → Fin 5 → ℕ := ![![1,1,1,1,3],![2,1,1,3,1]]
def ka568 : Fin 2 → Fin 5 → ℤ := ![![0,0,0,0,1],![1,0,1,2,0]]
def ku568 : Fin 2 → Fin 5 → Fin 4 → ℤ := ![![![1,0,0,0],![0,1,0,0],![0,0,1,0],![0,0,0,1],![-2,4,0,0]],![![4,0,-3,0],![1,0,0,0],![2,1,-3,0],![6,0,-6,1],![0,0,1,0]]]
def out568 : List (List U) := output (67 : U) children568
theorem cover568 (w : X → ℝ) (hw : w ∈ space vertices basis568) (hv : good w) : Located chart out568 w := by
  apply W160IntegerNode.internal vertices rows basis568 (67 : U) fs568 ix568 cb568 children568 1 (![2,-4,0,0,3] : Fin 5 → ℤ) (by decide +kernel) (vertices_ok _) (by decide +kernel)
    dd568 du568 (by decide +kernel) kd568 ka568 ku568 (by decide +kernel) (by decide +kernel) _ w hw hv
  intro j
  fin_cases j
  · exact cover375
  · exact cover378

def basis569 : Fin 5 → U := ![8,43,47,67,72]
def out569 : List (List U) := [List.ofFn basis569]
theorem cover569 (w : X → ℝ) (hw : w ∈ space vertices basis569) (hv : good w) : Located chart out569 w :=
  terminal vertices rows basis569 (![23,14,12,21,20] : Fin 5 → H) (by decide +kernel) w hw hv

def basis570 : Fin 5 → U := ![5,9,58,59,67]
def fs570 : Fin 6 → H := ![15,18,21,23,13,10]
def ix570 : Fin 6 → Fin 1 := ![0,0,0,0,0,0]
def cb570 : Fin 1 → Fin 4 → U := ![basis393]
def children570 : Fin 1 → List (List U) := ![out393]
def dd570 : H → ℕ := ![5,1,5,5,5,5,1,5,5,5,1,1,1,1,1,1,1,1,1,1,1,1,1,1]
def du570 : H → Fin 6 → ℕ := ![![1,0,0,1,0,0],![0,0,0,0,0,0],![0,1,0,1,1,1],![0,0,1,1,1,0],![0,0,1,1,1,1],![0,1,0,1,0,1],![0,0,0,0,0,0],![0,0,0,1,1,1],![1,0,0,1,0,1],![1,0,0,1,1,0],![0,0,0,0,0,1],![0,0,0,0,0,0],![0,0,0,0,1,1],![0,0,0,0,1,0],![0,0,0,0,0,0],![1,0,0,0,0,0],![0,0,0,0,0,0],![0,0,1,1,1,0],![0,1,0,0,0,0],![0,0,0,0,0,0],![0,1,0,1,0,1],![0,0,1,0,0,0],![0,0,0,2,1,1],![0,0,0,1,0,0]]
def kd570 : Fin 1 → Fin 5 → ℕ := ![![1,1,1,1,1]]
def ka570 : Fin 1 → Fin 5 → ℤ := ![![1,0,0,0,0]]
def ku570 : Fin 1 → Fin 5 → Fin 4 → ℤ := ![![![0,0,0,0],![1,0,0,0],![0,1,0,0],![0,0,1,0],![0,0,0,1]]]
def out570 : List (List U) := output (5 : U) children570
theorem cover570 (w : X → ℝ) (hw : w ∈ space vertices basis570) (hv : good w) : Located chart out570 w := by
  apply W160IntegerNode.internal vertices rows basis570 (5 : U) fs570 ix570 cb570 children570 1 (![1,0,0,0,0] : Fin 5 → ℤ) (by decide +kernel) (vertices_ok _) (by decide +kernel)
    dd570 du570 (by decide +kernel) kd570 ka570 ku570 (by decide +kernel) (by decide +kernel) _ w hw hv
  intro j
  fin_cases j
  · exact cover393

def basis571 : Fin 5 → U := ![9,15,17,22,38]
def fs571 : Fin 11 → H := ![0,15,20,18,17,21,23,22,7,1,12]
def ix571 : Fin 11 → Fin 4 := ![0,0,0,0,0,0,0,1,2,0,3]
def cb571 : Fin 4 → Fin 4 → U := ![basis374,basis388,basis389,basis394]
def children571 : Fin 4 → List (List U) := ![out374,out388,out389,out394]
def dd571 : H → ℕ := ![1,1,5,5,5,5,1,1,1,5,1,1,1,1,1,1,1,1,1,1,1,1,1,1]
def du571 : H → Fin 11 → ℕ := ![![1,0,0,0,0,0,0,0,0,0,0],![0,0,0,0,0,0,0,0,0,1,0],![0,0,1,0,0,0,0,0,0,5,1],![0,0,0,0,1,0,0,0,0,5,0],![0,0,0,0,1,0,0,0,0,5,0],![0,0,1,0,0,0,0,0,0,5,0],![0,0,0,0,0,0,0,0,0,1,0],![0,0,0,0,0,0,0,0,1,0,0],![1,0,0,0,0,0,0,0,0,1,0],![5,0,0,0,0,0,0,0,0,5,1],![0,0,0,0,0,0,0,0,0,0,0],![0,0,0,0,0,0,0,0,0,0,0],![0,0,0,0,0,0,0,0,0,0,1],![0,0,0,0,0,0,0,0,0,0,1],![0,0,0,0,0,0,0,0,0,0,0],![0,1,0,0,0,0,0,0,0,0,0],![0,0,0,0,0,0,0,0,0,0,0],![0,0,0,0,1,0,0,0,0,0,0],![0,0,0,1,0,0,0,0,0,0,0],![0,0,0,0,0,0,0,0,0,0,0],![0,0,1,0,0,0,0,0,0,0,0],![0,0,0,0,0,1,0,0,0,0,0],![0,0,0,0,0,0,0,1,0,0,0],![0,0,0,0,0,0,1,0,0,0,0]]
def kd571 : Fin 4 → Fin 5 → ℕ := ![![1,1,1,2,2],![1,1,3,2,4],![1,3,3,1,4],![1,3,3,1,1]]
def ka571 : Fin 4 → Fin 5 → ℤ := ![![1,0,0,1,2],![1,0,2,1,3],![1,1,1,0,1],![1,3,1,0,0]]
def ku571 : Fin 4 → Fin 5 → Fin 4 → ℤ := ![![![0,0,0,0],![1,0,0,0],![0,1,0,0],![-3,0,4,0],![-3,-3,4,2]],![![0,0,0,0],![1,0,0,0],![-3,4,-2,2],![-3,4,0,0],![-6,6,1,0]],![![0,0,0,0],![-2,4,0,0],![-2,0,4,0],![1,0,0,0],![4,-2,0,1]],![![0,0,0,0],![6,0,-8,2],![-2,4,0,0],![1,0,0,0],![0,0,1,0]]]
def out571 : List (List U) := output (9 : U) children571
theorem cover571 (w : X → ℝ) (hw : w ∈ space vertices basis571) (hv : good w) : Located chart out571 w := by
  apply W160IntegerNode.internal vertices rows basis571 (9 : U) fs571 ix571 cb571 children571 1 (![1,0,0,0,0] : Fin 5 → ℤ) (by decide +kernel) (vertices_ok _) (by decide +kernel)
    dd571 du571 (by decide +kernel) kd571 ka571 ku571 (by decide +kernel) (by decide +kernel) _ w hw hv
  intro j
  fin_cases j
  · exact cover374
  · exact cover388
  · exact cover389
  · exact cover394

def basis572 : Fin 5 → U := ![8,9,45,47,58]
def fs572 : Fin 8 → H := ![15,20,18,21,22,23,6,12]
def ix572 : Fin 8 → Fin 2 := ![0,0,0,0,0,0,0,1]
def cb572 : Fin 2 → Fin 4 → U := ![basis390,basis395]
def children572 : Fin 2 → List (List U) := ![out390,out395]
def dd572 : H → ℕ := ![10,1,5,10,10,5,1,10,10,10,1,1,1,1,1,1,1,2,1,1,1,1,1,1]
def du572 : H → Fin 8 → ℕ := ![![1,1,0,1,0,0,0,0],![0,0,0,0,0,0,0,0],![0,1,0,0,0,0,5,1],![0,0,0,2,1,0,10,1],![0,0,0,2,1,0,0,1],![0,1,0,0,0,0,5,0],![0,0,0,0,0,0,1,0],![0,0,0,0,1,0,0,1],![1,1,0,1,0,0,0,0],![2,0,0,0,1,0,10,1],![0,0,0,0,0,0,0,0],![0,0,0,0,0,0,5,0],![0,0,0,0,0,0,0,1],![0,0,0,0,0,0,5,1],![0,0,0,0,0,0,0,0],![1,0,0,0,0,0,0,0],![0,0,0,0,0,0,0,0],![0,0,0,2,1,0,0,1],![0,0,1,0,0,0,0,0],![0,0,0,0,0,0,0,0],![0,1,0,0,0,0,0,0],![0,0,0,1,0,0,0,0],![0,0,0,0,1,0,0,0],![0,0,0,0,0,1,0,0]]
def kd572 : Fin 2 → Fin 5 → ℕ := ![![1,1,3,1,2],![1,1,1,3,1]]
def ka572 : Fin 2 → Fin 5 → ℤ := ![![0,1,2,0,2],![0,1,0,2,0]]
def ku572 : Fin 2 → Fin 5 → Fin 4 → ℤ := ![![![1,0,0,0],![0,0,0,0],![2,-3,2,0],![0,1,0,0],![1,-3,1,1]],![![1,0,0,0],![0,0,0,0],![0,1,0,0],![2,-3,0,2],![0,0,1,0]]]
def out572 : List (List U) := output (9 : U) children572
theorem cover572 (w : X → ℝ) (hw : w ∈ space vertices basis572) (hv : good w) : Located chart out572 w := by
  apply W160IntegerNode.internal vertices rows basis572 (9 : U) fs572 ix572 cb572 children572 1 (![0,1,0,0,0] : Fin 5 → ℤ) (by decide +kernel) (vertices_ok _) (by decide +kernel)
    dd572 du572 (by decide +kernel) kd572 ka572 ku572 (by decide +kernel) (by decide +kernel) _ w hw hv
  intro j
  fin_cases j
  · exact cover390
  · exact cover395

def basis573 : Fin 5 → U := ![9,57,58,59,67]
def fs573 : Fin 6 → H := ![15,18,21,23,11,12]
def ix573 : Fin 6 → Fin 1 := ![0,0,0,0,0,0]
def cb573 : Fin 1 → Fin 4 → U := ![basis396]
def children573 : Fin 1 → List (List U) := ![out396]
def dd573 : H → ℕ := ![5,1,5,5,5,5,1,5,5,5,1,1,1,1,1,1,1,1,1,1,1,1,1,1]
def du573 : H → Fin 6 → ℕ := ![![1,0,0,1,1,0],![0,0,0,0,0,0],![0,1,0,1,1,1],![0,0,1,1,2,1],![0,0,1,1,1,1],![0,1,0,1,1,0],![0,0,0,0,0,0],![0,0,0,1,1,1],![1,0,0,1,1,0],![1,0,0,1,2,1],![0,0,0,0,0,0],![0,0,0,0,1,0],![0,0,0,0,0,1],![0,0,0,0,1,1],![0,0,0,0,1,0],![1,0,0,0,0,0],![0,0,0,0,0,0],![0,0,1,1,2,1],![0,1,0,0,0,0],![0,0,0,0,0,0],![0,1,0,1,1,0],![0,0,1,0,0,0],![0,0,0,2,1,1],![0,0,0,1,0,0]]
def kd573 : Fin 1 → Fin 5 → ℕ := ![![1,1,1,1,1]]
def ka573 : Fin 1 → Fin 5 → ℤ := ![![1,0,0,0,0]]
def ku573 : Fin 1 → Fin 5 → Fin 4 → ℤ := ![![![0,0,0,0],![1,0,0,0],![0,1,0,0],![0,0,1,0],![0,0,0,1]]]
def out573 : List (List U) := output (9 : U) children573
theorem cover573 (w : X → ℝ) (hw : w ∈ space vertices basis573) (hv : good w) : Located chart out573 w := by
  apply W160IntegerNode.internal vertices rows basis573 (9 : U) fs573 ix573 cb573 children573 1 (![1,0,0,0,0] : Fin 5 → ℤ) (by decide +kernel) (vertices_ok _) (by decide +kernel)
    dd573 du573 (by decide +kernel) kd573 ka573 ku573 (by decide +kernel) (by decide +kernel) _ w hw hv
  intro j
  fin_cases j
  · exact cover396

def basis574 : Fin 5 → U := ![8,43,45,57,67]
def fs574 : Fin 8 → H := ![15,20,18,21,22,23,14,6]
def ix574 : Fin 8 → Fin 2 := ![0,0,0,0,0,0,0,1]
def cb574 : Fin 2 → Fin 4 → U := ![basis395,basis396]
def children574 : Fin 2 → List (List U) := ![out395,out396]
def dd574 : H → ℕ := ![10,1,5,10,10,5,1,10,10,10,1,1,1,1,1,1,1,2,1,1,1,1,1,1]
def du574 : H → Fin 8 → ℕ := ![![2,0,0,0,1,0,1,0],![0,0,0,0,0,0,0,0],![0,1,0,0,0,0,0,5],![0,0,0,2,1,0,3,10],![0,0,0,2,1,0,1,0],![0,1,0,0,0,0,0,5],![0,0,0,0,0,0,0,1],![0,0,0,0,1,0,1,0],![2,0,0,0,1,0,1,0],![2,0,0,0,1,0,3,10],![0,0,0,0,0,0,0,0],![0,0,0,0,0,0,1,5],![0,0,0,0,0,0,0,0],![0,0,0,0,0,0,1,5],![0,0,0,0,0,0,1,0],![1,0,0,0,0,0,0,0],![0,0,0,0,0,0,0,0],![0,0,0,2,1,0,3,0],![0,0,1,0,0,0,0,0],![0,0,0,0,0,0,0,0],![0,1,0,0,0,0,0,0],![0,0,0,1,0,0,0,0],![0,0,0,0,1,0,0,0],![0,0,0,0,0,1,0,0]]
def kd574 : Fin 2 → Fin 5 → ℕ := ![![1,1,1,4,1],![1,1,3,1,1]]
def ka574 : Fin 2 → Fin 5 → ℤ := ![![0,1,0,3,0],![3,1,3,0,0]]
def ku574 : Fin 2 → Fin 5 → Fin 4 → ℤ := ![![![1,0,0,0],![0,0,0,0],![0,1,0,0],![0,-3,4,0],![0,0,0,1]],![![-4,0,2,0],![0,0,0,0],![-4,4,0,0],![1,0,0,0],![0,0,0,1]]]
def out574 : List (List U) := output (43 : U) children574
theorem cover574 (w : X → ℝ) (hw : w ∈ space vertices basis574) (hv : good w) : Located chart out574 w := by
  apply W160IntegerNode.internal vertices rows basis574 (43 : U) fs574 ix574 cb574 children574 1 (![0,1,0,0,0] : Fin 5 → ℤ) (by decide +kernel) (vertices_ok _) (by decide +kernel)
    dd574 du574 (by decide +kernel) kd574 ka574 ku574 (by decide +kernel) (by decide +kernel) _ w hw hv
  intro j
  fin_cases j
  · exact cover395
  · exact cover396

def basis575 : Fin 5 → U := ![54,57,58,59,67]
def fs575 : Fin 6 → H := ![15,18,21,23,13,10]
def ix575 : Fin 6 → Fin 1 := ![0,0,0,0,0,0]
def cb575 : Fin 1 → Fin 4 → U := ![basis396]
def children575 : Fin 1 → List (List U) := ![out396]
def dd575 : H → ℕ := ![5,1,5,5,5,5,1,5,5,5,1,1,1,1,1,1,1,1,1,1,1,1,1,1]
def du575 : H → Fin 6 → ℕ := ![![1,0,0,1,1,1],![0,0,0,0,0,0],![0,1,0,1,1,1],![0,0,1,1,2,1],![0,0,1,1,1,1],![0,1,0,1,1,2],![0,0,0,0,0,0],![0,0,0,1,1,1],![1,0,0,1,1,2],![1,0,0,1,2,1],![0,0,0,0,0,1],![0,0,0,0,1,1],![0,0,0,0,0,0],![0,0,0,0,1,0],![0,0,0,0,1,1],![1,0,0,0,0,0],![0,0,0,0,0,0],![0,0,1,1,2,1],![0,1,0,0,0,0],![0,0,0,0,0,0],![0,1,0,1,1,2],![0,0,1,0,0,0],![0,0,0,2,1,1],![0,0,0,1,0,0]]
def kd575 : Fin 1 → Fin 5 → ℕ := ![![1,1,1,1,1]]
def ka575 : Fin 1 → Fin 5 → ℤ := ![![1,0,0,0,0]]
def ku575 : Fin 1 → Fin 5 → Fin 4 → ℤ := ![![![0,0,0,0],![1,0,0,0],![0,1,0,0],![0,0,1,0],![0,0,0,1]]]
def out575 : List (List U) := output (54 : U) children575
theorem cover575 (w : X → ℝ) (hw : w ∈ space vertices basis575) (hv : good w) : Located chart out575 w := by
  apply W160IntegerNode.internal vertices rows basis575 (54 : U) fs575 ix575 cb575 children575 1 (![1,0,0,0,0] : Fin 5 → ℤ) (by decide +kernel) (vertices_ok _) (by decide +kernel)
    dd575 du575 (by decide +kernel) kd575 ka575 ku575 (by decide +kernel) (by decide +kernel) _ w hw hv
  intro j
  fin_cases j
  · exact cover396

def basis576 : Fin 5 → U := ![9,58,59,67,68]
def fs576 : Fin 6 → H := ![15,18,16,21,23,12]
def ix576 : Fin 6 → Fin 1 := ![0,0,0,0,0,0]
def cb576 : Fin 1 → Fin 4 → U := ![basis398]
def children576 : Fin 1 → List (List U) := ![out398]
def dd576 : H → ℕ := ![5,1,5,5,5,5,1,5,5,5,1,1,1,1,1,1,1,1,1,1,1,1,1,1]
def du576 : H → Fin 6 → ℕ := ![![1,0,1,0,1,0],![0,0,0,0,0,0],![0,1,0,0,1,1],![0,0,1,1,1,1],![0,0,1,1,1,1],![0,1,0,0,1,0],![0,0,0,0,0,0],![0,0,1,0,1,1],![1,0,0,0,1,0],![1,0,1,0,1,1],![0,0,0,0,0,0],![0,0,0,0,0,0],![0,0,0,0,0,1],![0,0,0,0,0,1],![0,0,0,0,0,0],![1,0,0,0,0,0],![0,0,1,0,0,0],![0,0,2,1,1,1],![0,1,0,0,0,0],![0,0,0,0,0,0],![0,1,0,0,1,0],![0,0,0,1,0,0],![0,0,1,0,2,1],![0,0,0,0,1,0]]
def kd576 : Fin 1 → Fin 5 → ℕ := ![![1,1,1,1,1]]
def ka576 : Fin 1 → Fin 5 → ℤ := ![![1,0,0,0,0]]
def ku576 : Fin 1 → Fin 5 → Fin 4 → ℤ := ![![![0,0,0,0],![1,0,0,0],![0,1,0,0],![0,0,1,0],![0,0,0,1]]]
def out576 : List (List U) := output (9 : U) children576
theorem cover576 (w : X → ℝ) (hw : w ∈ space vertices basis576) (hv : good w) : Located chart out576 w := by
  apply W160IntegerNode.internal vertices rows basis576 (9 : U) fs576 ix576 cb576 children576 1 (![1,0,0,0,0] : Fin 5 → ℤ) (by decide +kernel) (vertices_ok _) (by decide +kernel)
    dd576 du576 (by decide +kernel) kd576 ka576 ku576 (by decide +kernel) (by decide +kernel) _ w hw hv
  intro j
  fin_cases j
  · exact cover398

end W160ConcreteFan
