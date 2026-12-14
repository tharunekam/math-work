import FaceLayer3
set_option maxRecDepth 100000
set_option maxHeartbeats 12000000

namespace W160ConcreteFan
open scoped BigOperators
open W160ClosedMesh W160FaceFan W160MeshNodes W160SpanBasis W160SpanIntegers W160IntegerNode
def basis577 : Fin 5 → U := ![57,58,59,67,68]
def fs577 : Fin 6 → H := ![15,18,16,21,23,11]
def ix577 : Fin 6 → Fin 1 := ![0,0,0,0,0,0]
def cb577 : Fin 1 → Fin 4 → U := ![basis398]
def children577 : Fin 1 → List (List U) := ![out398]
def dd577 : H → ℕ := ![5,1,5,5,5,5,1,5,5,5,1,1,1,1,1,1,1,1,1,1,1,1,1,1]
def du577 : H → Fin 6 → ℕ := ![![1,0,1,0,1,1],![0,0,0,0,0,0],![0,1,0,0,1,1],![0,0,1,1,1,2],![0,0,1,1,1,1],![0,1,0,0,1,1],![0,0,0,0,0,0],![0,0,1,0,1,1],![1,0,0,0,1,1],![1,0,1,0,1,2],![0,0,0,0,0,0],![0,0,0,0,0,1],![0,0,0,0,0,0],![0,0,0,0,0,1],![0,0,0,0,0,1],![1,0,0,0,0,0],![0,0,1,0,0,0],![0,0,2,1,1,2],![0,1,0,0,0,0],![0,0,0,0,0,0],![0,1,0,0,1,1],![0,0,0,1,0,0],![0,0,1,0,2,1],![0,0,0,0,1,0]]
def kd577 : Fin 1 → Fin 5 → ℕ := ![![1,1,1,1,1]]
def ka577 : Fin 1 → Fin 5 → ℤ := ![![1,0,0,0,0]]
def ku577 : Fin 1 → Fin 5 → Fin 4 → ℤ := ![![![0,0,0,0],![1,0,0,0],![0,1,0,0],![0,0,1,0],![0,0,0,1]]]
def out577 : List (List U) := output (57 : U) children577
theorem cover577 (w : X → ℝ) (hw : w ∈ space vertices basis577) (hv : good w) : Located chart out577 w := by
  apply W160IntegerNode.internal vertices rows basis577 (57 : U) fs577 ix577 cb577 children577 1 (![1,0,0,0,0] : Fin 5 → ℤ) (by decide +kernel) (vertices_ok _) (by decide +kernel)
    dd577 du577 (by decide +kernel) kd577 ka577 ku577 (by decide +kernel) (by decide +kernel) _ w hw hv
  intro j
  fin_cases j
  · exact cover398

def basis578 : Fin 5 → U := ![8,47,67,70,72]
def out578 : List (List U) := [List.ofFn basis578]
theorem cover578 (w : X → ℝ) (hw : w ∈ space vertices basis578) (hv : good w) : Located chart out578 w :=
  terminal vertices rows basis578 (![23,12,21,16,20] : Fin 5 → H) (by decide +kernel) w hw hv

def basis579 : Fin 5 → U := ![8,41,46,51,65]
def fs579 : Fin 8 → H := ![15,20,17,16,13,22,10,23]
def ix579 : Fin 8 → Fin 2 := ![0,0,0,0,0,0,0,1]
def cb579 : Fin 2 → Fin 4 → U := ![basis397,basis400]
def children579 : Fin 2 → List (List U) := ![out397,out400]
def dd579 : H → ℕ := ![15,1,5,10,15,10,5,15,10,10,1,1,1,1,1,1,1,1,1,1,1,1,1,1]
def du579 : H → Fin 8 → ℕ := ![![3,0,1,0,0,1,1,0],![0,0,0,0,0,0,0,0],![0,1,0,0,1,0,0,0],![0,0,1,0,1,0,0,1],![0,0,1,0,0,1,1,0],![1,1,0,0,0,0,1,2],![0,0,0,0,1,0,1,0],![0,0,1,0,0,1,1,0],![1,1,0,0,0,0,1,0],![2,0,1,0,1,0,0,1],![0,0,0,0,0,0,1,0],![0,0,0,0,1,0,1,0],![0,0,0,0,0,0,0,0],![0,0,0,0,1,0,0,0],![0,0,0,0,0,0,0,0],![1,0,0,0,0,0,0,0],![0,0,0,1,0,0,0,0],![0,0,1,0,0,0,0,0],![1,0,0,0,0,0,0,1],![0,0,0,0,0,0,0,0],![0,1,0,0,0,0,0,0],![0,0,0,0,0,0,0,0],![0,0,0,0,0,1,0,0],![0,0,0,0,0,0,0,1]]
def kd579 : Fin 2 → Fin 5 → ℕ := ![![1,1,1,1,1],![1,3,3,2,1]]
def ka579 : Fin 2 → Fin 5 → ℤ := ![![1,0,0,0,0],![1,2,2,1,0]]
def ku579 : Fin 2 → Fin 5 → Fin 4 → ℤ := ![![![0,0,0,0],![1,0,0,0],![0,1,0,0],![0,0,1,0],![0,0,0,1]],![![0,0,0,0],![6,0,-6,1],![2,2,-6,3],![4,0,-3,0],![1,0,0,0]]]
def out579 : List (List U) := output (8 : U) children579
theorem cover579 (w : X → ℝ) (hw : w ∈ space vertices basis579) (hv : good w) : Located chart out579 w := by
  apply W160IntegerNode.internal vertices rows basis579 (8 : U) fs579 ix579 cb579 children579 1 (![1,0,0,0,0] : Fin 5 → ℤ) (by decide +kernel) (vertices_ok _) (by decide +kernel)
    dd579 du579 (by decide +kernel) kd579 ka579 ku579 (by decide +kernel) (by decide +kernel) _ w hw hv
  intro j
  fin_cases j
  · exact cover397
  · exact cover400

def basis580 : Fin 5 → U := ![8,45,58,67,68]
def fs580 : Fin 8 → H := ![15,18,20,16,6,22,21,23]
def ix580 : Fin 8 → Fin 2 := ![0,0,0,0,0,0,1,0]
def cb580 : Fin 2 → Fin 4 → U := ![basis358,basis399]
def children580 : Fin 2 → List (List U) := ![out358,out399]
def dd580 : H → ℕ := ![10,1,10,5,10,10,1,10,10,5,1,1,1,1,1,1,1,2,1,1,1,1,1,1]
def du580 : H → Fin 8 → ℕ := ![![2,0,0,1,0,1,0,0],![0,0,0,0,0,0,0,0],![0,1,1,0,0,0,0,1],![0,0,0,1,0,0,1,1],![0,0,0,1,0,1,2,0],![0,1,1,0,0,0,0,1],![0,0,0,0,1,0,0,0],![0,0,0,1,0,1,0,0],![1,0,1,0,0,0,1,0],![1,0,0,1,0,0,0,1],![0,0,0,0,0,0,0,0],![0,0,0,0,5,0,0,0],![0,0,0,0,0,0,0,0],![0,0,0,0,5,0,0,0],![0,0,0,0,0,0,0,0],![1,0,0,0,0,0,0,0],![0,0,0,1,0,0,0,0],![0,0,0,3,0,1,2,0],![0,1,0,0,0,0,0,0],![0,0,0,0,0,0,0,0],![0,0,1,0,0,0,0,0],![0,0,0,0,0,0,1,0],![0,0,0,0,0,1,0,0],![0,0,0,0,0,0,0,1]]
def kd580 : Fin 2 → Fin 5 → ℕ := ![![1,1,1,1,1],![1,3,4,1,1]]
def ka580 : Fin 2 → Fin 5 → ℤ := ![![0,0,0,1,0],![0,2,2,1,0]]
def ku580 : Fin 2 → Fin 5 → Fin 4 → ℤ := ![![![1,0,0,0],![0,1,0,0],![0,0,1,0],![0,0,0,0],![0,0,0,1]],![![1,0,0,0],![2,0,2,-3],![1,2,2,-3],![0,0,0,0],![0,0,1,0]]]
def out580 : List (List U) := output (67 : U) children580
theorem cover580 (w : X → ℝ) (hw : w ∈ space vertices basis580) (hv : good w) : Located chart out580 w := by
  apply W160IntegerNode.internal vertices rows basis580 (67 : U) fs580 ix580 cb580 children580 1 (![0,0,0,1,0] : Fin 5 → ℤ) (by decide +kernel) (vertices_ok _) (by decide +kernel)
    dd580 du580 (by decide +kernel) kd580 ka580 ku580 (by decide +kernel) (by decide +kernel) _ w hw hv
  intro j
  fin_cases j
  · exact cover358
  · exact cover399

def basis581 : Fin 5 → U := ![65,67,68,70,72]
def out581 : List (List U) := [List.ofFn basis581]
theorem cover581 (w : X → ℝ) (hw : w ∈ space vertices basis581) (hv : good w) : Located chart out581 w :=
  terminal vertices rows basis581 (![10,21,22,13,20] : Fin 5 → H) (by decide +kernel) w hw hv

def basis582 : Fin 5 → U := ![8,36,55,56,71]
def fs582 : Fin 6 → H := ![15,18,21,1,23,17]
def ix582 : Fin 6 → Fin 1 := ![0,0,0,0,0,0]
def cb582 : Fin 1 → Fin 4 → U := ![basis401]
def children582 : Fin 1 → List (List U) := ![out401]
def dd582 : H → ℕ := ![5,1,5,5,1,5,5,5,5,5,1,1,1,1,1,1,1,1,1,1,1,1,1,1]
def du582 : H → Fin 6 → ℕ := ![![1,0,1,0,0,1],![0,0,0,1,0,0],![1,0,0,5,1,1],![0,0,1,0,1,2],![0,0,0,0,0,0],![1,0,0,5,1,1],![0,0,1,0,1,1],![0,0,1,0,0,1],![1,0,1,5,0,1],![1,0,0,5,1,2],![0,0,0,0,0,0],![0,0,1,0,1,2],![0,0,0,0,0,0],![0,0,1,0,1,2],![0,0,0,5,0,1],![1,0,0,0,0,0],![0,0,0,0,0,0],![0,0,0,0,0,1],![0,1,0,0,0,0],![0,0,2,0,0,1],![1,0,1,5,0,1],![0,0,1,0,0,0],![0,0,0,0,0,0],![0,0,0,0,1,0]]
def kd582 : Fin 1 → Fin 5 → ℕ := ![![1,1,1,1,1]]
def ka582 : Fin 1 → Fin 5 → ℤ := ![![0,0,1,0,0]]
def ku582 : Fin 1 → Fin 5 → Fin 4 → ℤ := ![![![1,0,0,0],![0,1,0,0],![0,0,0,0],![0,0,1,0],![0,0,0,1]]]
def out582 : List (List U) := output (55 : U) children582
theorem cover582 (w : X → ℝ) (hw : w ∈ space vertices basis582) (hv : good w) : Located chart out582 w := by
  apply W160IntegerNode.internal vertices rows basis582 (55 : U) fs582 ix582 cb582 children582 1 (![0,0,1,0,0] : Fin 5 → ℤ) (by decide +kernel) (vertices_ok _) (by decide +kernel)
    dd582 du582 (by decide +kernel) kd582 ka582 ku582 (by decide +kernel) (by decide +kernel) _ w hw hv
  intro j
  fin_cases j
  · exact cover401

def basis583 : Fin 5 → U := ![53,55,64,71,72]
def fs583 : Fin 6 → H := ![18,21,16,17,10,14]
def ix583 : Fin 6 → Fin 1 := ![0,0,0,0,0,0]
def cb583 : Fin 1 → Fin 4 → U := ![basis387]
def children583 : Fin 1 → List (List U) := ![out387]
def dd583 : H → ℕ := ![5,1,5,5,1,5,5,5,5,5,1,1,1,1,1,1,1,1,1,1,1,1,1,1]
def du583 : H → Fin 6 → ℕ := ![![1,2,1,0,0,1],![0,0,0,0,0,0],![1,1,0,0,0,1],![0,1,0,1,0,1],![0,0,0,0,0,0],![1,1,0,0,1,1],![0,1,1,0,0,1],![0,1,1,0,0,1],![1,2,0,0,1,1],![1,1,0,1,0,1],![0,0,0,0,1,0],![0,1,1,0,0,2],![0,0,0,0,0,0],![0,1,0,1,0,1],![0,0,0,0,0,1],![1,1,0,0,0,0],![0,0,1,0,0,0],![0,0,0,1,0,0],![1,0,0,0,0,0],![0,2,1,0,0,1],![1,2,0,0,1,1],![0,1,0,0,0,0],![0,0,0,0,0,0],![0,0,0,0,0,0]]
def kd583 : Fin 1 → Fin 5 → ℕ := ![![1,1,1,1,1]]
def ka583 : Fin 1 → Fin 5 → ℤ := ![![0,0,0,1,0]]
def ku583 : Fin 1 → Fin 5 → Fin 4 → ℤ := ![![![1,0,0,0],![0,1,0,0],![0,0,1,0],![0,0,0,0],![0,0,0,1]]]
def out583 : List (List U) := output (71 : U) children583
theorem cover583 (w : X → ℝ) (hw : w ∈ space vertices basis583) (hv : good w) : Located chart out583 w := by
  apply W160IntegerNode.internal vertices rows basis583 (71 : U) fs583 ix583 cb583 children583 1 (![0,0,0,1,0] : Fin 5 → ℤ) (by decide +kernel) (vertices_ok _) (by decide +kernel)
    dd583 du583 (by decide +kernel) kd583 ka583 ku583 (by decide +kernel) (by decide +kernel) _ w hw hv
  intro j
  fin_cases j
  · exact cover387

def basis584 : Fin 5 → U := ![5,7,9,16,73]
def out584 : List (List U) := [List.ofFn basis584]
theorem cover584 (w : X → ℝ) (hw : w ∈ space vertices basis584) (hv : good w) : Located chart out584 w :=
  terminal vertices rows basis584 (![10,11,17,1,0] : Fin 5 → H) (by decide +kernel) w hw hv

def basis585 : Fin 5 → U := ![2,4,5,7,40]
def fs585 : Fin 11 → H := ![0,20,22,19,14,17,13,4,6,10,12]
def ix585 : Fin 11 → Fin 4 := ![0,0,0,0,0,0,1,0,2,0,3]
def cb585 : Fin 4 → Fin 4 → U := ![basis347,basis404,basis406,basis407]
def children585 : Fin 4 → List (List U) := ![out347,out404,out406,out407]
def dd585 : H → ℕ := ![1,1,5,10,1,5,1,5,5,10,1,1,1,1,1,1,1,1,1,1,1,1,1,1]
def du585 : H → Fin 11 → ℕ := ![![1,0,0,0,0,0,0,0,0,0,0],![0,0,0,0,0,0,0,0,0,0,0],![5,0,0,0,0,0,0,0,0,0,1],![0,0,0,0,1,1,1,0,0,0,0],![0,0,0,0,0,0,0,1,0,0,0],![5,0,0,0,0,0,0,0,0,1,0],![0,0,0,0,0,0,0,0,1,0,0],![5,0,0,0,0,0,0,0,0,0,1],![5,0,0,0,0,0,0,0,0,1,0],![0,0,0,0,1,1,1,0,0,0,0],![0,0,0,0,0,0,0,0,0,1,0],![0,0,0,0,1,0,0,0,5,0,0],![0,0,0,0,0,0,0,0,0,0,1],![0,0,0,0,0,0,1,0,0,0,0],![0,0,0,0,1,0,0,0,0,0,0],![0,0,0,0,0,0,0,0,0,0,0],![0,0,0,0,0,0,0,0,0,0,0],![0,0,0,0,0,1,0,0,0,0,0],![0,0,0,0,0,0,0,0,0,0,0],![0,0,0,1,0,0,0,0,0,0,0],![0,1,0,0,0,0,0,0,0,0,0],![0,0,0,0,0,0,0,0,0,0,0],![0,0,1,0,0,0,0,0,0,0,0],![0,0,0,0,0,0,0,0,0,0,0]]
def kd585 : Fin 4 → Fin 5 → ℕ := ![![1,1,1,1,1],![4,2,1,1,1],![2,2,1,1,3],![2,2,1,1,1]]
def ka585 : Fin 4 → Fin 5 → ℤ := ![![0,0,0,1,0],![1,1,0,1,0],![1,1,0,1,1],![1,1,1,1,0]]
def ku585 : Fin 4 → Fin 5 → Fin 4 → ℤ := ![![![1,0,0,0],![0,1,0,0],![0,0,1,0],![0,0,0,0],![0,0,0,1]],![![1,3,0,-1],![0,0,2,-1],![1,0,0,0],![0,0,0,0],![0,1,0,0]],![![1,-1,2,-1],![0,0,2,-1],![1,0,0,0],![0,0,0,0],![1,-2,4,-1]],![![3,0,-2,0],![2,1,-2,0],![1,-1,-2,2],![0,0,0,0],![1,0,0,0]]]
def out585 : List (List U) := output (7 : U) children585
theorem cover585 (w : X → ℝ) (hw : w ∈ space vertices basis585) (hv : good w) : Located chart out585 w := by
  apply W160IntegerNode.internal vertices rows basis585 (7 : U) fs585 ix585 cb585 children585 1 (![0,0,0,1,0] : Fin 5 → ℤ) (by decide +kernel) (vertices_ok _) (by decide +kernel)
    dd585 du585 (by decide +kernel) kd585 ka585 ku585 (by decide +kernel) (by decide +kernel) _ w hw hv
  intro j
  fin_cases j
  · exact cover347
  · exact cover404
  · exact cover406
  · exact cover407

def basis586 : Fin 5 → U := ![1,40,43,44,45]
def fs586 : Fin 10 → H := ![20,22,19,17,4,21,13,14,6,10]
def ix586 : Fin 10 → Fin 3 := ![0,1,2,0,0,0,0,0,0,0]
def cb586 : Fin 3 → Fin 4 → U := ![basis341,basis346,basis348]
def children586 : Fin 3 → List (List U) := ![out341,out346,out348]
def dd586 : H → ℕ := ![15,1,15,5,1,20,1,15,20,10,1,1,1,1,1,1,1,1,1,1,1,1,1,1]
def du586 : H → Fin 10 → ℕ := ![![1,1,0,0,0,0,1,0,0,0],![0,0,0,0,0,0,0,0,0,0],![1,1,0,0,0,0,1,0,0,0],![0,0,0,1,0,0,0,0,5,0],![0,0,0,0,1,0,0,0,0,0],![2,0,0,1,0,0,0,0,5,3],![0,0,0,0,0,0,0,0,1,0],![1,1,0,0,0,0,1,0,0,0],![2,0,0,1,0,0,0,0,5,3],![0,0,0,1,0,0,1,1,0,0],![0,0,0,0,0,0,0,0,0,1],![0,0,0,0,0,0,1,0,0,1],![0,0,0,0,0,0,0,0,0,0],![0,0,0,0,0,0,1,0,0,0],![0,0,0,0,0,0,0,1,0,0],![0,0,0,0,0,0,0,0,0,0],![0,0,0,0,0,0,0,0,0,0],![0,0,0,1,0,0,0,0,0,0],![0,0,0,0,0,0,0,0,0,0],![0,0,1,0,0,0,0,0,0,0],![1,0,0,0,0,0,0,0,0,0],![0,0,0,0,0,1,0,0,0,0],![0,1,0,0,0,0,0,0,0,0],![0,0,0,0,0,1,0,0,0,0]]
def kd586 : Fin 3 → Fin 5 → ℕ := ![![1,4,1,1,1],![1,1,1,1,3],![1,1,1,3,1]]
def ka586 : Fin 3 → Fin 5 → ℤ := ![![0,2,0,0,0],![0,0,0,0,2],![0,0,0,2,0]]
def ku586 : Fin 3 → Fin 5 → Fin 4 → ℤ := ![![![1,0,0,0],![4,4,-3,-3],![0,1,0,0],![0,0,1,0],![0,0,0,1]],![![1,0,0,0],![0,1,0,0],![0,0,1,0],![0,0,0,1],![4,-4,4,-3]],![![1,0,0,0],![0,1,0,0],![0,0,1,0],![4,-4,4,-3],![0,0,0,1]]]
def out586 : List (List U) := output (73 : U) children586
theorem cover586 (w : X → ℝ) (hw : w ∈ space vertices basis586) (hv : good w) : Located chart out586 w := by
  apply W160IntegerNode.internal vertices rows basis586 (73 : U) fs586 ix586 cb586 children586 2 (![-4,4,-4,3,3] : Fin 5 → ℤ) (by decide +kernel) (vertices_ok _) (by decide +kernel)
    dd586 du586 (by decide +kernel) kd586 ka586 ku586 (by decide +kernel) (by decide +kernel) _ w hw hv
  intro j
  fin_cases j
  · exact cover341
  · exact cover346
  · exact cover348

def basis587 : Fin 5 → U := ![5,40,46,54,73]
def fs587 : Fin 6 → H := ![19,17,18,14,6,12]
def ix587 : Fin 6 → Fin 1 := ![0,0,0,0,0,0]
def cb587 : Fin 1 → Fin 4 → U := ![basis409]
def children587 : Fin 1 → List (List U) := ![out409]
def dd587 : H → ℕ := ![5,1,5,5,5,5,1,5,5,5,1,1,1,1,1,1,1,1,1,1,1,1,1,1]
def du587 : H → Fin 6 → ℕ := ![![1,1,0,0,5,0],![0,0,0,0,0,0],![1,1,1,0,5,1],![0,1,0,0,5,0],![0,1,0,0,5,1],![1,2,0,0,20,1],![0,0,0,0,1,0],![1,1,0,0,5,1],![1,1,0,1,10,1],![0,1,0,0,5,0],![0,0,0,1,5,1],![0,0,0,1,5,0],![0,0,0,0,0,1],![0,0,0,0,0,0],![0,0,0,1,0,0],![0,0,0,0,0,0],![0,0,0,0,0,0],![0,1,0,0,0,0],![0,0,1,0,0,0],![1,0,0,0,0,0],![2,2,0,0,15,1],![0,0,0,0,0,0],![1,1,1,0,0,1],![0,0,1,0,0,0]]
def kd587 : Fin 1 → Fin 5 → ℕ := ![![1,1,1,1,1]]
def ka587 : Fin 1 → Fin 5 → ℤ := ![![1,0,0,0,0]]
def ku587 : Fin 1 → Fin 5 → Fin 4 → ℤ := ![![![0,0,0,0],![1,0,0,0],![0,1,0,0],![0,0,1,0],![0,0,0,1]]]
def out587 : List (List U) := output (5 : U) children587
theorem cover587 (w : X → ℝ) (hw : w ∈ space vertices basis587) (hv : good w) : Located chart out587 w := by
  apply W160IntegerNode.internal vertices rows basis587 (5 : U) fs587 ix587 cb587 children587 1 (![1,0,0,0,0] : Fin 5 → ℤ) (by decide +kernel) (vertices_ok _) (by decide +kernel)
    dd587 du587 (by decide +kernel) kd587 ka587 ku587 (by decide +kernel) (by decide +kernel) _ w hw hv
  intro j
  fin_cases j
  · exact cover409

def basis588 : Fin 5 → U := ![1,40,46,54,73]
def fs588 : Fin 6 → H := ![19,17,18,21,14,6]
def ix588 : Fin 6 → Fin 1 := ![0,0,0,0,0,0]
def cb588 : Fin 1 → Fin 4 → U := ![basis349]
def children588 : Fin 1 → List (List U) := ![out349]
def dd588 : H → ℕ := ![10,1,10,5,5,10,1,10,10,10,1,1,1,1,1,1,1,1,1,1,2,1,1,1]
def du588 : H → Fin 6 → ℕ := ![![2,1,1,0,1,0],![0,0,0,0,0,0],![2,1,3,0,1,0],![0,1,0,0,0,5],![0,1,0,0,0,5],![2,1,3,0,3,10],![0,0,0,0,0,1],![2,1,1,0,1,0],![2,1,1,0,3,10],![0,1,1,0,1,0],![0,0,0,0,1,5],![0,0,0,0,1,5],![0,0,0,0,0,0],![0,0,0,0,0,0],![0,0,0,0,1,0],![0,0,0,0,0,0],![0,0,0,0,0,0],![0,1,0,0,0,0],![0,0,1,0,0,0],![1,0,0,0,0,0],![4,1,3,0,3,0],![0,0,0,1,0,0],![1,1,1,0,0,0],![0,0,1,1,0,0]]
def kd588 : Fin 1 → Fin 5 → ℕ := ![![1,1,1,1,1]]
def ka588 : Fin 1 → Fin 5 → ℤ := ![![0,0,0,0,1]]
def ku588 : Fin 1 → Fin 5 → Fin 4 → ℤ := ![![![1,0,0,0],![0,1,0,0],![0,0,1,0],![0,0,0,1],![0,0,0,0]]]
def out588 : List (List U) := output (73 : U) children588
theorem cover588 (w : X → ℝ) (hw : w ∈ space vertices basis588) (hv : good w) : Located chart out588 w := by
  apply W160IntegerNode.internal vertices rows basis588 (73 : U) fs588 ix588 cb588 children588 1 (![0,0,0,0,1] : Fin 5 → ℤ) (by decide +kernel) (vertices_ok _) (by decide +kernel)
    dd588 du588 (by decide +kernel) kd588 ka588 ku588 (by decide +kernel) (by decide +kernel) _ w hw hv
  intro j
  fin_cases j
  · exact cover349

def basis589 : Fin 5 → U := ![54,57,58,59,73]
def out589 : List (List U) := [List.ofFn basis589]
theorem cover589 (w : X → ℝ) (hw : w ∈ space vertices basis589) (hv : good w) : Located chart out589 w :=
  terminal vertices rows basis589 (![10,13,21,18,19] : Fin 5 → H) (by decide +kernel) w hw hv

def basis590 : Fin 5 → U := ![7,53,55,64,73]
def fs590 : Fin 6 → H := ![22,16,17,10,14,12]
def ix590 : Fin 6 → Fin 1 := ![0,0,0,0,0,0]
def cb590 : Fin 1 → Fin 4 → U := ![basis414]
def children590 : Fin 1 → List (List U) := ![out414]
def dd590 : H → ℕ := ![5,1,5,5,1,5,5,5,5,5,1,1,1,1,1,1,1,1,1,1,1,1,1,1]
def du590 : H → Fin 6 → ℕ := ![![1,1,0,0,1,0],![0,0,0,0,0,0],![1,0,0,0,1,1],![0,0,1,0,1,1],![0,0,0,0,0,0],![1,0,0,1,1,0],![0,1,0,0,1,1],![1,1,0,0,1,1],![1,0,0,1,1,0],![0,0,1,0,1,1],![0,0,0,1,0,0],![0,1,0,0,2,1],![0,0,0,0,0,1],![0,0,1,0,1,2],![0,0,0,0,1,0],![0,0,0,0,0,0],![0,1,0,0,0,0],![0,0,1,0,0,0],![0,0,0,0,0,0],![1,1,0,0,1,1],![2,0,0,1,1,0],![0,0,0,0,0,0],![1,0,0,0,0,0],![0,0,0,0,0,0]]
def kd590 : Fin 1 → Fin 5 → ℕ := ![![1,1,1,1,1]]
def ka590 : Fin 1 → Fin 5 → ℤ := ![![1,0,0,0,0]]
def ku590 : Fin 1 → Fin 5 → Fin 4 → ℤ := ![![![0,0,0,0],![1,0,0,0],![0,1,0,0],![0,0,1,0],![0,0,0,1]]]
def out590 : List (List U) := output (7 : U) children590
theorem cover590 (w : X → ℝ) (hw : w ∈ space vertices basis590) (hv : good w) : Located chart out590 w := by
  apply W160IntegerNode.internal vertices rows basis590 (7 : U) fs590 ix590 cb590 children590 1 (![1,0,0,0,0] : Fin 5 → ℤ) (by decide +kernel) (vertices_ok _) (by decide +kernel)
    dd590 du590 (by decide +kernel) kd590 ka590 ku590 (by decide +kernel) (by decide +kernel) _ w hw hv
  intro j
  fin_cases j
  · exact cover414

def basis591 : Fin 5 → U := ![53,55,56,64,73]
def fs591 : Fin 6 → H := ![22,16,17,10,21,14]
def ix591 : Fin 6 → Fin 1 := ![0,0,0,0,0,0]
def cb591 : Fin 1 → Fin 4 → U := ![basis414]
def children591 : Fin 1 → List (List U) := ![out414]
def dd591 : H → ℕ := ![5,1,5,5,1,5,5,5,5,5,1,1,1,1,1,1,1,1,1,1,1,1,1,1]
def du591 : H → Fin 6 → ℕ := ![![1,1,0,0,1,1],![0,0,0,0,0,0],![1,0,0,0,1,1],![0,0,1,0,2,1],![0,0,0,0,0,0],![1,0,0,1,1,1],![0,1,0,0,2,1],![1,1,0,0,1,1],![1,0,0,1,1,1],![0,0,1,0,1,1],![0,0,0,1,0,0],![0,1,0,0,2,2],![0,0,0,0,0,0],![0,0,1,0,2,1],![0,0,0,0,0,1],![0,0,0,0,0,0],![0,1,0,0,0,0],![0,0,1,0,0,0],![0,0,0,0,0,0],![1,1,0,0,2,1],![2,0,0,1,1,1],![0,0,0,0,1,0],![1,0,0,0,0,0],![0,0,0,0,1,0]]
def kd591 : Fin 1 → Fin 5 → ℕ := ![![1,1,1,1,1]]
def ka591 : Fin 1 → Fin 5 → ℤ := ![![0,0,1,0,0]]
def ku591 : Fin 1 → Fin 5 → Fin 4 → ℤ := ![![![1,0,0,0],![0,1,0,0],![0,0,0,0],![0,0,1,0],![0,0,0,1]]]
def out591 : List (List U) := output (56 : U) children591
theorem cover591 (w : X → ℝ) (hw : w ∈ space vertices basis591) (hv : good w) : Located chart out591 w := by
  apply W160IntegerNode.internal vertices rows basis591 (56 : U) fs591 ix591 cb591 children591 1 (![0,0,1,0,0] : Fin 5 → ℤ) (by decide +kernel) (vertices_ok _) (by decide +kernel)
    dd591 du591 (by decide +kernel) kd591 ka591 ku591 (by decide +kernel) (by decide +kernel) _ w hw hv
  intro j
  fin_cases j
  · exact cover414

def basis592 : Fin 5 → U := ![5,9,54,68,73]
def fs592 : Fin 6 → H := ![19,16,11,13,10,12]
def ix592 : Fin 6 → Fin 1 := ![0,0,0,0,0,0]
def cb592 : Fin 1 → Fin 4 → U := ![basis406]
def children592 : Fin 1 → List (List U) := ![out406]
def dd592 : H → ℕ := ![5,1,5,5,5,5,1,5,5,5,1,1,1,1,1,1,1,1,1,1,1,1,1,1]
def du592 : H → Fin 6 → ℕ := ![![1,1,1,0,0,0],![0,0,0,0,0,0],![1,0,1,0,0,1],![0,1,1,1,0,0],![0,1,1,0,0,1],![1,0,1,0,1,0],![0,0,0,0,0,0],![1,1,1,0,0,1],![1,0,1,0,1,0],![0,1,1,1,0,0],![0,0,0,0,1,0],![0,0,1,0,0,0],![0,0,0,0,0,1],![0,0,0,1,0,0],![0,0,1,0,0,0],![0,0,0,0,0,0],![0,1,0,0,0,0],![0,2,1,1,0,0],![0,0,0,0,0,0],![1,0,0,0,0,0],![2,0,1,0,1,0],![0,0,0,0,0,0],![1,1,1,0,0,1],![0,0,0,0,0,0]]
def kd592 : Fin 1 → Fin 5 → ℕ := ![![1,1,1,1,1]]
def ka592 : Fin 1 → Fin 5 → ℤ := ![![0,0,0,1,0]]
def ku592 : Fin 1 → Fin 5 → Fin 4 → ℤ := ![![![1,0,0,0],![0,1,0,0],![0,0,1,0],![0,0,0,0],![0,0,0,1]]]
def out592 : List (List U) := output (68 : U) children592
theorem cover592 (w : X → ℝ) (hw : w ∈ space vertices basis592) (hv : good w) : Located chart out592 w := by
  apply W160IntegerNode.internal vertices rows basis592 (68 : U) fs592 ix592 cb592 children592 1 (![0,0,0,1,0] : Fin 5 → ℤ) (by decide +kernel) (vertices_ok _) (by decide +kernel)
    dd592 du592 (by decide +kernel) kd592 ka592 ku592 (by decide +kernel) (by decide +kernel) _ w hw hv
  intro j
  fin_cases j
  · exact cover406

def basis593 : Fin 5 → U := ![5,54,59,68,73]
def out593 : List (List U) := [List.ofFn basis593]
theorem cover593 (w : X → ℝ) (hw : w ∈ space vertices basis593) (hv : good w) : Located chart out593 w :=
  terminal vertices rows basis593 (![12,11,18,16,19] : Fin 5 → H) (by decide +kernel) w hw hv

def basis594 : Fin 5 → U := ![54,57,59,68,73]
def out594 : List (List U) := [List.ofFn basis594]
theorem cover594 (w : X → ℝ) (hw : w ∈ space vertices basis594) (hv : good w) : Located chart out594 w :=
  terminal vertices rows basis594 (![10,13,18,16,19] : Fin 5 → H) (by decide +kernel) w hw hv

def basis595 : Fin 5 → U := ![57,58,59,68,73]
def out595 : List (List U) := [List.ofFn basis595]
theorem cover595 (w : X → ℝ) (hw : w ∈ space vertices basis595) (hv : good w) : Located chart out595 w :=
  terminal vertices rows basis595 (![11,21,18,16,19] : Fin 5 → H) (by decide +kernel) w hw hv

def basis596 : Fin 5 → U := ![0,5,41,51,64]
def fs596 : Fin 8 → H := ![22,19,2,16,17,6,18,12]
def ix596 : Fin 8 → Fin 3 := ![0,0,0,0,0,1,0,2]
def cb596 : Fin 3 → Fin 4 → U := ![basis408,basis418,basis420]
def children596 : Fin 3 → List (List U) := ![out408,out418,out420]
def dd596 : H → ℕ := ![10,1,1,10,10,5,1,10,5,10,1,1,1,1,1,1,1,1,1,1,1,1,1,1]
def du596 : H → Fin 8 → ℕ := ![![0,2,0,0,1,0,1,0],![0,0,0,0,0,0,0,0],![0,0,1,0,0,0,0,0],![0,0,0,0,1,0,1,0],![0,0,0,0,1,0,1,2],![0,1,0,0,0,0,2,1],![0,0,0,0,0,1,0,0],![1,1,0,1,0,0,0,1],![0,1,0,0,0,0,1,1],![0,0,0,0,1,0,1,0],![0,0,0,0,0,5,0,1],![0,0,0,0,0,5,0,0],![0,0,0,0,0,0,0,1],![0,0,0,0,0,0,0,0],![0,0,0,0,0,0,0,0],![0,0,0,0,0,0,0,0],![0,0,0,1,0,0,0,0],![0,0,0,0,1,0,0,0],![0,0,0,0,0,0,1,0],![0,1,0,0,0,0,0,0],![0,1,5,0,0,0,0,0],![0,0,0,0,0,0,0,0],![1,0,0,0,0,0,0,0],![0,0,0,0,0,0,1,0]]
def kd596 : Fin 3 → Fin 5 → ℕ := ![![1,1,3,1,1],![1,1,3,1,1],![1,2,1,1,1]]
def ka596 : Fin 3 → Fin 5 → ℤ := ![![1,0,2,1,1],![1,0,3,1,1],![1,2,0,0,0]]
def ku596 : Fin 3 → Fin 5 → Fin 4 → ℤ := ![![![0,0,0,0],![1,0,0,0],![-2,3,0,0],![-1,0,1,0],![-1,0,0,1]],![![0,0,0,0],![1,0,0,0],![-3,4,-1,0],![-1,1,0,0],![-1,0,0,1]],![![0,0,0,0],![-3,3,0,0],![1,0,0,0],![0,0,1,0],![0,0,0,1]]]
def out596 : List (List U) := output (0 : U) children596
theorem cover596 (w : X → ℝ) (hw : w ∈ space vertices basis596) (hv : good w) : Located chart out596 w := by
  apply W160IntegerNode.internal vertices rows basis596 (0 : U) fs596 ix596 cb596 children596 1 (![1,0,0,0,0] : Fin 5 → ℤ) (by decide +kernel) (vertices_ok _) (by decide +kernel)
    dd596 du596 (by decide +kernel) kd596 ka596 ku596 (by decide +kernel) (by decide +kernel) _ w hw hv
  intro j
  fin_cases j
  · exact cover408
  · exact cover418
  · exact cover420

def basis597 : Fin 5 → U := ![40,41,46,50,64]
def fs597 : Fin 8 → H := ![22,19,2,16,17,6,18,14]
def ix597 : Fin 8 → Fin 3 := ![0,0,0,0,0,1,0,2]
def cb597 : Fin 3 → Fin 4 → U := ![basis359,basis419,basis420]
def children597 : Fin 3 → List (List U) := ![out359,out419,out420]
def dd597 : H → ℕ := ![10,1,1,10,10,5,1,10,5,10,1,1,1,1,1,1,1,1,1,1,1,1,1,1]
def du597 : H → Fin 8 → ℕ := ![![1,1,0,1,0,0,0,1],![0,0,0,0,0,0,0,0],![0,0,1,0,0,0,0,0],![0,0,0,0,1,0,1,1],![0,0,0,0,1,0,1,1],![0,1,0,0,0,0,2,2],![0,0,0,0,0,1,0,0],![1,1,0,1,0,0,0,1],![0,1,0,0,0,0,1,2],![0,0,0,0,1,0,1,1],![0,0,0,0,0,5,0,1],![0,0,0,0,0,5,0,1],![0,0,0,0,0,0,0,0],![0,0,0,0,0,0,0,0],![0,0,0,0,0,0,0,1],![0,0,0,0,0,0,0,0],![0,0,0,1,0,0,0,0],![0,0,0,0,1,0,0,0],![0,0,0,0,0,0,1,0],![0,1,0,0,0,0,0,0],![0,1,5,0,0,0,0,1],![0,0,0,0,0,0,0,0],![1,0,0,0,0,0,0,0],![0,0,0,0,0,0,1,0]]
def kd597 : Fin 3 → Fin 5 → ℕ := ![![1,3,3,1,1],![1,3,3,2,1],![1,1,1,4,1]]
def ka597 : Fin 3 → Fin 5 → ℤ := ![![1,3,9,0,0],![1,9,3,3,3],![1,0,0,3,0]]
def ku597 : Fin 3 → Fin 5 → Fin 4 → ℤ := ![![![0,0,0,0],![-4,4,0,0],![-12,4,0,2],![1,0,0,0],![0,0,1,0]],![![0,0,0,0],![-12,4,2,0],![-4,4,0,0],![-2,0,1,0],![-4,0,1,1]],![![0,0,0,0],![1,0,0,0],![0,1,0,0],![-3,0,4,0],![0,0,0,1]]]
def out597 : List (List U) := output (40 : U) children597
theorem cover597 (w : X → ℝ) (hw : w ∈ space vertices basis597) (hv : good w) : Located chart out597 w := by
  apply W160IntegerNode.internal vertices rows basis597 (40 : U) fs597 ix597 cb597 children597 1 (![1,0,0,0,0] : Fin 5 → ℤ) (by decide +kernel) (vertices_ok _) (by decide +kernel)
    dd597 du597 (by decide +kernel) kd597 ka597 ku597 (by decide +kernel) (by decide +kernel) _ w hw hv
  intro j
  fin_cases j
  · exact cover359
  · exact cover419
  · exact cover420

def basis598 : Fin 5 → U := ![7,9,43,55,66]
def fs598 : Fin 8 → H := ![22,19,20,16,4,6,14,12]
def ix598 : Fin 8 → Fin 3 := ![0,0,0,0,0,1,0,2]
def cb598 : Fin 3 → Fin 4 → U := ![basis357,basis416,basis422]
def children598 : Fin 3 → List (List U) := ![out357,out416,out422]
def dd598 : H → ℕ := ![10,1,10,5,1,10,1,5,10,5,1,1,1,1,1,1,1,1,1,1,1,1,1,1]
def du598 : H → Fin 8 → ℕ := ![![0,0,1,2,0,0,1,0],![0,0,0,0,0,0,0,0],![0,0,1,0,0,0,1,2],![0,0,0,1,0,0,2,1],![0,0,0,0,1,0,0,0],![0,0,1,0,0,0,1,0],![0,0,0,0,0,1,0,0],![1,0,0,0,0,5,0,0],![0,0,1,0,0,0,1,0],![0,0,0,1,0,0,2,1],![0,0,0,0,0,0,0,0],![0,0,0,0,0,5,1,0],![0,0,0,0,0,0,0,1],![0,0,0,0,0,5,1,1],![0,0,0,0,0,0,1,0],![0,0,0,0,0,0,0,0],![0,0,0,1,0,0,0,0],![0,0,0,1,5,0,1,0],![0,0,0,0,0,0,0,0],![0,1,0,0,0,0,0,0],![0,0,1,0,0,0,0,0],![0,0,0,0,0,0,0,0],![1,0,0,0,0,0,0,0],![0,0,0,0,0,0,0,0]]
def kd598 : Fin 3 → Fin 5 → ℕ := ![![1,1,1,2,1],![1,1,3,2,1],![1,1,1,1,1]]
def ka598 : Fin 3 → Fin 5 → ℤ := ![![1,0,0,1,1],![1,0,1,1,1],![1,1,0,0,0]]
def ku598 : Fin 3 → Fin 5 → Fin 4 → ℤ := ![![![0,0,0,0],![1,0,0,0],![0,1,0,0],![-1,0,2,0],![-1,0,0,1]],![![0,0,0,0],![1,0,0,0],![-1,4,0,-1],![-1,2,0,0],![-1,0,1,0]],![![0,0,0,0],![0,-2,2,0],![1,0,0,0],![0,1,0,0],![0,0,0,1]]]
def out598 : List (List U) := output (7 : U) children598
theorem cover598 (w : X → ℝ) (hw : w ∈ space vertices basis598) (hv : good w) : Located chart out598 w := by
  apply W160IntegerNode.internal vertices rows basis598 (7 : U) fs598 ix598 cb598 children598 1 (![1,0,0,0,0] : Fin 5 → ℤ) (by decide +kernel) (vertices_ok _) (by decide +kernel)
    dd598 du598 (by decide +kernel) kd598 ka598 ku598 (by decide +kernel) (by decide +kernel) _ w hw hv
  intro j
  fin_cases j
  · exact cover357
  · exact cover416
  · exact cover422

def basis599 : Fin 5 → U := ![43,44,45,55,66]
def fs599 : Fin 8 → H := ![22,19,20,16,4,6,21,14]
def ix599 : Fin 8 → Fin 3 := ![0,0,0,0,0,1,0,2]
def cb599 : Fin 3 → Fin 4 → U := ![basis412,basis417,basis423]
def children599 : Fin 3 → List (List U) := ![out412,out417,out423]
def dd599 : H → ℕ := ![10,1,10,5,1,10,1,10,10,5,1,1,1,1,1,1,1,1,1,1,1,1,1,1]
def du599 : H → Fin 8 → ℕ := ![![1,1,0,1,0,0,0,1],![0,0,0,0,0,0,0,0],![0,0,1,0,0,0,1,1],![0,0,0,1,0,0,2,2],![0,0,0,0,1,0,0,0],![0,0,1,0,0,0,1,1],![0,0,0,0,0,1,0,0],![1,1,0,1,0,0,0,1],![0,0,1,0,0,0,1,1],![0,0,0,1,0,0,1,2],![0,0,0,0,0,0,0,0],![0,0,0,0,0,5,0,1],![0,0,0,0,0,0,0,0],![0,0,0,0,0,5,0,1],![0,0,0,0,0,0,0,1],![0,0,0,0,0,0,0,0],![0,0,0,1,0,0,0,0],![0,0,0,1,5,0,0,1],![0,0,0,0,0,0,0,0],![0,1,0,0,0,0,0,0],![0,0,1,0,0,0,0,0],![0,0,0,0,0,0,1,0],![1,0,0,0,0,0,0,0],![0,0,0,0,0,0,1,0]]
def kd599 : Fin 3 → Fin 5 → ℕ := ![![1,3,3,1,1],![1,3,3,2,1],![1,1,1,4,1]]
def ka599 : Fin 3 → Fin 5 → ℤ := ![![1,3,9,0,0],![1,9,3,3,3],![1,0,0,3,0]]
def ku599 : Fin 3 → Fin 5 → Fin 4 → ℤ := ![![![0,0,0,0],![-4,4,0,0],![-12,4,0,2],![1,0,0,0],![0,0,1,0]],![![0,0,0,0],![-12,4,0,2],![-4,4,0,0],![-2,0,0,1],![-4,0,1,1]],![![0,0,0,0],![1,0,0,0],![0,1,0,0],![-3,0,4,0],![0,0,0,1]]]
def out599 : List (List U) := output (43 : U) children599
theorem cover599 (w : X → ℝ) (hw : w ∈ space vertices basis599) (hv : good w) : Located chart out599 w := by
  apply W160IntegerNode.internal vertices rows basis599 (43 : U) fs599 ix599 cb599 children599 1 (![1,0,0,0,0] : Fin 5 → ℤ) (by decide +kernel) (vertices_ok _) (by decide +kernel)
    dd599 du599 (by decide +kernel) kd599 ka599 ku599 (by decide +kernel) (by decide +kernel) _ w hw hv
  intro j
  fin_cases j
  · exact cover412
  · exact cover417
  · exact cover423

def basis600 : Fin 5 → U := ![0,5,7,9,64]
def fs600 : Fin 12 → H := ![0,22,19,20,2,16,17,4,6,13,10,12]
def ix600 : Fin 12 → Fin 5 := ![0,0,0,0,0,0,0,1,2,0,3,4]
def cb600 : Fin 5 → Fin 4 → U := ![basis402,basis413,basis415,basis421,basis424]
def children600 : Fin 5 → List (List U) := ![out402,out413,out415,out421,out424]
def dd600 : H → ℕ := ![1,1,1,10,1,10,1,5,10,10,1,1,1,1,1,1,1,1,1,1,1,1,1,1]
def du600 : H → Fin 12 → ℕ := ![![1,0,0,0,0,0,0,0,0,0,0,0],![0,0,0,0,0,0,0,0,0,0,0,0],![0,0,0,0,1,0,0,0,0,0,0,0],![0,0,0,0,0,0,1,0,0,1,0,0],![0,0,0,0,0,0,0,1,0,0,0,0],![0,0,0,1,0,0,0,0,0,0,1,0],![0,0,0,0,0,0,0,0,1,0,0,0],![5,0,0,0,0,0,0,0,0,0,0,1],![0,0,0,1,0,0,0,0,0,0,1,0],![0,0,0,0,0,0,1,0,0,1,0,0],![0,0,0,0,0,0,0,0,0,0,1,0],![0,0,0,0,0,0,0,0,5,0,0,0],![0,0,0,0,0,0,0,0,0,0,0,1],![0,0,0,0,0,0,0,0,0,1,0,0],![0,0,0,0,0,0,0,0,0,0,0,0],![0,0,0,0,0,0,0,0,0,0,0,0],![0,0,0,0,0,1,0,0,0,0,0,0],![0,0,0,0,0,0,1,0,0,0,0,0],![0,0,0,0,0,0,0,0,0,0,0,0],![0,0,1,0,0,0,0,0,0,0,0,0],![0,0,0,1,0,0,0,0,0,0,0,0],![0,0,0,0,0,0,0,0,0,0,0,0],![0,1,0,0,0,0,0,0,0,0,0,0],![0,0,0,0,0,0,0,0,0,0,0,0]]
def kd600 : Fin 5 → Fin 5 → ℕ := ![![1,1,1,1,1],![1,1,1,1,1],![1,1,1,1,1],![1,2,1,1,2],![1,1,1,1,1]]
def ka600 : Fin 5 → Fin 5 → ℤ := ![![1,0,0,0,1],![1,1,0,1,0],![1,0,1,0,1],![1,1,0,0,1],![1,1,1,1,0]]
def ku600 : Fin 5 → Fin 5 → Fin 4 → ℤ := ![![![0,0,0,0],![1,0,0,0],![0,1,0,0],![0,0,1,0],![-1,0,0,1]],![![0,0,0,0],![0,-1,0,1],![1,0,0,0],![0,-2,1,1],![0,1,0,0]],![![0,0,0,0],![1,0,0,0],![-2,2,-1,1],![0,1,0,0],![-1,0,0,1]],![![0,0,0,0],![0,1,-1,1],![1,0,0,0],![0,1,0,0],![0,-1,1,1]],![![0,0,0,0],![-1,0,0,1],![-2,2,-1,1],![-2,1,0,1],![1,0,0,0]]]
def out600 : List (List U) := output (0 : U) children600
theorem cover600 (w : X → ℝ) (hw : w ∈ space vertices basis600) (hv : good w) : Located chart out600 w := by
  apply W160IntegerNode.internal vertices rows basis600 (0 : U) fs600 ix600 cb600 children600 1 (![1,0,0,0,0] : Fin 5 → ℤ) (by decide +kernel) (vertices_ok _) (by decide +kernel)
    dd600 du600 (by decide +kernel) kd600 ka600 ku600 (by decide +kernel) (by decide +kernel) _ w hw hv
  intro j
  fin_cases j
  · exact cover402
  · exact cover413
  · exact cover415
  · exact cover421
  · exact cover424

def basis601 : Fin 5 → U := ![40,43,50,53,54]
def fs601 : Fin 11 → H := ![22,19,20,2,16,17,4,6,13,10,14]
def ix601 : Fin 11 → Fin 4 := ![0,0,0,0,1,2,3,0,0,0,0]
def cb601 : Fin 4 → Fin 4 → U := ![basis352,basis407,basis411,basis414]
def children601 : Fin 4 → List (List U) := ![out352,out407,out411,out414]
def dd601 : H → ℕ := ![5,1,1,10,1,10,1,5,10,10,1,1,1,1,1,1,1,1,1,1,1,1,1,1]
def du601 : H → Fin 11 → ℕ := ![![1,0,0,0,0,0,0,5,0,0,0],![0,0,0,0,0,0,0,0,0,0,0],![0,0,0,1,0,0,0,0,0,0,0],![0,0,0,0,0,1,0,0,1,0,1],![0,0,0,0,0,0,1,0,0,0,0],![0,0,1,0,0,0,0,0,0,1,1],![0,0,0,0,0,0,0,1,0,0,0],![1,0,0,0,0,0,0,5,0,0,0],![0,0,1,0,0,0,0,0,0,1,1],![0,0,0,0,0,1,0,0,1,0,1],![0,0,0,0,0,0,0,0,0,1,0],![0,0,0,0,0,0,0,5,0,0,1],![0,0,0,0,0,0,0,0,0,0,0],![0,0,0,0,0,0,0,0,1,0,0],![0,0,0,0,0,0,0,0,0,0,1],![0,0,0,0,0,0,0,0,0,0,0],![0,0,0,0,1,0,0,0,0,0,0],![0,0,0,0,0,1,0,0,0,0,0],![0,0,0,0,0,0,0,0,0,0,0],![0,1,0,0,0,0,0,0,0,0,0],![0,0,1,0,0,0,0,0,0,0,0],![0,0,0,0,0,0,0,0,0,0,0],![1,0,0,0,0,0,0,0,0,0,0],![0,0,0,0,0,0,0,0,0,0,0]]
def kd601 : Fin 4 → Fin 5 → ℕ := ![![1,1,1,1,2],![1,1,2,1,1],![1,2,4,1,4],![3,3,2,1,2]]
def ka601 : Fin 4 → Fin 5 → ℤ := ![![0,0,0,0,1],![0,0,1,0,0],![0,1,1,0,1],![1,1,1,0,1]]
def ku601 : Fin 4 → Fin 5 → Fin 4 → ℤ := ![![![1,0,0,0],![0,1,0,0],![0,0,1,0],![0,0,0,1],![3,0,-2,0]],![![1,0,0,0],![0,1,0,0],![3,0,0,-2],![0,0,1,0],![0,0,0,1]],![![1,0,0,0],![-1,4,-1,-1],![3,0,1,-1],![0,1,0,0],![3,0,-1,1]],![![8,-4,-1,-1],![2,2,-1,-1],![4,-2,0,-1],![1,0,0,0],![4,-2,-1,0]]]
def out601 : List (List U) := output (68 : U) children601
theorem cover601 (w : X → ℝ) (hw : w ∈ space vertices basis601) (hv : good w) : Located chart out601 w := by
  apply W160IntegerNode.internal vertices rows basis601 (68 : U) fs601 ix601 cb601 children601 1 (![-3,0,2,0,2] : Fin 5 → ℤ) (by decide +kernel) (vertices_ok _) (by decide +kernel)
    dd601 du601 (by decide +kernel) kd601 ka601 ku601 (by decide +kernel) (by decide +kernel) _ w hw hv
  intro j
  fin_cases j
  · exact cover352
  · exact cover407
  · exact cover411
  · exact cover414

def basis602 : Fin 5 → U := ![53,55,56,71,73]
def out602 : List (List U) := [List.ofFn basis602]
theorem cover602 (w : X → ℝ) (hw : w ∈ space vertices basis602) (hv : good w) : Located chart out602 w :=
  terminal vertices rows basis602 (![10,17,23,15,22] : Fin 5 → H) (by decide +kernel) w hw hv

def basis603 : Fin 5 → U := ![55,56,66,71,73]
def out603 : List (List U) := [List.ofFn basis603]
theorem cover603 (w : X → ℝ) (hw : w ∈ space vertices basis603) (hv : good w) : Located chart out603 w :=
  terminal vertices rows basis603 (![14,23,16,15,22] : Fin 5 → H) (by decide +kernel) w hw hv

def basis604 : Fin 5 → U := ![44,45,56,66,67]
def fs604 : Fin 8 → H := ![19,20,22,15,6,4,16,23]
def ix604 : Fin 8 → Fin 2 := ![0,0,0,0,0,1,0,0]
def cb604 : Fin 2 → Fin 4 → U := ![basis423,basis427]
def children604 : Fin 2 → List (List U) := ![out423,out427]
def dd604 : H → ℕ := ![10,1,10,5,1,10,1,10,10,5,1,1,1,1,1,1,1,1,1,1,1,1,1,1]
def du604 : H → Fin 8 → ℕ := ![![1,0,1,2,0,0,1,0],![0,0,0,0,0,0,0,0],![0,1,0,0,0,0,0,1],![0,0,0,1,0,0,1,2],![0,0,0,0,0,1,0,0],![0,1,0,0,0,0,0,1],![0,0,0,0,1,0,0,0],![1,0,1,0,0,0,1,0],![0,1,0,2,0,0,0,1],![0,0,0,1,0,0,1,1],![0,0,0,0,0,0,0,0],![0,0,0,0,5,0,0,0],![0,0,0,0,0,0,0,0],![0,0,0,0,5,0,0,0],![0,0,0,0,0,0,0,0],![0,0,0,1,0,0,0,0],![0,0,0,0,0,0,1,0],![0,0,0,0,0,5,1,0],![0,0,0,0,0,0,0,0],![1,0,0,0,0,0,0,0],![0,1,0,0,0,0,0,0],![0,0,0,1,0,0,0,1],![0,0,1,0,0,0,0,0],![0,0,0,0,0,0,0,1]]
def kd604 : Fin 2 → Fin 5 → ℕ := ![![1,1,1,1,1],![3,3,1,1,1]]
def ka604 : Fin 2 → Fin 5 → ℤ := ![![0,0,0,0,1],![1,3,0,0,1]]
def ku604 : Fin 2 → Fin 5 → Fin 4 → ℤ := ![![![1,0,0,0],![0,1,0,0],![0,0,1,0],![0,0,0,1],![0,0,0,0]],![![4,0,-2,0],![4,0,-6,2],![1,0,0,0],![0,1,0,0],![0,0,0,0]]]
def out604 : List (List U) := output (67 : U) children604
theorem cover604 (w : X → ℝ) (hw : w ∈ space vertices basis604) (hv : good w) : Located chart out604 w := by
  apply W160IntegerNode.internal vertices rows basis604 (67 : U) fs604 ix604 cb604 children604 1 (![0,0,0,0,1] : Fin 5 → ℤ) (by decide +kernel) (vertices_ok _) (by decide +kernel)
    dd604 du604 (by decide +kernel) kd604 ka604 ku604 (by decide +kernel) (by decide +kernel) _ w hw hv
  intro j
  fin_cases j
  · exact cover423
  · exact cover427

def basis605 : Fin 5 → U := ![2,3,5,7,40]
def fs605 : Fin 8 → H := ![0,19,22,15,13,4,14,12]
def ix605 : Fin 8 → Fin 3 := ![0,0,0,0,0,1,0,2]
def cb605 : Fin 3 → Fin 4 → U := ![basis371,basis426,basis430]
def children605 : Fin 3 → List (List U) := ![out371,out426,out430]
def dd605 : H → ℕ := ![1,1,15,10,1,10,10,15,5,10,1,2,1,1,1,1,1,1,1,1,1,1,1,1]
def du605 : H → Fin 8 → ℕ := ![![1,0,0,0,0,0,0,0],![0,0,0,0,0,0,0,0],![5,0,2,0,1,0,1,1],![0,0,0,1,1,0,1,0],![0,0,0,0,0,1,0,0],![5,0,1,0,0,5,3,0],![0,0,0,1,1,0,1,0],![5,0,2,0,1,0,1,1],![5,0,0,0,0,5,1,0],![0,0,0,1,1,0,1,0],![0,0,0,0,0,5,1,0],![0,0,0,1,1,0,3,0],![0,0,0,0,0,0,0,1],![0,0,0,0,1,0,0,0],![0,0,0,0,0,0,1,0],![0,0,0,1,0,0,0,0],![0,0,0,0,0,0,0,0],![0,0,0,0,0,0,0,0],![0,0,0,0,0,0,0,0],![0,1,0,0,0,0,0,0],![5,0,1,0,0,0,1,0],![0,0,0,1,0,0,0,0],![0,0,1,0,0,0,0,0],![0,0,0,0,0,0,0,0]]
def kd605 : Fin 3 → Fin 5 → ℕ := ![![1,1,1,1,1],![2,1,1,1,3],![2,4,1,1,1]]
def ka605 : Fin 3 → Fin 5 → ℤ := ![![0,0,1,0,0],![1,1,1,0,1],![1,4,1,1,0]]
def ku605 : Fin 3 → Fin 5 → Fin 4 → ℤ := ![![![1,0,0,0],![0,1,0,0],![0,0,0,0],![0,0,1,0],![0,0,0,1]],![![0,2,0,-1],![0,0,1,-1],![0,0,0,0],![1,0,0,0],![-1,4,0,-1]],![![0,2,0,-1],![-3,4,3,-4],![0,0,0,0],![-3,4,0,-1],![1,0,0,0]]]
def out605 : List (List U) := output (5 : U) children605
theorem cover605 (w : X → ℝ) (hw : w ∈ space vertices basis605) (hv : good w) : Located chart out605 w := by
  apply W160IntegerNode.internal vertices rows basis605 (5 : U) fs605 ix605 cb605 children605 1 (![0,0,1,0,0] : Fin 5 → ℤ) (by decide +kernel) (vertices_ok _) (by decide +kernel)
    dd605 du605 (by decide +kernel) kd605 ka605 ku605 (by decide +kernel) (by decide +kernel) _ w hw hv
  intro j
  fin_cases j
  · exact cover371
  · exact cover426
  · exact cover430

def basis606 : Fin 5 → U := ![1,40,53,69,73]
def fs606 : Fin 6 → H := ![22,15,13,4,23,14]
def ix606 : Fin 6 → Fin 1 := ![0,0,0,0,0,0]
def cb606 : Fin 1 → Fin 4 → U := ![basis372]
def children606 : Fin 1 → List (List U) := ![out372]
def dd606 : H → ℕ := ![10,1,10,10,1,5,10,10,5,10,1,2,1,1,1,1,1,1,1,1,2,1,1,1]
def du606 : H → Fin 6 → ℕ := ![![2,3,1,0,0,1],![0,0,0,0,0,0],![2,1,1,0,0,1],![0,1,1,0,2,1],![0,0,0,1,0,0],![1,1,0,0,1,2],![0,1,1,0,2,1],![2,1,1,0,0,1],![1,2,0,0,1,2],![0,1,1,0,0,1],![0,0,0,5,0,1],![0,1,1,0,2,3],![0,0,0,0,0,0],![0,0,1,0,0,0],![0,0,0,0,0,1],![0,1,0,0,0,0],![0,0,0,0,0,0],![0,0,0,0,0,0],![0,0,0,0,0,0],![1,1,1,0,0,0],![4,3,1,0,0,3],![0,1,0,0,1,0],![1,0,0,0,0,0],![0,0,0,0,1,0]]
def kd606 : Fin 1 → Fin 5 → ℕ := ![![1,1,1,1,1]]
def ka606 : Fin 1 → Fin 5 → ℤ := ![![0,0,0,0,1]]
def ku606 : Fin 1 → Fin 5 → Fin 4 → ℤ := ![![![1,0,0,0],![0,1,0,0],![0,0,1,0],![0,0,0,1],![0,0,0,0]]]
def out606 : List (List U) := output (73 : U) children606
theorem cover606 (w : X → ℝ) (hw : w ∈ space vertices basis606) (hv : good w) : Located chart out606 w := by
  apply W160IntegerNode.internal vertices rows basis606 (73 : U) fs606 ix606 cb606 children606 1 (![0,0,0,0,1] : Fin 5 → ℤ) (by decide +kernel) (vertices_ok _) (by decide +kernel)
    dd606 du606 (by decide +kernel) kd606 ka606 ku606 (by decide +kernel) (by decide +kernel) _ w hw hv
  intro j
  fin_cases j
  · exact cover372

def basis607 : Fin 5 → U := ![5,9,15,16,72]
def fs607 : Fin 6 → H := ![0,19,15,1,17,10]
def ix607 : Fin 6 → Fin 1 := ![0,0,0,0,0,0]
def cb607 : Fin 1 → Fin 4 → U := ![basis433]
def children607 : Fin 1 → List (List U) := ![out433]
def dd607 : H → ℕ := ![1,1,5,5,5,5,1,5,5,5,1,1,1,1,1,1,1,1,1,1,1,1,1,1]
def du607 : H → Fin 6 → ℕ := ![![1,0,0,0,0,0],![0,0,0,1,0,0],![5,0,0,20,1,1],![0,0,0,5,1,0],![0,0,0,5,1,1],![5,0,0,5,0,1],![0,0,0,1,0,0],![0,1,0,5,1,1],![5,0,0,5,0,1],![0,0,1,10,1,0],![0,0,0,0,0,1],![0,0,0,0,0,0],![0,0,0,15,1,1],![0,0,0,15,1,0],![0,0,0,0,0,0],![0,0,1,0,0,0],![0,0,0,0,0,0],![0,0,0,0,1,0],![0,0,1,5,0,0],![0,1,0,0,0,0],![5,1,0,0,0,1],![0,0,0,0,0,0],![0,1,0,0,1,1],![0,0,0,0,0,0]]
def kd607 : Fin 1 → Fin 5 → ℕ := ![![1,1,1,1,1]]
def ka607 : Fin 1 → Fin 5 → ℤ := ![![1,0,0,0,0]]
def ku607 : Fin 1 → Fin 5 → Fin 4 → ℤ := ![![![0,0,0,0],![1,0,0,0],![0,1,0,0],![0,0,1,0],![0,0,0,1]]]
def out607 : List (List U) := output (5 : U) children607
theorem cover607 (w : X → ℝ) (hw : w ∈ space vertices basis607) (hv : good w) : Located chart out607 w := by
  apply W160IntegerNode.internal vertices rows basis607 (5 : U) fs607 ix607 cb607 children607 1 (![1,0,0,0,0] : Fin 5 → ℤ) (by decide +kernel) (vertices_ok _) (by decide +kernel)
    dd607 du607 (by decide +kernel) kd607 ka607 ku607 (by decide +kernel) (by decide +kernel) _ w hw hv
  intro j
  fin_cases j
  · exact cover433

def basis608 : Fin 5 → U := ![5,40,46,72,73]
def out608 : List (List U) := [List.ofFn basis608]
theorem cover608 (w : X → ℝ) (hw : w ∈ space vertices basis608) (hv : good w) : Located chart out608 w :=
  terminal vertices rows basis608 (![12,14,23,15,19] : Fin 5 → H) (by decide +kernel) w hw hv

def basis609 : Fin 5 → U := ![5,6,7,9,47]
def fs609 : Fin 8 → H := ![0,20,22,19,15,17,6,10]
def ix609 : Fin 8 → Fin 2 := ![0,0,0,0,0,0,1,0]
def cb609 : Fin 2 → Fin 4 → U := ![basis377,basis432]
def children609 : Fin 2 → List (List U) := ![out377,out432]
def dd609 : H → ℕ := ![1,1,5,5,5,5,1,5,5,5,1,1,1,1,1,1,1,1,1,1,1,1,1,1]
def du609 : H → Fin 8 → ℕ := ![![1,0,0,0,0,0,0,0],![0,0,0,0,0,0,0,0],![5,0,0,0,0,1,5,1],![0,0,0,0,0,1,5,0],![0,0,0,0,0,1,0,1],![5,0,0,0,0,0,0,1],![0,0,0,0,0,0,1,0],![0,0,1,0,0,0,5,0],![5,0,0,0,0,0,0,1],![0,0,0,0,1,1,5,0],![0,0,0,0,0,0,0,1],![0,0,0,0,0,0,5,0],![0,0,0,0,0,1,5,1],![0,0,0,0,0,1,10,0],![0,0,0,0,0,0,0,0],![0,0,0,0,1,0,0,0],![0,0,0,0,0,0,0,0],![0,0,0,0,0,1,0,0],![0,0,0,0,1,0,0,0],![0,0,0,1,0,0,0,0],![0,1,0,0,0,0,0,0],![0,0,0,0,0,0,0,0],![0,0,1,0,0,0,0,0],![0,0,0,0,0,0,0,0]]
def kd609 : Fin 2 → Fin 5 → ℕ := ![![1,1,1,1,1],![1,2,1,1,3]]
def ka609 : Fin 2 → Fin 5 → ℤ := ![![0,0,1,0,0],![0,1,1,0,1]]
def ku609 : Fin 2 → Fin 5 → Fin 4 → ℤ := ![![![1,0,0,0],![0,1,0,0],![0,0,0,0],![0,0,1,0],![0,0,0,1]],![![1,0,0,0],![1,0,1,-1],![0,0,0,0],![0,1,0,0],![0,1,2,-1]]]
def out609 : List (List U) := output (7 : U) children609
theorem cover609 (w : X → ℝ) (hw : w ∈ space vertices basis609) (hv : good w) : Located chart out609 w := by
  apply W160IntegerNode.internal vertices rows basis609 (7 : U) fs609 ix609 cb609 children609 1 (![0,0,1,0,0] : Fin 5 → ℤ) (by decide +kernel) (vertices_ok _) (by decide +kernel)
    dd609 du609 (by decide +kernel) kd609 ka609 ku609 (by decide +kernel) (by decide +kernel) _ w hw hv
  intro j
  fin_cases j
  · exact cover377
  · exact cover432

def basis610 : Fin 5 → U := ![2,5,6,7,40]
def fs610 : Fin 8 → H := ![0,19,22,15,14,13,4,12]
def ix610 : Fin 8 → Fin 2 := ![0,0,0,1,0,0,0,0]
def cb610 : Fin 2 → Fin 4 → U := ![basis307,basis403]
def children610 : Fin 2 → List (List U) := ![out307,out403]
def dd610 : H → ℕ := ![1,1,5,10,1,5,10,5,5,10,1,2,1,1,1,1,1,1,1,1,1,1,1,1]
def du610 : H → Fin 8 → ℕ := ![![1,0,0,0,0,0,0,0],![0,0,0,0,0,0,0,0],![5,0,0,0,0,0,0,1],![0,0,0,0,1,1,0,0],![0,0,0,0,0,0,1,0],![5,0,0,0,1,0,5,0],![0,0,0,0,1,1,0,0],![0,1,0,0,0,0,5,0],![5,0,0,0,1,0,5,0],![0,0,0,2,1,1,0,0],![0,0,0,0,1,0,5,0],![0,0,0,0,3,1,0,0],![0,0,0,0,0,0,0,1],![0,0,0,0,0,1,0,0],![0,0,0,0,1,0,0,0],![0,0,0,1,0,0,0,0],![0,0,0,0,0,0,0,0],![0,0,0,0,0,0,0,0],![0,0,0,1,0,0,0,0],![0,1,0,0,0,0,0,0],![5,0,1,0,1,0,0,0],![0,0,0,0,0,0,0,0],![0,0,1,0,0,0,0,0],![0,0,0,0,0,0,0,0]]
def kd610 : Fin 2 → Fin 5 → ℕ := ![![1,1,1,1,3],![1,1,2,1,1]]
def ka610 : Fin 2 → Fin 5 → ℤ := ![![0,0,0,0,1],![0,0,1,0,0]]
def ku610 : Fin 2 → Fin 5 → Fin 4 → ℤ := ![![![1,0,0,0],![0,1,0,0],![0,0,1,0],![0,0,0,1],![4,0,-2,0]],![![1,0,0,0],![0,1,0,0],![4,0,0,-3],![0,0,1,0],![0,0,0,1]]]
def out610 : List (List U) := output (72 : U) children610
theorem cover610 (w : X → ℝ) (hw : w ∈ space vertices basis610) (hv : good w) : Located chart out610 w := by
  apply W160IntegerNode.internal vertices rows basis610 (72 : U) fs610 ix610 cb610 children610 1 (![-4,0,2,0,3] : Fin 5 → ℤ) (by decide +kernel) (vertices_ok _) (by decide +kernel)
    dd610 du610 (by decide +kernel) kd610 ka610 ku610 (by decide +kernel) (by decide +kernel) _ w hw hv
  intro j
  fin_cases j
  · exact cover307
  · exact cover403

end W160ConcreteFan
