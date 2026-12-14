import FaceLayer3
set_option maxRecDepth 100000
set_option maxHeartbeats 12000000

namespace W160ConcreteFan
open scoped BigOperators
open W160ClosedMesh W160FaceFan W160MeshNodes W160SpanBasis W160SpanIntegers W160IntegerNode
def basis611 : Fin 5 → U := ![5,9,54,72,73]
def fs611 : Fin 6 → H := ![19,15,11,13,10,12]
def ix611 : Fin 6 → Fin 1 := ![0,0,0,0,0,0]
def cb611 : Fin 1 → Fin 4 → U := ![basis406]
def children611 : Fin 1 → List (List U) := ![out406]
def dd611 : H → ℕ := ![5,1,5,5,5,5,1,5,5,5,1,1,1,1,1,1,1,1,1,1,1,1,1,1]
def du611 : H → Fin 6 → ℕ := ![![1,1,1,0,0,0],![0,0,0,0,0,0],![1,1,1,0,0,1],![0,0,1,1,0,0],![0,0,1,0,0,1],![1,1,1,0,1,0],![0,0,0,0,0,0],![1,0,1,0,0,1],![1,1,1,0,1,0],![0,1,1,1,0,0],![0,0,0,0,1,0],![0,0,1,0,0,0],![0,0,0,0,0,1],![0,0,0,1,0,0],![0,0,1,0,0,0],![0,1,0,0,0,0],![0,0,0,0,0,0],![0,0,1,1,0,0],![0,1,0,0,0,0],![1,0,0,0,0,0],![2,1,1,0,1,0],![0,0,0,0,0,0],![1,0,1,0,0,1],![0,0,0,0,0,0]]
def kd611 : Fin 1 → Fin 5 → ℕ := ![![1,1,1,1,1]]
def ka611 : Fin 1 → Fin 5 → ℤ := ![![0,0,0,1,0]]
def ku611 : Fin 1 → Fin 5 → Fin 4 → ℤ := ![![![1,0,0,0],![0,1,0,0],![0,0,1,0],![0,0,0,0],![0,0,0,1]]]
def out611 : List (List U) := output (72 : U) children611
theorem cover611 (w : X → ℝ) (hw : w ∈ space vertices basis611) (hv : good w) : Located chart out611 w := by
  apply W160IntegerNode.internal vertices rows basis611 (72 : U) fs611 ix611 cb611 children611 1 (![0,0,0,1,0] : Fin 5 → ℤ) (by decide +kernel) (vertices_ok _) (by decide +kernel)
    dd611 du611 (by decide +kernel) kd611 ka611 ku611 (by decide +kernel) (by decide +kernel) _ w hw hv
  intro j
  fin_cases j
  · exact cover406

def basis612 : Fin 5 → U := ![5,9,59,72,73]
def out612 : List (List U) := [List.ofFn basis612]
theorem cover612 (w : X → ℝ) (hw : w ∈ space vertices basis612) (hv : good w) : Located chart out612 w :=
  terminal vertices rows basis612 (![10,13,23,15,19] : Fin 5 → H) (by decide +kernel) w hw hv

def basis613 : Fin 5 → U := ![9,15,16,17,39]
def fs613 : Fin 7 → H := ![0,19,15,23,17,1,12]
def ix613 : Fin 7 → Fin 2 := ![0,0,0,0,0,0,1]
def cb613 : Fin 2 → Fin 4 → U := ![basis434,basis435]
def children613 : Fin 2 → List (List U) := ![out434,out435]
def dd613 : H → ℕ := ![1,1,5,15,15,5,1,15,1,15,1,1,1,1,1,1,1,1,1,1,1,1,1,1]
def du613 : H → Fin 7 → ℕ := ![![1,0,0,0,0,0,0],![0,0,0,0,0,1,0],![5,0,0,1,0,5,1],![0,0,0,1,2,0,1],![0,0,0,1,2,0,1],![5,0,0,1,0,5,0],![0,0,0,0,0,1,0],![0,3,0,1,2,0,1],![1,0,0,0,0,1,0],![0,0,3,2,1,0,2],![0,0,0,0,0,0,0],![0,0,0,0,0,0,0],![0,0,0,0,0,0,1],![0,0,0,0,0,0,1],![0,0,0,0,0,0,0],![0,0,1,0,0,0,0],![0,0,0,0,0,0,0],![0,0,0,0,1,0,0],![0,0,1,1,0,5,0],![0,1,0,0,0,0,0],![5,1,0,1,0,0,0],![0,0,0,0,0,0,0],![0,1,0,1,1,0,0],![0,0,0,1,0,0,0]]
def kd613 : Fin 2 → Fin 5 → ℕ := ![![1,1,1,1,1],![1,3,3,3,1]]
def ka613 : Fin 2 → Fin 5 → ℤ := ![![1,0,0,0,0],![1,3,3,1,0]]
def ku613 : Fin 2 → Fin 5 → Fin 4 → ℤ := ![![![0,0,0,0],![1,0,0,0],![0,1,0,0],![0,0,1,0],![0,0,0,1]],![![0,0,0,0],![4,-6,2,0],![4,-6,0,2],![4,-2,0,0],![1,0,0,0]]]
def out613 : List (List U) := output (9 : U) children613
theorem cover613 (w : X → ℝ) (hw : w ∈ space vertices basis613) (hv : good w) : Located chart out613 w := by
  apply W160IntegerNode.internal vertices rows basis613 (9 : U) fs613 ix613 cb613 children613 1 (![1,0,0,0,0] : Fin 5 → ℤ) (by decide +kernel) (vertices_ok _) (by decide +kernel)
    dd613 du613 (by decide +kernel) kd613 ka613 ku613 (by decide +kernel) (by decide +kernel) _ w hw hv
  intro j
  fin_cases j
  · exact cover434
  · exact cover435

def basis614 : Fin 5 → U := ![5,46,59,72,73]
def out614 : List (List U) := [List.ofFn basis614]
theorem cover614 (w : X → ℝ) (hw : w ∈ space vertices basis614) (hv : good w) : Located chart out614 w :=
  terminal vertices rows basis614 (![12,6,17,15,19] : Fin 5 → H) (by decide +kernel) w hw hv

def basis615 : Fin 5 → U := ![9,58,59,67,73]
def fs615 : Fin 6 → H := ![19,15,18,21,23,12]
def ix615 : Fin 6 → Fin 1 := ![0,0,0,0,0,0]
def cb615 : Fin 1 → Fin 4 → U := ![basis436]
def children615 : Fin 1 → List (List U) := ![out436]
def dd615 : H → ℕ := ![5,1,5,5,5,5,1,5,5,5,1,1,1,1,1,1,1,1,1,1,1,1,1,1]
def du615 : H → Fin 6 → ℕ := ![![1,1,0,0,1,0],![0,0,0,0,0,0],![1,0,1,0,1,1],![0,0,0,1,1,1],![0,0,0,1,1,1],![1,0,1,0,1,0],![0,0,0,0,0,0],![1,0,0,0,1,1],![1,1,0,0,1,0],![0,1,0,0,1,1],![0,0,0,0,0,0],![0,0,0,0,0,0],![0,0,0,0,0,1],![0,0,0,0,0,1],![0,0,0,0,0,0],![0,1,0,0,0,0],![0,0,0,0,0,0],![0,0,0,1,1,1],![0,0,1,0,0,0],![1,0,0,0,0,0],![2,0,1,0,1,0],![0,0,0,1,0,0],![1,0,0,0,2,1],![0,0,0,0,1,0]]
def kd615 : Fin 1 → Fin 5 → ℕ := ![![1,1,1,1,1]]
def ka615 : Fin 1 → Fin 5 → ℤ := ![![1,0,0,0,0]]
def ku615 : Fin 1 → Fin 5 → Fin 4 → ℤ := ![![![0,0,0,0],![1,0,0,0],![0,1,0,0],![0,0,1,0],![0,0,0,1]]]
def out615 : List (List U) := output (9 : U) children615
theorem cover615 (w : X → ℝ) (hw : w ∈ space vertices basis615) (hv : good w) : Located chart out615 w := by
  apply W160IntegerNode.internal vertices rows basis615 (9 : U) fs615 ix615 cb615 children615 1 (![1,0,0,0,0] : Fin 5 → ℤ) (by decide +kernel) (vertices_ok _) (by decide +kernel)
    dd615 du615 (by decide +kernel) kd615 ka615 ku615 (by decide +kernel) (by decide +kernel) _ w hw hv
  intro j
  fin_cases j
  · exact cover436

def basis616 : Fin 5 → U := ![54,58,59,67,73]
def fs616 : Fin 6 → H := ![19,15,18,21,23,10]
def ix616 : Fin 6 → Fin 1 := ![0,0,0,0,0,0]
def cb616 : Fin 1 → Fin 4 → U := ![basis436]
def children616 : Fin 1 → List (List U) := ![out436]
def dd616 : H → ℕ := ![5,1,5,5,5,5,1,5,5,5,1,1,1,1,1,1,1,1,1,1,1,1,1,1]
def du616 : H → Fin 6 → ℕ := ![![1,1,0,0,1,1],![0,0,0,0,0,0],![1,0,1,0,1,1],![0,0,0,1,1,1],![0,0,0,1,1,1],![1,0,1,0,1,2],![0,0,0,0,0,0],![1,0,0,0,1,1],![1,1,0,0,1,2],![0,1,0,0,1,1],![0,0,0,0,0,1],![0,0,0,0,0,1],![0,0,0,0,0,0],![0,0,0,0,0,0],![0,0,0,0,0,1],![0,1,0,0,0,0],![0,0,0,0,0,0],![0,0,0,1,1,1],![0,0,1,0,0,0],![1,0,0,0,0,0],![2,0,1,0,1,2],![0,0,0,1,0,0],![1,0,0,0,2,1],![0,0,0,0,1,0]]
def kd616 : Fin 1 → Fin 5 → ℕ := ![![1,1,1,1,1]]
def ka616 : Fin 1 → Fin 5 → ℤ := ![![1,0,0,0,0]]
def ku616 : Fin 1 → Fin 5 → Fin 4 → ℤ := ![![![0,0,0,0],![1,0,0,0],![0,1,0,0],![0,0,1,0],![0,0,0,1]]]
def out616 : List (List U) := output (54 : U) children616
theorem cover616 (w : X → ℝ) (hw : w ∈ space vertices basis616) (hv : good w) : Located chart out616 w := by
  apply W160IntegerNode.internal vertices rows basis616 (54 : U) fs616 ix616 cb616 children616 1 (![1,0,0,0,0] : Fin 5 → ℤ) (by decide +kernel) (vertices_ok _) (by decide +kernel)
    dd616 du616 (by decide +kernel) kd616 ka616 ku616 (by decide +kernel) (by decide +kernel) _ w hw hv
  intro j
  fin_cases j
  · exact cover436

def basis617 : Fin 5 → U := ![41,46,51,64,65]
def fs617 : Fin 8 → H := ![2,22,19,15,16,17,6,23]
def ix617 : Fin 8 → Fin 2 := ![0,0,0,1,0,0,0,0]
def cb617 : Fin 2 → Fin 4 → U := ![basis360,basis420]
def children617 : Fin 2 → List (List U) := ![out360,out420]
def dd617 : H → ℕ := ![15,1,1,10,10,1,1,10,10,10,1,1,1,1,1,1,1,1,1,1,1,1,1,1]
def du617 : H → Fin 8 → ℕ := ![![5,0,2,2,1,1,0,0],![0,0,0,0,0,0,0,0],![1,0,0,0,0,0,0,0],![0,0,0,0,0,1,0,1],![0,0,0,0,0,1,0,1],![1,0,0,0,0,0,1,0],![0,0,0,0,0,0,1,0],![0,1,1,0,1,0,0,0],![5,0,1,1,0,0,5,0],![0,0,0,2,0,1,0,1],![0,0,0,0,0,0,5,0],![0,0,0,0,0,0,5,0],![0,0,0,0,0,0,0,0],![0,0,0,0,0,0,0,0],![0,0,0,0,0,0,0,0],![0,0,0,1,0,0,0,0],![0,0,0,0,1,0,0,0],![0,0,0,0,0,1,0,0],![0,0,0,1,0,0,0,1],![0,0,1,0,0,0,0,0],![5,0,1,0,0,0,0,0],![0,0,0,0,0,0,0,0],![0,1,0,0,0,0,0,0],![0,0,0,0,0,0,0,1]]
def kd617 : Fin 2 → Fin 5 → ℕ := ![![3,3,1,1,1],![1,1,1,1,2]]
def ka617 : Fin 2 → Fin 5 → ℤ := ![![1,3,0,0,0],![0,0,0,0,1]]
def ku617 : Fin 2 → Fin 5 → Fin 4 → ℤ := ![![![4,0,-2,0],![4,0,-6,2],![1,0,0,0],![0,1,0,0],![0,0,1,0]],![![1,0,0,0],![0,1,0,0],![0,0,1,0],![0,0,0,1],![-3,0,4,0]]]
def out617 : List (List U) := output (72 : U) children617
theorem cover617 (w : X → ℝ) (hw : w ∈ space vertices basis617) (hv : good w) : Located chart out617 w := by
  apply W160IntegerNode.internal vertices rows basis617 (72 : U) fs617 ix617 cb617 children617 1 (![3,0,-4,0,2] : Fin 5 → ℤ) (by decide +kernel) (vertices_ok _) (by decide +kernel)
    dd617 du617 (by decide +kernel) kd617 ka617 ku617 (by decide +kernel) (by decide +kernel) _ w hw hv
  intro j
  fin_cases j
  · exact cover360
  · exact cover420

def basis618 : Fin 5 → U := ![58,59,67,68,73]
def fs618 : Fin 6 → H := ![19,15,18,16,21,23]
def ix618 : Fin 6 → Fin 1 := ![0,0,0,0,0,0]
def cb618 : Fin 1 → Fin 4 → U := ![basis436]
def children618 : Fin 1 → List (List U) := ![out436]
def dd618 : H → ℕ := ![5,1,5,5,5,5,1,5,5,5,1,1,1,1,1,1,1,1,1,1,1,1,1,1]
def du618 : H → Fin 6 → ℕ := ![![1,1,0,1,0,1],![0,0,0,0,0,0],![1,0,1,0,0,1],![0,0,0,1,1,1],![0,0,0,1,1,1],![1,0,1,0,0,1],![0,0,0,0,0,0],![1,0,0,1,0,1],![1,1,0,0,0,1],![0,1,0,1,0,1],![0,0,0,0,0,0],![0,0,0,0,0,0],![0,0,0,0,0,0],![0,0,0,0,0,0],![0,0,0,0,0,0],![0,1,0,0,0,0],![0,0,0,1,0,0],![0,0,0,2,1,1],![0,0,1,0,0,0],![1,0,0,0,0,0],![2,0,1,0,0,1],![0,0,0,0,1,0],![1,0,0,1,0,2],![0,0,0,0,0,1]]
def kd618 : Fin 1 → Fin 5 → ℕ := ![![1,1,1,1,1]]
def ka618 : Fin 1 → Fin 5 → ℤ := ![![0,0,0,1,0]]
def ku618 : Fin 1 → Fin 5 → Fin 4 → ℤ := ![![![1,0,0,0],![0,1,0,0],![0,0,1,0],![0,0,0,0],![0,0,0,1]]]
def out618 : List (List U) := output (68 : U) children618
theorem cover618 (w : X → ℝ) (hw : w ∈ space vertices basis618) (hv : good w) : Located chart out618 w := by
  apply W160IntegerNode.internal vertices rows basis618 (68 : U) fs618 ix618 cb618 children618 1 (![0,0,0,1,0] : Fin 5 → ℤ) (by decide +kernel) (vertices_ok _) (by decide +kernel)
    dd618 du618 (by decide +kernel) kd618 ka618 ku618 (by decide +kernel) (by decide +kernel) _ w hw hv
  intro j
  fin_cases j
  · exact cover436

def basis619 : Fin 5 → U := ![1,46,58,67,69]
def fs619 : Fin 8 → H := ![19,22,15,18,21,6,17,23]
def ix619 : Fin 8 → Fin 2 := ![0,0,0,1,0,0,0,0]
def cb619 : Fin 2 → Fin 4 → U := ![basis410,basis425]
def children619 : Fin 2 → List (List U) := ![out410,out425]
def dd619 : H → ℕ := ![10,1,10,10,10,5,1,10,5,10,1,1,1,1,1,1,1,1,1,1,2,1,1,1]
def du619 : H → Fin 8 → ℕ := ![![2,0,1,1,0,0,1,0],![0,0,0,0,0,0,0,0],![1,1,0,2,0,0,0,0],![0,0,0,0,1,0,1,1],![0,0,0,0,1,0,1,1],![1,0,0,1,0,0,0,1],![0,0,0,0,0,1,0,0],![1,1,0,0,0,0,0,0],![1,0,1,0,0,0,0,1],![0,0,1,1,0,0,1,0],![0,0,0,0,0,5,0,0],![0,0,0,0,0,5,0,0],![0,0,0,0,0,0,0,0],![0,0,0,0,0,0,0,0],![0,0,0,0,0,0,0,0],![0,0,1,0,0,0,0,0],![0,0,0,0,0,0,0,0],![0,0,0,0,0,0,1,0],![0,0,0,1,0,0,0,0],![1,0,0,0,0,0,0,0],![3,1,0,2,0,0,0,0],![0,0,0,0,1,0,0,0],![0,1,0,0,0,0,0,0],![0,0,0,0,0,0,0,1]]
def kd619 : Fin 2 → Fin 5 → ℕ := ![![1,1,1,2,3],![1,3,1,1,1]]
def ka619 : Fin 2 → Fin 5 → ℤ := ![![0,0,0,2,2],![0,2,0,0,0]]
def ku619 : Fin 2 → Fin 5 → Fin 4 → ℤ := ![![![1,0,0,0],![0,1,0,0],![0,0,1,0],![1,-3,2,0],![2,-3,0,2]],![![1,0,0,0],![1,2,-2,0],![0,1,0,0],![0,0,1,0],![0,0,0,1]]]
def out619 : List (List U) := output (72 : U) children619
theorem cover619 (w : X → ℝ) (hw : w ∈ space vertices basis619) (hv : good w) : Located chart out619 w := by
  apply W160IntegerNode.internal vertices rows basis619 (72 : U) fs619 ix619 cb619 children619 2 (![-1,3,-2,2,0] : Fin 5 → ℤ) (by decide +kernel) (vertices_ok _) (by decide +kernel)
    dd619 du619 (by decide +kernel) kd619 ka619 ku619 (by decide +kernel) (by decide +kernel) _ w hw hv
  intro j
  fin_cases j
  · exact cover410
  · exact cover425

def basis620 : Fin 5 → U := ![43,55,57,66,70]
def fs620 : Fin 8 → H := ![20,22,19,15,16,4,6,14]
def ix620 : Fin 8 → Fin 2 := ![0,0,0,1,0,0,0,0]
def cb620 : Fin 2 → Fin 4 → U := ![basis367,basis422]
def children620 : Fin 2 → List (List U) := ![out367,out422]
def dd620 : H → ℕ := ![10,1,10,5,1,10,1,5,10,5,1,1,1,1,1,1,1,1,1,1,1,1,1,1]
def du620 : H → Fin 8 → ℕ := ![![1,0,0,1,2,0,0,1],![0,0,0,0,0,0,0,0],![1,0,0,1,0,0,0,1],![0,0,0,0,1,0,0,2],![0,0,0,0,0,1,0,0],![1,0,0,1,0,0,0,1],![0,0,0,0,0,0,1,0],![0,1,0,0,0,0,5,0],![1,0,0,1,0,0,0,1],![0,0,0,1,1,0,0,2],![0,0,0,0,0,0,0,0],![0,0,0,0,0,0,5,1],![0,0,0,0,0,0,0,0],![0,0,0,0,0,0,5,1],![0,0,0,0,0,0,0,1],![0,0,0,1,0,0,0,0],![0,0,0,0,1,0,0,0],![0,0,0,0,1,5,0,1],![0,0,0,1,0,0,0,0],![0,0,1,0,0,0,0,0],![1,0,0,0,0,0,0,0],![0,0,0,0,0,0,0,0],![0,1,0,0,0,0,0,0],![0,0,0,0,0,0,0,0]]
def kd620 : Fin 2 → Fin 5 → ℕ := ![![1,4,4,1,1],![1,1,1,1,3]]
def ka620 : Fin 2 → Fin 5 → ℤ := ![![0,2,2,0,0],![0,0,0,0,2]]
def ku620 : Fin 2 → Fin 5 → Fin 4 → ℤ := ![![![1,0,0,0],![3,2,0,-3],![3,0,2,-3],![0,1,0,0],![0,0,0,1]],![![1,0,0,0],![0,1,0,0],![0,0,1,0],![0,0,0,1],![3,-4,0,2]]]
def out620 : List (List U) := output (72 : U) children620
theorem cover620 (w : X → ℝ) (hw : w ∈ space vertices basis620) (hv : good w) : Located chart out620 w := by
  apply W160IntegerNode.internal vertices rows basis620 (72 : U) fs620 ix620 cb620 children620 2 (![-3,4,0,-2,3] : Fin 5 → ℤ) (by decide +kernel) (vertices_ok _) (by decide +kernel)
    dd620 du620 (by decide +kernel) kd620 ka620 ku620 (by decide +kernel) (by decide +kernel) _ w hw hv
  intro j
  fin_cases j
  · exact cover367
  · exact cover422

def basis621 : Fin 5 → U := ![64,65,66,68,70]
def fs621 : Fin 8 → H := ![2,20,22,19,15,4,13,10]
def ix621 : Fin 8 → Fin 2 := ![0,0,0,0,0,0,1,0]
def cb621 : Fin 2 → Fin 4 → U := ![basis400,basis437]
def children621 : Fin 2 → List (List U) := ![out400,out437]
def dd621 : H → ℕ := ![5,1,1,5,1,5,5,5,5,5,1,1,1,1,1,1,1,1,1,1,1,1,1,1]
def du621 : H → Fin 8 → ℕ := ![![5,0,0,0,0,5,1,1],![0,0,0,0,0,0,0,0],![1,0,0,0,0,0,0,0],![0,0,0,0,0,5,1,0],![0,0,0,0,0,1,0,0],![5,0,0,0,0,0,0,1],![0,0,0,0,0,0,1,1],![0,0,1,0,0,0,1,1],![5,0,0,0,0,0,0,1],![0,0,0,0,1,5,1,0],![0,0,0,0,0,0,0,1],![0,0,0,0,0,0,1,1],![0,0,0,0,0,0,0,0],![0,0,0,0,0,0,1,0],![0,0,0,0,0,0,0,0],![0,0,0,0,1,0,0,0],![0,0,0,0,0,5,1,1],![0,0,0,0,0,10,1,0],![0,0,0,0,1,0,0,0],![0,0,0,1,0,0,0,0],![0,1,0,0,0,0,0,0],![0,0,0,0,0,0,0,0],![0,0,1,0,0,0,0,0],![0,0,0,0,0,0,0,0]]
def kd621 : Fin 2 → Fin 5 → ℕ := ![![1,1,1,1,1],![1,1,1,1,3]]
def ka621 : Fin 2 → Fin 5 → ℤ := ![![1,0,1,0,0],![0,0,1,0,1]]
def ku621 : Fin 2 → Fin 5 → Fin 4 → ℤ := ![![![2,0,-3,1],![1,0,0,0],![0,0,0,0],![0,1,0,0],![0,0,1,0]],![![1,0,0,0],![0,1,0,0],![0,0,0,0],![0,0,1,0],![-1,2,0,1]]]
def out621 : List (List U) := output (66 : U) children621
theorem cover621 (w : X → ℝ) (hw : w ∈ space vertices basis621) (hv : good w) : Located chart out621 w := by
  apply W160IntegerNode.internal vertices rows basis621 (66 : U) fs621 ix621 cb621 children621 1 (![0,0,1,0,0] : Fin 5 → ℤ) (by decide +kernel) (vertices_ok _) (by decide +kernel)
    dd621 du621 (by decide +kernel) kd621 ka621 ku621 (by decide +kernel) (by decide +kernel) _ w hw hv
  intro j
  fin_cases j
  · exact cover400
  · exact cover437

def basis622 : Fin 5 → U := ![8,53,56,71,73]
def fs622 : Fin 6 → H := ![22,15,18,21,23,10]
def ix622 : Fin 6 → Fin 1 := ![0,0,0,0,0,0]
def cb622 : Fin 1 → Fin 4 → U := ![basis439]
def children622 : Fin 1 → List (List U) := ![out439]
def dd622 : H → ℕ := ![5,1,5,5,1,5,5,5,5,5,1,1,1,1,1,1,1,1,1,1,1,1,1,1]
def du622 : H → Fin 6 → ℕ := ![![1,1,0,1,0,1],![0,0,0,0,0,0],![1,1,0,0,1,1],![0,0,0,1,1,1],![0,0,0,0,0,0],![1,1,0,0,1,2],![0,0,0,1,1,1],![1,0,0,1,0,1],![1,1,0,1,0,2],![0,1,0,0,1,1],![0,0,0,0,0,1],![0,0,0,1,1,2],![0,0,0,0,0,0],![0,0,0,1,1,1],![0,0,0,0,0,1],![0,1,0,0,0,0],![0,0,0,0,0,0],![0,0,0,0,0,0],![0,0,1,0,0,0],![1,0,0,2,0,1],![2,1,0,1,0,2],![0,0,0,1,0,0],![1,0,0,0,0,0],![0,0,0,0,1,0]]
def kd622 : Fin 1 → Fin 5 → ℕ := ![![1,1,1,1,1]]
def ka622 : Fin 1 → Fin 5 → ℤ := ![![0,1,0,0,0]]
def ku622 : Fin 1 → Fin 5 → Fin 4 → ℤ := ![![![1,0,0,0],![0,0,0,0],![0,1,0,0],![0,0,1,0],![0,0,0,1]]]
def out622 : List (List U) := output (53 : U) children622
theorem cover622 (w : X → ℝ) (hw : w ∈ space vertices basis622) (hv : good w) : Located chart out622 w := by
  apply W160IntegerNode.internal vertices rows basis622 (53 : U) fs622 ix622 cb622 children622 1 (![0,1,0,0,0] : Fin 5 → ℤ) (by decide +kernel) (vertices_ok _) (by decide +kernel)
    dd622 du622 (by decide +kernel) kd622 ka622 ku622 (by decide +kernel) (by decide +kernel) _ w hw hv
  intro j
  fin_cases j
  · exact cover439

def basis623 : Fin 5 → U := ![8,56,64,71,73]
def fs623 : Fin 6 → H := ![22,15,18,21,10,23]
def ix623 : Fin 6 → Fin 1 := ![0,0,0,0,0,0]
def cb623 : Fin 1 → Fin 4 → U := ![basis439]
def children623 : Fin 1 → List (List U) := ![out439]
def dd623 : H → ℕ := ![5,1,5,5,1,5,5,5,5,5,1,1,1,1,1,1,1,1,1,1,1,1,1,1]
def du623 : H → Fin 6 → ℕ := ![![1,1,0,1,1,0],![0,0,0,0,0,0],![1,1,0,0,0,1],![0,0,0,1,0,1],![0,0,0,0,0,0],![1,1,0,0,1,1],![0,0,0,1,1,1],![1,0,0,1,1,0],![1,1,0,1,1,0],![0,1,0,0,0,1],![0,0,0,0,1,0],![0,0,0,1,1,1],![0,0,0,0,0,0],![0,0,0,1,0,1],![0,0,0,0,0,0],![0,1,0,0,0,0],![0,0,0,0,1,0],![0,0,0,0,0,0],![0,0,1,0,0,0],![1,0,0,2,1,0],![2,1,0,1,1,0],![0,0,0,1,0,0],![1,0,0,0,0,0],![0,0,0,0,0,1]]
def kd623 : Fin 1 → Fin 5 → ℕ := ![![1,1,1,1,1]]
def ka623 : Fin 1 → Fin 5 → ℤ := ![![0,0,1,0,0]]
def ku623 : Fin 1 → Fin 5 → Fin 4 → ℤ := ![![![1,0,0,0],![0,1,0,0],![0,0,0,0],![0,0,1,0],![0,0,0,1]]]
def out623 : List (List U) := output (64 : U) children623
theorem cover623 (w : X → ℝ) (hw : w ∈ space vertices basis623) (hv : good w) : Located chart out623 w := by
  apply W160IntegerNode.internal vertices rows basis623 (64 : U) fs623 ix623 cb623 children623 1 (![0,0,1,0,0] : Fin 5 → ℤ) (by decide +kernel) (vertices_ok _) (by decide +kernel)
    dd623 du623 (by decide +kernel) kd623 ka623 ku623 (by decide +kernel) (by decide +kernel) _ w hw hv
  intro j
  fin_cases j
  · exact cover439

def basis624 : Fin 5 → U := ![55,66,71,72,73]
def out624 : List (List U) := [List.ofFn basis624]
theorem cover624 (w : X → ℝ) (hw : w ∈ space vertices basis624) (hv : good w) : Located chart out624 w :=
  terminal vertices rows basis624 (![14,16,21,18,22] : Fin 5 → H) (by decide +kernel) w hw hv

def basis625 : Fin 5 → U := ![8,56,66,71,73]
def fs625 : Fin 6 → H := ![22,15,18,21,16,23]
def ix625 : Fin 6 → Fin 1 := ![0,0,0,0,0,0]
def cb625 : Fin 1 → Fin 4 → U := ![basis439]
def children625 : Fin 1 → List (List U) := ![out439]
def dd625 : H → ℕ := ![5,1,5,5,1,5,5,5,5,5,1,1,1,1,1,1,1,1,1,1,1,1,1,1]
def du625 : H → Fin 6 → ℕ := ![![1,1,0,1,1,0],![0,0,0,0,0,0],![1,1,0,0,0,1],![0,0,0,1,1,1],![0,0,0,0,0,0],![1,1,0,0,0,1],![0,0,0,1,1,1],![1,0,0,1,1,0],![1,1,0,1,0,0],![0,1,0,0,1,1],![0,0,0,0,0,0],![0,0,0,1,1,1],![0,0,0,0,0,0],![0,0,0,1,1,1],![0,0,0,0,0,0],![0,1,0,0,0,0],![0,0,0,0,1,0],![0,0,0,0,1,0],![0,0,1,0,0,0],![1,0,0,2,1,0],![2,1,0,1,0,0],![0,0,0,1,0,0],![1,0,0,0,0,0],![0,0,0,0,0,1]]
def kd625 : Fin 1 → Fin 5 → ℕ := ![![1,1,1,1,1]]
def ka625 : Fin 1 → Fin 5 → ℤ := ![![0,0,1,0,0]]
def ku625 : Fin 1 → Fin 5 → Fin 4 → ℤ := ![![![1,0,0,0],![0,1,0,0],![0,0,0,0],![0,0,1,0],![0,0,0,1]]]
def out625 : List (List U) := output (66 : U) children625
theorem cover625 (w : X → ℝ) (hw : w ∈ space vertices basis625) (hv : good w) : Located chart out625 w := by
  apply W160IntegerNode.internal vertices rows basis625 (66 : U) fs625 ix625 cb625 children625 1 (![0,0,1,0,0] : Fin 5 → ℤ) (by decide +kernel) (vertices_ok _) (by decide +kernel)
    dd625 du625 (by decide +kernel) kd625 ka625 ku625 (by decide +kernel) (by decide +kernel) _ w hw hv
  intro j
  fin_cases j
  · exact cover439

def basis626 : Fin 5 → U := ![64,66,71,72,73]
def out626 : List (List U) := [List.ofFn basis626]
theorem cover626 (w : X → ℝ) (hw : w ∈ space vertices basis626) (hv : good w) : Located chart out626 w :=
  terminal vertices rows basis626 (![10,17,21,18,22] : Fin 5 → H) (by decide +kernel) w hw hv

def basis627 : Fin 5 → U := ![8,44,45,56,67]
def fs627 : Fin 9 → H := ![20,19,22,15,18,21,6,4,23]
def ix627 : Fin 9 → Fin 3 := ![0,0,0,0,0,0,1,0,2]
def cb627 : Fin 3 → Fin 4 → U := ![basis428,basis436,basis441]
def children627 : Fin 3 → List (List U) := ![out428,out436,out441]
def dd627 : H → ℕ := ![10,1,10,5,1,10,1,10,10,5,1,1,1,1,1,1,1,1,1,1,1,1,1,1]
def du627 : H → Fin 9 → ℕ := ![![1,0,0,1,0,1,0,0,0],![0,0,0,0,0,0,0,0,0],![1,0,0,0,1,0,0,0,1],![0,0,0,0,0,1,0,0,1],![0,0,0,0,0,0,0,1,0],![1,0,0,0,1,0,0,0,1],![0,0,0,0,0,0,1,0,0],![0,1,1,0,0,0,0,0,0],![1,0,0,1,0,1,0,0,0],![0,0,0,1,0,0,0,0,1],![0,0,0,0,0,0,0,0,0],![0,0,0,0,0,0,5,0,0],![0,0,0,0,0,0,0,0,0],![0,0,0,0,0,0,5,0,0],![0,0,0,0,0,0,0,0,0],![0,0,0,1,0,0,0,0,0],![0,0,0,0,0,0,0,0,0],![0,0,0,0,0,0,0,5,0],![0,0,0,0,1,0,0,0,0],![0,1,0,0,0,0,0,0,0],![1,0,0,0,0,0,0,0,0],![0,0,0,0,0,1,0,0,0],![0,0,1,0,0,0,0,0,0],![0,0,0,0,0,0,0,0,1]]
def kd627 : Fin 3 → Fin 5 → ℕ := ![![1,1,1,1,1],![1,3,3,1,1],![1,3,3,2,1]]
def ka627 : Fin 3 → Fin 5 → ℤ := ![![1,0,0,0,0],![1,3,1,1,0],![1,2,2,1,0]]
def ku627 : Fin 3 → Fin 5 → Fin 4 → ℤ := ![![![0,0,0,0],![1,0,0,0],![0,1,0,0],![0,0,1,0],![0,0,0,1]],![![0,0,0,0],![4,-6,0,2],![4,-2,0,0],![1,-2,0,1],![0,0,1,0]],![![0,0,0,0],![1,2,-2,0],![3,-2,-2,2],![0,2,-1,0],![1,0,0,0]]]
def out627 : List (List U) := output (8 : U) children627
theorem cover627 (w : X → ℝ) (hw : w ∈ space vertices basis627) (hv : good w) : Located chart out627 w := by
  apply W160IntegerNode.internal vertices rows basis627 (8 : U) fs627 ix627 cb627 children627 1 (![1,0,0,0,0] : Fin 5 → ℤ) (by decide +kernel) (vertices_ok _) (by decide +kernel)
    dd627 du627 (by decide +kernel) kd627 ka627 ku627 (by decide +kernel) (by decide +kernel) _ w hw hv
  intro j
  fin_cases j
  · exact cover428
  · exact cover436
  · exact cover441

def basis628 : Fin 5 → U := ![3,5,6,7,42]
def fs628 : Fin 8 → H := ![0,19,22,18,21,13,4,12]
def ix628 : Fin 8 → Fin 2 := ![0,0,0,1,0,0,0,0]
def cb628 : Fin 2 → Fin 4 → U := ![basis308,basis429]
def children628 : Fin 2 → List (List U) := ![out308,out429]
def dd628 : H → ℕ := ![1,1,15,10,1,10,10,10,1,10,1,2,1,1,1,1,1,1,1,1,1,1,1,1]
def du628 : H → Fin 8 → ℕ := ![![1,0,0,0,0,0,0,0],![0,0,0,0,0,0,0,0],![5,0,2,2,0,1,0,1],![0,0,0,0,1,1,0,0],![0,0,0,0,0,0,1,0],![5,0,1,1,0,0,5,0],![0,0,0,0,1,1,0,0],![0,1,1,0,0,0,0,1],![1,0,0,0,0,0,1,0],![0,0,0,2,1,1,0,0],![0,0,0,0,0,0,5,0],![0,0,0,0,1,1,0,0],![0,0,0,0,0,0,0,1],![0,0,0,0,0,1,0,0],![0,0,0,0,0,0,0,0],![0,0,0,1,1,0,0,0],![0,0,0,0,0,0,0,0],![0,0,0,0,0,0,0,0],![0,0,0,1,0,0,0,0],![0,1,0,0,0,0,0,0],![5,0,1,0,0,0,0,0],![0,0,0,0,1,0,0,0],![0,0,1,0,0,0,0,0],![0,0,0,0,0,0,0,0]]
def kd628 : Fin 2 → Fin 5 → ℕ := ![![1,1,1,1,3],![1,1,2,1,1]]
def ka628 : Fin 2 → Fin 5 → ℤ := ![![0,0,0,0,1],![0,0,1,0,0]]
def ku628 : Fin 2 → Fin 5 → Fin 4 → ℤ := ![![![1,0,0,0],![0,1,0,0],![0,0,1,0],![0,0,0,1],![4,0,-2,0]],![![1,0,0,0],![0,1,0,0],![4,0,0,-3],![0,0,1,0],![0,0,0,1]]]
def out628 : List (List U) := output (72 : U) children628
theorem cover628 (w : X → ℝ) (hw : w ∈ space vertices basis628) (hv : good w) : Located chart out628 w := by
  apply W160IntegerNode.internal vertices rows basis628 (72 : U) fs628 ix628 cb628 children628 1 (![-4,0,2,0,3] : Fin 5 → ℤ) (by decide +kernel) (vertices_ok _) (by decide +kernel)
    dd628 du628 (by decide +kernel) kd628 ka628 ku628 (by decide +kernel) (by decide +kernel) _ w hw hv
  intro j
  fin_cases j
  · exact cover308
  · exact cover429

def basis629 : Fin 5 → U := ![1,8,46,56,69]
def fs629 : Fin 8 → H := ![19,22,15,18,21,13,4,23]
def ix629 : Fin 8 → Fin 2 := ![0,0,0,1,0,0,0,0]
def cb629 : Fin 2 → Fin 4 → U := ![basis405,basis431]
def children629 : Fin 2 → List (List U) := ![out405,out431]
def dd629 : H → ℕ := ![10,1,10,10,1,10,10,10,10,10,1,2,1,1,1,1,1,1,1,1,2,1,1,1]
def du629 : H → Fin 8 → ℕ := ![![1,1,2,0,0,0,0,0],![0,0,0,0,0,0,0,0],![1,1,0,2,0,0,0,0],![0,0,0,0,1,1,0,1],![0,0,0,0,0,0,1,0],![1,1,0,2,0,0,10,0],![0,0,0,0,1,1,0,1],![1,1,0,0,0,0,0,0],![1,1,2,0,0,0,10,0],![0,0,1,1,0,1,0,0],![0,0,0,0,0,0,5,0],![0,0,0,0,1,1,0,1],![0,0,0,0,0,0,0,0],![0,0,0,0,0,1,0,0],![0,0,0,0,0,0,0,0],![0,0,1,0,0,0,0,0],![0,0,0,0,0,0,0,0],![0,0,0,0,0,0,0,0],![0,0,0,1,0,0,0,0],![1,0,0,0,0,0,0,0],![1,3,2,0,0,0,0,0],![0,0,0,0,1,0,0,0],![0,1,0,0,0,0,0,0],![0,0,0,0,0,0,0,1]]
def kd629 : Fin 2 → Fin 5 → ℕ := ![![1,1,1,1,3],![1,2,3,1,1]]
def ka629 : Fin 2 → Fin 5 → ℤ := ![![0,0,0,0,2],![0,2,2,0,0]]
def ku629 : Fin 2 → Fin 5 → Fin 4 → ℤ := ![![![1,0,0,0],![0,1,0,0],![0,0,1,0],![0,0,0,1],![1,-2,0,2]],![![1,0,0,0],![1,2,-3,0],![2,0,-3,2],![0,1,0,0],![0,0,1,0]]]
def out629 : List (List U) := output (72 : U) children629
theorem cover629 (w : X → ℝ) (hw : w ∈ space vertices basis629) (hv : good w) : Located chart out629 w := by
  apply W160IntegerNode.internal vertices rows basis629 (72 : U) fs629 ix629 cb629 children629 2 (![-1,2,0,-2,3] : Fin 5 → ℤ) (by decide +kernel) (vertices_ok _) (by decide +kernel)
    dd629 du629 (by decide +kernel) kd629 ka629 ku629 (by decide +kernel) (by decide +kernel) _ w hw hv
  intro j
  fin_cases j
  · exact cover405
  · exact cover431

def basis630 : Fin 5 → U := ![64,69,71,72,73]
def out630 : List (List U) := [List.ofFn basis630]
theorem cover630 (w : X → ℝ) (hw : w ∈ space vertices basis630) (hv : good w) : Located chart out630 w :=
  terminal vertices rows basis630 (![16,4,13,18,22] : Fin 5 → H) (by decide +kernel) w hw hv

def basis631 : Fin 5 → U := ![66,67,68,70,71]
def fs631 : Fin 8 → H := ![20,19,22,18,6,21,4,16]
def ix631 : Fin 8 → Fin 2 := ![0,0,0,0,0,0,1,0]
def cb631 : Fin 2 → Fin 4 → U := ![basis438,basis440]
def children631 : Fin 2 → List (List U) := ![out438,out440]
def dd631 : H → ℕ := ![10,1,10,1,1,10,1,10,10,5,1,1,1,1,1,1,1,1,1,1,1,1,1,1]
def du631 : H → Fin 8 → ℕ := ![![1,0,0,1,10,0,10,0],![0,0,0,0,0,0,0,0],![1,0,0,1,0,0,0,0],![0,0,0,0,1,0,1,0],![0,0,0,0,0,0,1,0],![1,0,0,1,0,0,0,0],![0,0,0,0,1,0,0,0],![0,1,1,0,0,0,0,1],![1,0,0,1,0,2,0,0],![0,0,0,1,5,0,5,0],![0,0,0,0,0,0,0,0],![0,0,0,0,5,0,0,0],![0,0,0,0,0,0,0,0],![0,0,0,0,5,0,0,0],![0,0,0,0,0,0,0,0],![0,0,0,1,0,1,0,0],![0,0,0,0,0,0,0,1],![0,0,0,0,0,0,5,1],![0,0,0,1,0,0,0,0],![0,1,0,0,0,0,0,0],![1,0,0,0,0,0,0,0],![0,0,0,0,0,1,0,0],![0,0,1,0,0,0,0,0],![0,0,0,0,0,0,0,0]]
def kd631 : Fin 2 → Fin 5 → ℕ := ![![1,1,1,1,2],![1,1,1,3,1]]
def ka631 : Fin 2 → Fin 5 → ℤ := ![![0,1,0,0,1],![0,1,1,1,0]]
def ku631 : Fin 2 → Fin 5 → Fin 4 → ℤ := ![![![1,0,0,0],![0,0,0,0],![0,1,0,0],![0,0,1,0],![2,0,-3,2]],![![1,0,0,0],![0,0,0,0],![1,-2,0,1],![2,-2,2,0],![0,1,0,0]]]
def out631 : List (List U) := output (67 : U) children631
theorem cover631 (w : X → ℝ) (hw : w ∈ space vertices basis631) (hv : good w) : Located chart out631 w := by
  apply W160IntegerNode.internal vertices rows basis631 (67 : U) fs631 ix631 cb631 children631 1 (![0,1,0,0,0] : Fin 5 → ℤ) (by decide +kernel) (vertices_ok _) (by decide +kernel)
    dd631 du631 (by decide +kernel) kd631 ka631 ku631 (by decide +kernel) (by decide +kernel) _ w hw hv
  intro j
  fin_cases j
  · exact cover438
  · exact cover440

def basis632 : Fin 5 → U := ![9,11,12,15,61]
def fs632 : Fin 9 → H := ![0,3,16,15,18,22,21,10,13]
def ix632 : Fin 9 → Fin 3 := ![0,0,0,0,0,1,0,0,2]
def cb632 : Fin 3 → Fin 4 → U := ![basis350,basis442,basis443]
def children632 : Fin 3 → List (List U) := ![out350,out442,out443]
def dd632 : H → ℕ := ![1,15,15,1,15,15,15,15,10,15,1,1,1,1,1,1,1,1,1,1,1,1,1,1]
def du632 : H → Fin 9 → ℕ := ![![1,0,0,0,0,0,0,0,0],![0,0,0,0,1,0,0,1,0],![0,0,0,0,1,0,0,1,3],![0,1,0,0,0,0,0,0,0],![5,0,0,0,0,2,2,2,1],![0,0,0,0,1,0,0,1,0],![0,0,0,0,1,0,0,1,0],![0,0,1,0,0,2,0,1,1],![0,0,0,1,0,0,1,1,0],![15,0,0,0,1,0,0,1,3],![0,0,0,0,0,0,0,1,0],![0,0,0,0,0,0,0,0,0],![0,0,0,0,0,0,0,1,1],![0,0,0,0,0,0,0,0,1],![0,0,0,0,0,0,0,0,0],![0,0,0,1,0,0,0,0,0],![0,0,1,0,0,0,0,0,0],![5,0,0,0,0,1,0,0,0],![0,0,0,0,1,0,0,0,0],![0,0,0,0,0,0,0,0,0],![0,0,0,0,0,0,0,0,0],![0,0,0,0,0,0,1,0,0],![0,0,0,0,0,1,0,0,0],![0,0,0,0,0,0,0,0,0]]
def kd632 : Fin 3 → Fin 5 → ℕ := ![![1,3,3,3,1],![1,1,3,1,1],![1,1,1,2,1]]
def ka632 : Fin 3 → Fin 5 → ℤ := ![![1,1,1,1,0],![1,0,2,0,0],![1,0,0,2,0]]
def ku632 : Fin 3 → Fin 5 → Fin 4 → ℤ := ![![![0,0,0,0],![6,-2,-2,0],![2,2,-2,0],![0,-2,4,0],![0,0,0,1]],![![0,0,0,0],![1,0,0,0],![-1,-2,4,0],![0,1,0,0],![0,0,0,1]],![![0,0,0,0],![1,0,0,0],![0,1,0,0],![-1,-3,4,0],![0,0,0,1]]]
def out632 : List (List U) := output (9 : U) children632
theorem cover632 (w : X → ℝ) (hw : w ∈ space vertices basis632) (hv : good w) : Located chart out632 w := by
  apply W160IntegerNode.internal vertices rows basis632 (9 : U) fs632 ix632 cb632 children632 1 (![1,0,0,0,0] : Fin 5 → ℤ) (by decide +kernel) (vertices_ok _) (by decide +kernel)
    dd632 du632 (by decide +kernel) kd632 ka632 ku632 (by decide +kernel) (by decide +kernel) _ w hw hv
  intro j
  fin_cases j
  · exact cover350
  · exact cover442
  · exact cover443

def basis633 : Fin 5 → U := ![11,15,18,61,72]
def fs633 : Fin 7 → H := ![17,3,16,20,21,10,13]
def ix633 : Fin 7 → Fin 1 := ![0,0,0,0,0,0,0]
def cb633 : Fin 1 → Fin 4 → U := ![basis442]
def children633 : Fin 1 → List (List U) := ![out442]
def dd633 : H → ℕ := ![5,15,15,1,15,15,15,15,15,15,1,1,1,1,1,3,1,1,1,1,1,1,1,1]
def du633 : H → Fin 7 → ℕ := ![![1,0,0,1,0,0,0],![0,0,1,0,0,1,1],![0,0,1,3,0,1,4],![0,1,0,0,0,0,0],![1,0,0,0,2,2,1],![0,0,1,3,0,1,1],![0,0,1,0,0,1,1],![0,0,1,0,0,1,1],![1,0,0,3,2,2,1],![3,0,1,3,0,1,4],![0,0,0,0,0,1,0],![0,0,0,0,0,0,0],![0,0,0,0,0,1,1],![0,0,0,0,0,0,1],![0,0,0,0,0,0,0],![2,0,0,3,1,1,2],![0,0,1,0,0,0,0],![1,0,0,0,0,0,0],![0,0,1,1,0,0,1],![0,0,0,0,0,0,0],![0,0,0,1,0,0,0],![0,0,0,0,1,0,0],![0,0,0,0,0,0,0],![0,0,0,0,0,0,0]]
def kd633 : Fin 1 → Fin 5 → ℕ := ![![1,1,1,1,1]]
def ka633 : Fin 1 → Fin 5 → ℤ := ![![0,0,0,0,1]]
def ku633 : Fin 1 → Fin 5 → Fin 4 → ℤ := ![![![1,0,0,0],![0,1,0,0],![0,0,1,0],![0,0,0,1],![0,0,0,0]]]
def out633 : List (List U) := output (72 : U) children633
theorem cover633 (w : X → ℝ) (hw : w ∈ space vertices basis633) (hv : good w) : Located chart out633 w := by
  apply W160IntegerNode.internal vertices rows basis633 (72 : U) fs633 ix633 cb633 children633 1 (![0,0,0,0,1] : Fin 5 → ℤ) (by decide +kernel) (vertices_ok _) (by decide +kernel)
    dd633 du633 (by decide +kernel) kd633 ka633 ku633 (by decide +kernel) (by decide +kernel) _ w hw hv
  intro j
  fin_cases j
  · exact cover442

def basis634 : Fin 5 → U := ![9,15,67,68,72]
def fs634 : Fin 6 → H := ![16,1,20,22,21,12]
def ix634 : Fin 6 → Fin 1 := ![0,0,0,0,0,0]
def cb634 : Fin 1 → Fin 4 → U := ![basis446]
def children634 : Fin 1 → List (List U) := ![out446]
def dd634 : H → ℕ := ![5,1,5,15,15,5,1,15,5,5,1,1,1,1,1,1,1,1,1,1,1,1,1,1]
def du634 : H → Fin 6 → ℕ := ![![1,0,1,0,1,0],![0,1,0,0,0,0],![0,5,1,0,0,1],![1,0,0,2,3,1],![1,0,0,2,3,1],![0,5,1,0,0,0],![0,1,0,0,0,0],![1,0,0,2,0,1],![0,5,1,0,1,0],![1,5,1,0,1,1],![0,0,0,0,0,0],![0,0,0,0,0,0],![0,0,0,0,0,1],![0,0,0,0,0,1],![0,0,0,0,0,0],![0,10,1,0,1,0],![1,0,0,0,0,0],![1,0,0,1,1,0],![0,15,1,0,0,0],![0,0,0,0,0,0],![0,0,1,0,0,0],![0,0,0,0,1,0],![0,0,0,1,0,0],![0,0,0,0,0,0]]
def kd634 : Fin 1 → Fin 5 → ℕ := ![![1,1,1,1,1]]
def ka634 : Fin 1 → Fin 5 → ℤ := ![![0,0,1,0,0]]
def ku634 : Fin 1 → Fin 5 → Fin 4 → ℤ := ![![![1,0,0,0],![0,1,0,0],![0,0,0,0],![0,0,1,0],![0,0,0,1]]]
def out634 : List (List U) := output (67 : U) children634
theorem cover634 (w : X → ℝ) (hw : w ∈ space vertices basis634) (hv : good w) : Located chart out634 w := by
  apply W160IntegerNode.internal vertices rows basis634 (67 : U) fs634 ix634 cb634 children634 1 (![0,0,1,0,0] : Fin 5 → ℤ) (by decide +kernel) (vertices_ok _) (by decide +kernel)
    dd634 du634 (by decide +kernel) kd634 ka634 ku634 (by decide +kernel) (by decide +kernel) _ w hw hv
  intro j
  fin_cases j
  · exact cover446

def basis635 : Fin 5 → U := ![9,15,47,68,72]
def fs635 : Fin 6 → H := ![16,1,20,11,22,12]
def ix635 : Fin 6 → Fin 1 := ![0,0,0,0,0,0]
def cb635 : Fin 1 → Fin 4 → U := ![basis445]
def children635 : Fin 1 → List (List U) := ![out445]
def dd635 : H → ℕ := ![5,1,5,15,15,5,5,15,5,5,1,1,1,1,1,1,1,1,1,1,1,1,1,1]
def du635 : H → Fin 6 → ℕ := ![![1,0,1,1,0,0],![0,1,0,0,0,0],![0,5,1,1,0,1],![1,0,0,4,2,1],![1,0,0,1,2,1],![0,5,1,1,0,0],![0,5,0,1,0,0],![1,0,0,1,2,1],![0,5,1,1,0,0],![1,5,1,2,0,1],![0,0,0,0,0,0],![0,0,0,1,0,0],![0,0,0,0,0,1],![0,0,0,1,0,1],![0,0,0,0,0,0],![0,10,1,2,0,0],![1,0,0,0,0,0],![1,0,0,1,1,0],![0,15,1,2,0,0],![0,0,0,0,0,0],![0,0,1,0,0,0],![0,0,0,0,0,0],![0,0,0,0,1,0],![0,0,0,0,0,0]]
def kd635 : Fin 1 → Fin 5 → ℕ := ![![1,1,1,1,1]]
def ka635 : Fin 1 → Fin 5 → ℤ := ![![0,0,0,0,1]]
def ku635 : Fin 1 → Fin 5 → Fin 4 → ℤ := ![![![1,0,0,0],![0,1,0,0],![0,0,1,0],![0,0,0,1],![0,0,0,0]]]
def out635 : List (List U) := output (72 : U) children635
theorem cover635 (w : X → ℝ) (hw : w ∈ space vertices basis635) (hv : good w) : Located chart out635 w := by
  apply W160IntegerNode.internal vertices rows basis635 (72 : U) fs635 ix635 cb635 children635 1 (![0,0,0,0,1] : Fin 5 → ℤ) (by decide +kernel) (vertices_ok _) (by decide +kernel)
    dd635 du635 (by decide +kernel) kd635 ka635 ku635 (by decide +kernel) (by decide +kernel) _ w hw hv
  intro j
  fin_cases j
  · exact cover445

def basis636 : Fin 5 → U := ![67,68,70,72,74]
def out636 : List (List U) := [List.ofFn basis636]
theorem cover636 (w : X → ℝ) (hw : w ∈ space vertices basis636) (hv : good w) : Located chart out636 w :=
  terminal vertices rows basis636 (![21,22,11,20,1] : Fin 5 → H) (by decide +kernel) w hw hv

def basis637 : Fin 5 → U := ![11,15,20,63,67]
def fs637 : Fin 7 → H := ![20,5,19,18,17,13,10]
def ix637 : Fin 7 → Fin 1 := ![0,0,0,0,0,0,0]
def cb637 : Fin 1 → Fin 4 → U := ![basis450]
def children637 : Fin 1 → List (List U) := ![out450]
def dd637 : H → ℕ := ![5,15,15,15,15,1,15,15,15,15,1,1,1,1,1,3,1,1,1,1,1,1,1,1]
def du637 : H → Fin 7 → ℕ := ![![1,0,0,0,1,0,0],![0,0,1,0,0,1,1],![1,0,0,2,0,2,1],![0,0,1,0,3,1,1],![0,0,1,0,3,1,4],![0,1,0,0,0,0,0],![0,0,1,0,0,1,1],![0,0,1,0,0,1,1],![3,0,1,0,3,1,4],![1,0,0,2,3,2,1],![0,0,0,0,0,0,1],![0,0,0,0,0,0,0],![0,0,0,0,0,1,1],![0,0,0,0,0,1,0],![0,0,0,0,0,0,0],![2,0,0,1,3,1,2],![0,0,0,0,0,0,0],![0,0,0,0,1,0,0],![0,0,0,1,0,0,0],![0,0,1,0,0,0,0],![1,0,0,0,0,0,0],![0,0,1,0,1,0,1],![0,0,0,0,0,0,0],![0,0,0,0,0,0,0]]
def kd637 : Fin 1 → Fin 5 → ℕ := ![![1,1,1,1,1]]
def ka637 : Fin 1 → Fin 5 → ℤ := ![![0,0,0,0,1]]
def ku637 : Fin 1 → Fin 5 → Fin 4 → ℤ := ![![![1,0,0,0],![0,1,0,0],![0,0,1,0],![0,0,0,1],![0,0,0,0]]]
def out637 : List (List U) := output (67 : U) children637
theorem cover637 (w : X → ℝ) (hw : w ∈ space vertices basis637) (hv : good w) : Located chart out637 w := by
  apply W160IntegerNode.internal vertices rows basis637 (67 : U) fs637 ix637 cb637 children637 1 (![0,0,0,0,1] : Fin 5 → ℤ) (by decide +kernel) (vertices_ok _) (by decide +kernel)
    dd637 du637 (by decide +kernel) kd637 ka637 ku637 (by decide +kernel) (by decide +kernel) _ w hw hv
  intro j
  fin_cases j
  · exact cover450

def basis638 : Fin 5 → U := ![5,11,15,16,63]
def fs638 : Fin 9 → H := ![0,5,19,15,21,22,18,13,10]
def ix638 : Fin 9 → Fin 3 := ![0,0,0,0,0,1,0,0,2]
def cb638 : Fin 3 → Fin 4 → U := ![basis351,basis450,basis453]
def children638 : Fin 3 → List (List U) := ![out351,out450,out453]
def dd638 : H → ℕ := ![1,15,15,15,15,1,15,15,15,10,1,1,1,1,1,1,1,1,1,1,1,1,1,1]
def du638 : H → Fin 9 → ℕ := ![![1,0,0,0,0,0,0,0,0],![0,0,0,0,1,0,0,1,0],![5,0,0,0,0,2,2,2,1],![0,0,0,0,1,0,0,1,0],![0,0,0,0,1,0,0,1,3],![0,1,0,0,0,0,0,0,0],![0,0,0,0,1,0,0,1,0],![0,0,1,0,0,2,0,1,1],![15,0,0,0,1,0,0,1,3],![0,0,0,1,0,0,1,1,0],![0,0,0,0,0,0,0,0,1],![0,0,0,0,0,0,0,0,0],![0,0,0,0,0,0,0,1,1],![0,0,0,0,0,0,0,1,0],![0,0,0,0,0,0,0,0,0],![0,0,0,1,0,0,0,0,0],![0,0,0,0,0,0,0,0,0],![0,0,0,0,0,0,0,0,0],![0,0,0,0,0,0,1,0,0],![0,0,1,0,0,0,0,0,0],![5,0,0,0,0,1,0,0,0],![0,0,0,0,1,0,0,0,0],![0,0,0,0,0,1,0,0,0],![0,0,0,0,0,0,0,0,0]]
def kd638 : Fin 3 → Fin 5 → ℕ := ![![1,3,3,3,1],![1,1,1,3,1],![1,2,1,1,1]]
def ka638 : Fin 3 → Fin 5 → ℤ := ![![1,1,1,1,0],![1,0,0,2,0],![1,2,0,0,0]]
def ku638 : Fin 3 → Fin 5 → Fin 4 → ℤ := ![![![0,0,0,0],![4,0,-2,0],![-2,6,-2,0],![-2,2,2,0],![0,0,0,1]],![![0,0,0,0],![1,0,0,0],![0,1,0,0],![-4,1,4,0],![0,0,0,1]],![![0,0,0,0],![-1,-3,4,0],![1,0,0,0],![0,1,0,0],![0,0,0,1]]]
def out638 : List (List U) := output (5 : U) children638
theorem cover638 (w : X → ℝ) (hw : w ∈ space vertices basis638) (hv : good w) : Located chart out638 w := by
  apply W160IntegerNode.internal vertices rows basis638 (5 : U) fs638 ix638 cb638 children638 1 (![1,0,0,0,0] : Fin 5 → ℤ) (by decide +kernel) (vertices_ok _) (by decide +kernel)
    dd638 du638 (by decide +kernel) kd638 ka638 ku638 (by decide +kernel) (by decide +kernel) _ w hw hv
  intro j
  fin_cases j
  · exact cover351
  · exact cover450
  · exact cover453

def basis639 : Fin 5 → U := ![5,11,67,72,73]
def fs639 : Fin 6 → H := ![19,1,22,18,17,10]
def ix639 : Fin 6 → Fin 1 := ![0,0,0,0,0,0]
def cb639 : Fin 1 → Fin 4 → U := ![basis452]
def children639 : Fin 1 → List (List U) := ![out452]
def dd639 : H → ℕ := ![5,1,15,5,5,15,1,15,5,5,1,1,1,1,1,1,1,1,1,1,1,1,1,1]
def du639 : H → Fin 6 → ℕ := ![![1,0,0,1,1,0],![0,1,0,0,0,0],![1,0,2,3,0,1],![0,5,0,0,1,0],![0,5,0,0,1,1],![1,0,2,3,0,1],![0,1,0,0,0,0],![1,0,2,0,0,1],![1,5,0,1,1,1],![0,5,0,1,1,0],![0,0,0,0,0,1],![0,0,0,0,0,0],![0,0,0,0,0,1],![0,0,0,0,0,0],![0,0,0,0,0,0],![0,10,0,1,1,0],![0,0,0,0,0,0],![0,0,0,0,1,0],![0,0,0,1,0,0],![1,0,0,0,0,0],![1,0,1,1,0,0],![0,15,0,0,1,0],![0,0,1,0,0,0],![0,0,0,0,0,0]]
def kd639 : Fin 1 → Fin 5 → ℕ := ![![1,1,1,1,1]]
def ka639 : Fin 1 → Fin 5 → ℤ := ![![0,0,1,0,0]]
def ku639 : Fin 1 → Fin 5 → Fin 4 → ℤ := ![![![1,0,0,0],![0,1,0,0],![0,0,0,0],![0,0,1,0],![0,0,0,1]]]
def out639 : List (List U) := output (67 : U) children639
theorem cover639 (w : X → ℝ) (hw : w ∈ space vertices basis639) (hv : good w) : Located chart out639 w := by
  apply W160IntegerNode.internal vertices rows basis639 (67 : U) fs639 ix639 cb639 children639 1 (![0,0,1,0,0] : Fin 5 → ℤ) (by decide +kernel) (vertices_ok _) (by decide +kernel)
    dd639 du639 (by decide +kernel) kd639 ka639 ku639 (by decide +kernel) (by decide +kernel) _ w hw hv
  intro j
  fin_cases j
  · exact cover452

def basis640 : Fin 5 → U := ![5,11,42,69,72]
def fs640 : Fin 6 → H := ![19,1,22,18,11,12]
def ix640 : Fin 6 → Fin 1 := ![0,0,0,0,0,0]
def cb640 : Fin 1 → Fin 4 → U := ![basis451]
def children640 : Fin 1 → List (List U) := ![out451]
def dd640 : H → ℕ := ![5,1,15,5,5,15,5,15,5,5,1,1,1,1,1,1,1,1,1,1,1,1,1,1]
def du640 : H → Fin 6 → ℕ := ![![1,0,0,1,1,0],![0,1,0,0,0,0],![1,0,2,3,1,1],![0,5,0,0,1,0],![0,5,0,0,1,1],![1,0,2,3,4,1],![0,5,0,0,1,0],![1,0,2,0,1,1],![1,5,0,1,2,1],![0,5,0,1,1,0],![0,0,0,0,1,1],![0,0,0,0,1,0],![0,0,0,0,0,1],![0,0,0,0,0,0],![0,0,0,0,0,0],![0,10,0,1,2,0],![0,0,0,0,0,0],![0,0,0,0,0,0],![0,0,0,1,0,0],![1,0,0,0,0,0],![1,0,1,1,1,0],![0,15,0,0,2,0],![0,0,1,0,0,0],![0,0,0,0,0,0]]
def kd640 : Fin 1 → Fin 5 → ℕ := ![![1,1,1,1,1]]
def ka640 : Fin 1 → Fin 5 → ℤ := ![![0,0,0,0,1]]
def ku640 : Fin 1 → Fin 5 → Fin 4 → ℤ := ![![![1,0,0,0],![0,1,0,0],![0,0,1,0],![0,0,0,1],![0,0,0,0]]]
def out640 : List (List U) := output (72 : U) children640
theorem cover640 (w : X → ℝ) (hw : w ∈ space vertices basis640) (hv : good w) : Located chart out640 w := by
  apply W160IntegerNode.internal vertices rows basis640 (72 : U) fs640 ix640 cb640 children640 1 (![0,0,0,0,1] : Fin 5 → ℤ) (by decide +kernel) (vertices_ok _) (by decide +kernel)
    dd640 du640 (by decide +kernel) kd640 ka640 ku640 (by decide +kernel) (by decide +kernel) _ w hw hv
  intro j
  fin_cases j
  · exact cover451

def basis641 : Fin 5 → U := ![67,71,72,73,75]
def out641 : List (List U) := [List.ofFn basis641]
theorem cover641 (w : X → ℝ) (hw : w ∈ space vertices basis641) (hv : good w) : Located chart out641 w :=
  terminal vertices rows basis641 (![17,11,18,22,1] : Fin 5 → H) (by decide +kernel) w hw hv

def basis642 : Fin 5 → U := ![18,19,28,32,61]
def fs642 : Fin 6 → H := ![0,19,15,14,21,22]
def ix642 : Fin 6 → Fin 1 := ![0,0,0,0,0,0]
def cb642 : Fin 1 → Fin 4 → U := ![basis455]
def children642 : Fin 1 → List (List U) := ![out455]
def dd642 : H → ℕ := ![1,5,5,1,5,5,5,5,5,5,1,1,1,1,1,1,1,1,1,1,1,1,1,1]
def du642 : H → Fin 6 → ℕ := ![![1,0,0,0,0,0],![5,0,0,2,1,1],![0,0,1,1,0,1],![0,0,0,0,0,0],![0,0,1,1,1,2],![0,0,1,1,0,1],![5,0,0,1,1,1],![5,0,0,1,1,2],![0,0,1,1,1,1],![5,0,1,2,0,1],![0,0,1,1,1,2],![0,0,0,0,0,0],![0,0,1,1,1,2],![0,0,0,0,0,0],![0,0,0,1,0,0],![0,0,1,0,0,0],![10,0,0,2,1,2],![5,0,0,1,0,1],![5,0,1,2,0,1],![0,1,0,0,0,0],![0,0,0,0,0,0],![0,0,0,0,1,0],![0,0,0,0,0,1],![0,0,0,0,0,0]]
def kd642 : Fin 1 → Fin 5 → ℕ := ![![1,1,1,1,1]]
def ka642 : Fin 1 → Fin 5 → ℤ := ![![0,1,0,0,0]]
def ku642 : Fin 1 → Fin 5 → Fin 4 → ℤ := ![![![1,0,0,0],![0,0,0,0],![0,1,0,0],![0,0,1,0],![0,0,0,1]]]
def out642 : List (List U) := output (19 : U) children642
theorem cover642 (w : X → ℝ) (hw : w ∈ space vertices basis642) (hv : good w) : Located chart out642 w := by
  apply W160IntegerNode.internal vertices rows basis642 (19 : U) fs642 ix642 cb642 children642 1 (![0,1,0,0,0] : Fin 5 → ℤ) (by decide +kernel) (vertices_ok _) (by decide +kernel)
    dd642 du642 (by decide +kernel) kd642 ka642 ku642 (by decide +kernel) (by decide +kernel) _ w hw hv
  intro j
  fin_cases j
  · exact cover455

def basis643 : Fin 5 → U := ![18,19,23,28,61]
def fs643 : Fin 6 → H := ![0,19,15,13,21,22]
def ix643 : Fin 6 → Fin 1 := ![0,0,0,0,0,0]
def cb643 : Fin 1 → Fin 4 → U := ![basis456]
def children643 : Fin 1 → List (List U) := ![out456]
def dd643 : H → ℕ := ![1,5,5,1,5,5,5,5,5,5,1,1,1,1,1,1,1,1,1,1,1,1,1,1]
def du643 : H → Fin 6 → ℕ := ![![1,0,0,0,0,0],![5,0,0,1,1,1],![0,0,1,1,0,1],![0,0,0,0,0,0],![0,0,1,0,1,2],![0,0,1,0,0,1],![5,0,0,1,1,1],![5,0,0,1,1,2],![0,0,1,0,1,1],![5,0,1,1,0,1],![0,0,1,0,1,2],![0,0,0,0,0,0],![0,0,1,1,1,2],![0,0,0,1,0,0],![0,0,0,0,0,0],![0,0,1,0,0,0],![10,0,0,1,1,2],![5,0,0,0,0,1],![5,0,1,1,0,1],![0,1,0,0,0,0],![0,0,0,0,0,0],![0,0,0,0,1,0],![0,0,0,0,0,1],![0,0,0,0,0,0]]
def kd643 : Fin 1 → Fin 5 → ℕ := ![![1,1,1,1,1]]
def ka643 : Fin 1 → Fin 5 → ℤ := ![![0,1,0,0,0]]
def ku643 : Fin 1 → Fin 5 → Fin 4 → ℤ := ![![![1,0,0,0],![0,0,0,0],![0,1,0,0],![0,0,1,0],![0,0,0,1]]]
def out643 : List (List U) := output (19 : U) children643
theorem cover643 (w : X → ℝ) (hw : w ∈ space vertices basis643) (hv : good w) : Located chart out643 w := by
  apply W160IntegerNode.internal vertices rows basis643 (19 : U) fs643 ix643 cb643 children643 1 (![0,1,0,0,0] : Fin 5 → ℤ) (by decide +kernel) (vertices_ok _) (by decide +kernel)
    dd643 du643 (by decide +kernel) kd643 ka643 ku643 (by decide +kernel) (by decide +kernel) _ w hw hv
  intro j
  fin_cases j
  · exact cover456

end W160ConcreteFan
