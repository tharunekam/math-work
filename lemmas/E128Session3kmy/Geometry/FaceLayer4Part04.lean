import FaceLayer3
set_option maxRecDepth 100000
set_option maxHeartbeats 12000000

namespace W160ConcreteFan
open scoped BigOperators
open W160ClosedMesh W160FaceFan W160MeshNodes W160SpanBasis W160SpanIntegers W160IntegerNode
def basis644 : Fin 5 → U := ![50,52,60,64,68]
def fs644 : Fin 6 → H := ![19,1,22,13,20,14]
def ix644 : Fin 6 → Fin 1 := ![0,0,0,0,0,0]
def cb644 : Fin 1 → Fin 4 → U := ![basis458]
def children644 : Fin 1 → List (List U) := ![out458]
def dd644 : H → ℕ := ![5,1,1,5,5,5,5,5,5,5,1,1,1,1,1,1,1,1,1,1,1,1,1,1]
def du644 : H → Fin 6 → ℕ := ![![1,0,1,0,0,1],![0,1,0,0,0,0],![0,0,0,0,0,0],![0,0,1,1,0,1],![0,0,1,0,0,1],![0,0,0,0,1,1],![1,0,0,0,0,1],![1,0,1,0,0,1],![0,0,0,0,1,1],![0,5,1,1,0,1],![0,0,0,0,1,1],![0,0,0,1,1,1],![0,0,0,0,0,0],![0,0,0,1,0,0],![0,0,0,0,0,1],![0,0,0,0,0,0],![1,5,1,0,0,1],![0,5,2,1,0,1],![0,5,0,0,0,0],![1,0,0,0,0,0],![0,0,0,0,1,0],![0,0,0,0,0,0],![0,0,1,0,0,0],![0,0,0,0,0,0]]
def kd644 : Fin 1 → Fin 5 → ℕ := ![![1,1,1,1,1]]
def ka644 : Fin 1 → Fin 5 → ℤ := ![![0,0,0,0,1]]
def ku644 : Fin 1 → Fin 5 → Fin 4 → ℤ := ![![![1,0,0,0],![0,1,0,0],![0,0,1,0],![0,0,0,1],![0,0,0,0]]]
def out644 : List (List U) := output (68 : U) children644
theorem cover644 (w : X → ℝ) (hw : w ∈ space vertices basis644) (hv : good w) : Located chart out644 w := by
  apply W160IntegerNode.internal vertices rows basis644 (68 : U) fs644 ix644 cb644 children644 1 (![0,0,0,0,1] : Fin 5 → ℤ) (by decide +kernel) (vertices_ok _) (by decide +kernel)
    dd644 du644 (by decide +kernel) kd644 ka644 ku644 (by decide +kernel) (by decide +kernel) _ w hw hv
  intro j
  fin_cases j
  · exact cover458

def basis645 : Fin 5 → U := ![7,35,64,66,73]
def fs645 : Fin 6 → H := ![17,1,22,3,10,12]
def ix645 : Fin 6 → Fin 1 := ![0,0,0,0,0,0]
def cb645 : Fin 1 → Fin 4 → U := ![basis460]
def children645 : Fin 1 → List (List U) := ![out460]
def dd645 : H → ℕ := ![5,1,5,1,1,5,5,5,5,5,1,1,1,1,1,1,1,1,1,1,1,1,1,1]
def du645 : H → Fin 6 → ℕ := ![![1,0,1,0,1,0],![0,1,0,0,0,0],![0,0,1,0,0,1],![0,0,0,1,0,0],![0,0,0,0,0,0],![0,0,1,0,1,0],![1,0,0,0,1,1],![1,0,1,0,1,1],![0,0,1,0,1,0],![1,0,0,0,0,1],![0,0,0,0,1,0],![0,0,0,5,1,0],![0,0,0,0,0,1],![0,0,0,5,0,1],![0,0,0,0,0,0],![0,0,0,0,0,0],![1,5,0,0,1,0],![1,0,0,0,0,0],![0,5,0,0,0,0],![1,0,1,0,1,1],![0,0,2,0,1,0],![0,0,0,0,0,0],![0,0,1,0,0,0],![0,0,0,0,0,0]]
def kd645 : Fin 1 → Fin 5 → ℕ := ![![1,1,1,1,1]]
def ka645 : Fin 1 → Fin 5 → ℤ := ![![0,0,1,0,0]]
def ku645 : Fin 1 → Fin 5 → Fin 4 → ℤ := ![![![1,0,0,0],![0,1,0,0],![0,0,0,0],![0,0,1,0],![0,0,0,1]]]
def out645 : List (List U) := output (64 : U) children645
theorem cover645 (w : X → ℝ) (hw : w ∈ space vertices basis645) (hv : good w) : Located chart out645 w := by
  apply W160IntegerNode.internal vertices rows basis645 (64 : U) fs645 ix645 cb645 children645 1 (![0,0,1,0,0] : Fin 5 → ℤ) (by decide +kernel) (vertices_ok _) (by decide +kernel)
    dd645 du645 (by decide +kernel) kd645 ka645 ku645 (by decide +kernel) (by decide +kernel) _ w hw hv
  intro j
  fin_cases j
  · exact cover460

def basis646 : Fin 5 → U := ![5,9,16,19,68]
def fs646 : Fin 9 → H := ![0,19,16,17,1,20,3,13,10]
def ix646 : Fin 9 → Fin 2 := ![0,0,0,0,0,0,0,0,1]
def cb646 : Fin 2 → Fin 4 → U := ![basis459,basis461]
def children646 : Fin 2 → List (List U) := ![out459,out461]
def dd646 : H → ℕ := ![1,1,10,1,5,10,1,5,10,10,1,1,1,1,1,1,1,1,1,1,1,1,2,1]
def du646 : H → Fin 9 → ℕ := ![![1,0,0,0,0,0,0,0,0],![0,0,0,0,1,0,0,0,0],![0,0,0,0,0,1,0,2,1],![0,0,0,0,0,0,1,0,0],![0,0,0,0,0,0,5,0,1],![0,0,0,0,0,1,0,0,1],![0,0,0,0,1,0,0,0,0],![5,0,0,0,0,0,0,1,1],![0,0,0,0,0,1,0,0,1],![0,0,1,0,0,0,5,1,0],![0,0,0,0,0,0,0,0,1],![0,0,0,0,0,0,0,0,0],![0,0,0,0,0,0,0,1,1],![0,0,0,0,0,0,0,1,0],![0,0,0,0,0,0,0,0,0],![0,0,0,0,0,0,0,0,0],![0,0,1,0,0,0,0,0,0],![0,0,0,1,0,0,0,0,0],![0,0,0,0,5,0,0,0,0],![0,1,0,0,0,0,0,0,0],![0,0,0,0,0,1,0,0,0],![0,0,0,0,0,0,0,0,0],![0,0,0,0,0,1,10,0,1],![0,0,0,0,0,0,0,0,0]]
def kd646 : Fin 2 → Fin 5 → ℕ := ![![1,1,3,1,1],![1,1,1,2,1]]
def ka646 : Fin 2 → Fin 5 → ℤ := ![![1,0,2,0,0],![1,0,0,2,0]]
def ku646 : Fin 2 → Fin 5 → Fin 4 → ℤ := ![![![0,0,0,0],![1,0,0,0],![1,-2,2,0],![0,1,0,0],![0,0,0,1]],![![0,0,0,0],![1,0,0,0],![0,1,0,0],![1,-3,2,0],![0,0,0,1]]]
def out646 : List (List U) := output (5 : U) children646
theorem cover646 (w : X → ℝ) (hw : w ∈ space vertices basis646) (hv : good w) : Located chart out646 w := by
  apply W160IntegerNode.internal vertices rows basis646 (5 : U) fs646 ix646 cb646 children646 1 (![1,0,0,0,0] : Fin 5 → ℤ) (by decide +kernel) (vertices_ok _) (by decide +kernel)
    dd646 du646 (by decide +kernel) kd646 ka646 ku646 (by decide +kernel) (by decide +kernel) _ w hw hv
  intro j
  fin_cases j
  · exact cover459
  · exact cover461

def basis647 : Fin 5 → U := ![7,9,16,35,66]
def fs647 : Fin 8 → H := ![0,16,17,1,5,4,11,12]
def ix647 : Fin 8 → Fin 2 := ![0,0,0,0,0,0,0,1]
def cb647 : Fin 2 → Fin 4 → U := ![basis461,basis462]
def children647 : Fin 2 → List (List U) := ![out461,out462]
def dd647 : H → ℕ := ![1,1,5,5,1,1,5,5,1,10,1,1,1,1,1,1,1,1,1,1,1,1,1,1]
def du647 : H → Fin 8 → ℕ := ![![1,0,0,0,0,0,0,0],![0,0,0,1,0,0,0,0],![0,0,0,0,5,0,0,1],![0,0,0,0,0,5,1,0],![0,0,0,0,0,1,0,0],![0,0,0,0,1,0,0,0],![0,0,0,5,0,0,1,0],![5,0,0,0,0,0,0,1],![0,0,0,0,1,0,0,0],![0,1,0,0,0,5,1,1],![0,0,0,0,0,0,0,0],![0,0,0,0,0,0,1,0],![0,0,0,0,0,0,0,1],![0,0,0,0,0,0,1,1],![0,0,0,0,0,0,0,0],![0,0,0,0,0,0,0,0],![0,1,0,0,0,0,0,0],![0,0,1,0,0,0,0,0],![0,0,0,5,0,0,0,0],![0,0,0,5,5,0,1,0],![0,0,0,0,10,0,0,0],![0,0,0,0,0,0,0,0],![0,0,0,0,5,5,0,0],![0,0,0,0,0,0,0,0]]
def kd647 : Fin 2 → Fin 5 → ℕ := ![![1,1,1,1,1],![1,1,3,1,1]]
def ka647 : Fin 2 → Fin 5 → ℤ := ![![1,0,0,0,1],![1,1,3,1,0]]
def ku647 : Fin 2 → Fin 5 → Fin 4 → ℤ := ![![![0,0,0,0],![1,0,0,0],![0,1,0,0],![0,0,1,0],![-1,0,0,1]],![![0,0,0,0],![-1,1,0,0],![-3,1,1,1],![-1,0,0,1],![1,0,0,0]]]
def out647 : List (List U) := output (7 : U) children647
theorem cover647 (w : X → ℝ) (hw : w ∈ space vertices basis647) (hv : good w) : Located chart out647 w := by
  apply W160IntegerNode.internal vertices rows basis647 (7 : U) fs647 ix647 cb647 children647 1 (![1,0,0,0,0] : Fin 5 → ℤ) (by decide +kernel) (vertices_ok _) (by decide +kernel)
    dd647 du647 (by decide +kernel) kd647 ka647 ku647 (by decide +kernel) (by decide +kernel) _ w hw hv
  intro j
  fin_cases j
  · exact cover461
  · exact cover462

def basis648 : Fin 5 → U := ![64,66,68,73,76]
def out648 : List (List U) := [List.ofFn basis648]
theorem cover648 (w : X → ℝ) (hw : w ∈ space vertices basis648) (hv : good w) : Located chart out648 w :=
  terminal vertices rows basis648 (![10,13,4,2,1] : Fin 5 → H) (by decide +kernel) w hw hv

def basis649 : Fin 5 → U := ![15,23,32,35,48]
def fs649 : Fin 7 → H := ![0,19,15,3,10,14,13]
def ix649 : Fin 7 → Fin 2 := ![0,0,0,0,0,1,0]
def cb649 : Fin 2 → Fin 4 → U := ![basis463,basis465]
def children649 : Fin 2 → List (List U) := ![out463,out465]
def dd649 : H → ℕ := ![1,15,10,1,10,10,15,15,10,10,1,1,1,1,1,1,1,1,1,1,1,1,1,1]
def du649 : H → Fin 7 → ℕ := ![![1,0,0,0,0,0,0],![5,2,0,0,2,4,1],![0,0,1,0,1,1,2],![0,0,0,1,0,0,0],![0,0,1,0,1,1,0],![0,0,1,0,1,1,0],![5,2,0,0,2,1,1],![5,2,0,0,2,1,1],![0,0,1,0,1,1,0],![10,0,1,0,1,3,2],![0,0,0,0,1,0,0],![0,0,0,0,0,0,0],![0,0,0,0,1,0,1],![0,0,0,0,0,0,1],![0,0,0,0,0,1,0],![0,0,1,0,0,0,0],![5,1,0,0,1,1,0],![5,0,0,0,0,1,0],![5,0,0,0,1,1,1],![0,1,0,0,0,0,0],![0,0,0,0,0,0,0],![0,0,0,0,0,0,0],![0,0,0,0,0,0,0],![0,0,0,0,0,0,0]]
def kd649 : Fin 2 → Fin 5 → ℕ := ![![1,4,1,1,1],![1,1,1,1,3]]
def ka649 : Fin 2 → Fin 5 → ℤ := ![![0,4,1,0,0],![0,0,1,0,4]]
def ku649 : Fin 2 → Fin 5 → Fin 4 → ℤ := ![![![1,0,0,0],![3,-3,0,0],![0,0,0,0],![0,0,1,0],![0,0,0,1]],![![1,0,0,0],![0,1,0,0],![0,0,0,0],![0,0,1,0],![3,-6,0,2]]]
def out649 : List (List U) := output (32 : U) children649
theorem cover649 (w : X → ℝ) (hw : w ∈ space vertices basis649) (hv : good w) : Located chart out649 w := by
  apply W160IntegerNode.internal vertices rows basis649 (32 : U) fs649 ix649 cb649 children649 1 (![0,0,1,0,0] : Fin 5 → ℤ) (by decide +kernel) (vertices_ok _) (by decide +kernel)
    dd649 du649 (by decide +kernel) kd649 ka649 ku649 (by decide +kernel) (by decide +kernel) _ w hw hv
  intro j
  fin_cases j
  · exact cover463
  · exact cover465

def basis650 : Fin 5 → U := ![11,15,18,20,61]
def fs650 : Fin 9 → H := ![0,16,18,19,3,5,21,10,13]
def ix650 : Fin 9 → Fin 3 := ![0,0,0,0,1,0,2,0,0]
def cb650 : Fin 3 → Fin 4 → U := ![basis319,basis456,basis465]
def children650 : Fin 3 → List (List U) := ![out319,out456,out465]
def dd650 : H → ℕ := ![1,15,5,1,5,1,15,15,5,5,1,1,1,1,1,1,1,1,1,1,1,1,1,1]
def du650 : H → Fin 9 → ℕ := ![![1,0,0,0,0,0,0,0,0],![0,1,0,1,0,0,0,1,1],![0,0,0,0,0,5,0,0,1],![0,0,0,0,1,0,0,0,0],![0,0,0,0,5,0,0,1,0],![0,0,0,0,0,1,0,0,0],![0,1,0,1,0,0,0,1,1],![0,1,0,1,0,0,0,1,1],![0,0,0,0,5,0,0,1,0],![5,0,0,0,0,5,0,0,1],![0,0,0,0,0,0,0,1,0],![0,0,0,0,0,0,0,0,0],![0,0,0,0,0,0,0,1,1],![0,0,0,0,0,0,0,0,1],![0,0,0,0,0,0,0,0,0],![0,0,0,0,5,5,0,0,0],![0,1,0,0,0,0,0,0,0],![5,0,0,0,0,0,0,0,0],![0,0,1,0,0,0,0,0,0],![0,0,0,1,0,0,0,0,0],![0,0,0,0,0,0,0,0,0],![0,0,0,0,0,0,1,0,0],![0,0,0,0,0,0,0,0,0],![0,0,0,0,0,0,0,0,0]]
def kd650 : Fin 3 → Fin 5 → ℕ := ![![1,1,1,1,2],![3,3,1,2,1],![1,1,2,2,1]]
def ka650 : Fin 3 → Fin 5 → ℤ := ![![0,0,0,0,1],![1,1,0,1,0],![1,0,1,2,0]]
def ku650 : Fin 3 → Fin 5 → Fin 4 → ℤ := ![![![1,0,0,0],![0,1,0,0],![0,0,1,0],![0,0,0,1],![-3,0,4,0]],![![4,0,0,-2],![-2,6,0,-2],![1,0,0,0],![0,2,1,-2],![0,0,0,1]],![![-2,4,0,-2],![1,0,0,0],![-3,6,0,-2],![-3,6,1,-4],![0,0,0,1]]]
def out650 : List (List U) := output (67 : U) children650
theorem cover650 (w : X → ℝ) (hw : w ∈ space vertices basis650) (hv : good w) : Located chart out650 w := by
  apply W160IntegerNode.internal vertices rows basis650 (67 : U) fs650 ix650 cb650 children650 1 (![3,0,-4,0,2] : Fin 5 → ℤ) (by decide +kernel) (vertices_ok _) (by decide +kernel)
    dd650 du650 (by decide +kernel) kd650 ka650 ku650 (by decide +kernel) (by decide +kernel) _ w hw hv
  intro j
  fin_cases j
  · exact cover319
  · exact cover456
  · exact cover465

def basis651 : Fin 5 → U := ![9,15,34,35,48]
def fs651 : Fin 6 → H := ![0,19,15,22,14,12]
def ix651 : Fin 6 → Fin 2 := ![0,0,0,0,0,1]
def cb651 : Fin 2 → Fin 4 → U := ![basis463,basis467]
def children651 : Fin 2 → List (List U) := ![out463,out467]
def dd651 : H → ℕ := ![1,10,10,10,10,10,10,15,10,10,1,1,1,1,1,1,1,1,2,1,1,1,1,1]
def du651 : H → Fin 6 → ℕ := ![![1,0,0,0,0,0],![0,2,1,0,3,0],![0,0,1,0,1,2],![0,0,1,2,1,0],![0,0,1,2,1,0],![0,0,1,0,1,0],![0,2,1,0,1,0],![5,2,0,2,1,1],![0,0,1,0,1,0],![10,0,1,0,3,2],![0,0,0,0,0,0],![0,0,0,0,0,0],![0,0,0,0,0,1],![0,0,0,0,0,1],![0,0,0,0,1,0],![0,0,1,0,0,0],![5,1,0,0,1,0],![5,0,0,1,1,0],![0,2,3,0,3,0],![0,1,0,0,0,0],![0,0,0,0,0,0],![0,0,0,0,0,0],![0,0,0,1,0,0],![0,0,0,0,0,0]]
def kd651 : Fin 2 → Fin 5 → ℕ := ![![1,1,1,1,1],![1,1,3,1,1]]
def ka651 : Fin 2 → Fin 5 → ℤ := ![![1,0,0,0,0],![1,1,1,1,0]]
def ku651 : Fin 2 → Fin 5 → Fin 4 → ℤ := ![![![0,0,0,0],![1,0,0,0],![0,1,0,0],![0,0,1,0],![0,0,0,1]],![![0,0,0,0],![0,-1,1,0],![3,-1,0,0],![0,-1,0,1],![1,0,0,0]]]
def out651 : List (List U) := output (9 : U) children651
theorem cover651 (w : X → ℝ) (hw : w ∈ space vertices basis651) (hv : good w) : Located chart out651 w := by
  apply W160IntegerNode.internal vertices rows basis651 (9 : U) fs651 ix651 cb651 children651 1 (![1,0,0,0,0] : Fin 5 → ℤ) (by decide +kernel) (vertices_ok _) (by decide +kernel)
    dd651 du651 (by decide +kernel) kd651 ka651 ku651 (by decide +kernel) (by decide +kernel) _ w hw hv
  intro j
  fin_cases j
  · exact cover463
  · exact cover467

def basis652 : Fin 5 → U := ![9,15,19,35,61]
def fs652 : Fin 7 → H := ![0,19,3,15,22,10,13]
def ix652 : Fin 7 → Fin 2 := ![0,0,0,0,0,1,0]
def cb652 : Fin 2 → Fin 4 → U := ![basis465,basis466]
def children652 : Fin 2 → List (List U) := ![out465,out466]
def dd652 : H → ℕ := ![1,10,10,1,5,10,10,15,10,10,1,1,1,1,1,1,1,1,2,1,1,1,1,1]
def du652 : H → Fin 7 → ℕ := ![![1,0,0,0,0,0,0],![0,2,0,1,0,1,0],![0,0,0,1,0,1,2],![0,0,1,0,0,0,0],![0,0,5,0,0,1,0],![0,0,0,1,0,1,0],![0,2,0,1,0,1,0],![5,2,0,0,2,2,1],![0,0,0,1,0,1,0],![10,0,0,1,0,1,2],![0,0,0,0,0,1,0],![0,0,0,0,0,0,0],![0,0,0,0,0,1,1],![0,0,0,0,0,0,1],![0,0,0,0,0,0,0],![0,0,0,1,0,0,0],![5,1,0,0,0,1,0],![5,0,0,0,1,0,0],![0,2,0,3,0,1,0],![0,1,0,0,0,0,0],![0,0,0,0,0,0,0],![0,0,0,0,0,0,0],![0,0,0,0,1,0,0],![0,0,0,0,0,0,0]]
def kd652 : Fin 2 → Fin 5 → ℕ := ![![1,1,1,1,1],![1,1,1,1,4]]
def ka652 : Fin 2 → Fin 5 → ℤ := ![![2,0,1,0,0],![0,0,1,0,2]]
def ku652 : Fin 2 → Fin 5 → Fin 4 → ℤ := ![![![3,-4,0,0],![1,0,0,0],![0,0,0,0],![0,0,1,0],![0,0,0,1]],![![1,0,0,0],![0,1,0,0],![0,0,0,0],![0,0,1,0],![-3,3,0,2]]]
def out652 : List (List U) := output (19 : U) children652
theorem cover652 (w : X → ℝ) (hw : w ∈ space vertices basis652) (hv : good w) : Located chart out652 w := by
  apply W160IntegerNode.internal vertices rows basis652 (19 : U) fs652 ix652 cb652 children652 1 (![0,0,1,0,0] : Fin 5 → ℤ) (by decide +kernel) (vertices_ok _) (by decide +kernel)
    dd652 du652 (by decide +kernel) kd652 ka652 ku652 (by decide +kernel) (by decide +kernel) _ w hw hv
  intro j
  fin_cases j
  · exact cover465
  · exact cover466

def basis653 : Fin 5 → U := ![11,12,18,28,61]
def fs653 : Fin 9 → H := ![0,18,19,3,15,2,22,21,10]
def ix653 : Fin 9 → Fin 3 := ![0,0,0,0,0,0,0,1,2]
def cb653 : Fin 3 → Fin 4 → U := ![basis443,basis468,basis469]
def children653 : Fin 3 → List (List U) := ![out443,out468,out469]
def dd653 : H → ℕ := ![1,15,1,1,5,1,15,15,10,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]
def du653 : H → Fin 9 → ℕ := ![![1,0,0,0,0,0,0,0,0],![0,1,2,0,0,0,0,0,1],![0,0,0,0,0,1,0,0,0],![0,0,0,1,0,0,0,0,0],![0,0,0,5,0,0,0,0,1],![0,0,0,0,0,1,0,0,0],![0,1,2,0,0,0,0,0,1],![0,1,2,0,0,0,3,0,1],![0,0,0,0,1,0,0,1,1],![1,0,0,0,0,1,0,0,0],![0,0,0,0,0,0,0,0,1],![0,0,0,0,0,0,0,0,0],![0,0,0,0,0,0,0,0,1],![0,0,0,0,0,0,0,0,0],![0,0,0,0,0,0,0,0,0],![0,0,0,0,1,0,0,0,0],![0,1,1,0,0,0,1,0,0],![5,0,0,0,0,0,1,0,0],![0,1,0,0,0,0,0,0,0],![0,0,1,0,0,0,0,0,0],![0,0,0,0,0,0,0,0,0],![0,0,0,0,0,0,0,1,0],![0,0,0,0,0,0,1,0,0],![0,0,0,0,0,0,0,0,0]]
def kd653 : Fin 3 → Fin 5 → ℕ := ![![1,1,1,1,1],![3,3,2,1,1],![1,3,2,1,2]]
def ka653 : Fin 3 → Fin 5 → ℤ := ![![0,0,0,1,0],![3,1,1,1,0],![1,3,2,1,1]]
def ku653 : Fin 3 → Fin 5 → Fin 4 → ℤ := ![![![1,0,0,0],![0,1,0,0],![0,0,1,0],![0,0,0,0],![0,0,0,1]],![![-2,4,1,-3],![2,0,1,-1],![0,2,0,-1],![0,0,0,0],![0,1,0,0]],![![0,0,1,-1],![-2,2,3,-3],![-1,0,3,-2],![0,0,0,0],![-1,0,3,-1]]]
def out653 : List (List U) := output (28 : U) children653
theorem cover653 (w : X → ℝ) (hw : w ∈ space vertices basis653) (hv : good w) : Located chart out653 w := by
  apply W160IntegerNode.internal vertices rows basis653 (28 : U) fs653 ix653 cb653 children653 1 (![0,0,0,1,0] : Fin 5 → ℤ) (by decide +kernel) (vertices_ok _) (by decide +kernel)
    dd653 du653 (by decide +kernel) kd653 ka653 ku653 (by decide +kernel) (by decide +kernel) _ w hw hv
  intro j
  fin_cases j
  · exact cover443
  · exact cover468
  · exact cover469

def basis654 : Fin 5 → U := ![8,37,43,66,70]
def fs654 : Fin 6 → H := ![1,19,15,11,14,23]
def ix654 : Fin 6 → Fin 2 := ![0,0,0,0,0,1]
def cb654 : Fin 2 → Fin 4 → U := ![basis464,basis471]
def children654 : Fin 2 → List (List U) := ![out464,out471]
def dd654 : H → ℕ := ![10,1,10,10,10,10,15,10,10,10,1,1,1,1,1,1,1,2,1,1,1,1,1,1]
def du654 : H → Fin 6 → ℕ := ![![0,2,3,0,1,0],![1,0,0,0,0,0],![0,0,1,0,1,2],![0,0,1,2,1,0],![0,0,1,0,1,0],![0,0,1,0,1,2],![5,2,1,1,0,2],![0,2,1,0,1,0],![0,0,1,0,1,0],![10,0,3,2,1,0],![0,0,0,0,0,0],![0,0,0,1,0,0],![0,0,0,0,0,0],![0,0,0,1,0,0],![0,0,0,0,1,0],![0,0,1,0,0,0],![5,1,1,0,0,0],![0,2,3,0,3,0],![5,0,1,0,0,1],![0,1,0,0,0,0],![0,0,0,0,0,0],![0,0,0,0,0,0],![0,0,0,0,0,0],![0,0,0,0,0,1]]
def kd654 : Fin 2 → Fin 5 → ℕ := ![![1,1,1,1,3],![1,1,1,1,1]]
def ka654 : Fin 2 → Fin 5 → ℤ := ![![1,0,1,1,1],![1,1,0,0,0]]
def ku654 : Fin 2 → Fin 5 → Fin 4 → ℤ := ![![![0,0,0,0],![1,0,0,0],![-1,1,0,0],![-1,0,0,1],![-1,0,3,0]],![![0,0,0,0],![-1,1,0,0],![1,0,0,0],![0,0,1,0],![0,0,0,1]]]
def out654 : List (List U) := output (8 : U) children654
theorem cover654 (w : X → ℝ) (hw : w ∈ space vertices basis654) (hv : good w) : Located chart out654 w := by
  apply W160IntegerNode.internal vertices rows basis654 (8 : U) fs654 ix654 cb654 children654 1 (![1,0,0,0,0] : Fin 5 → ℤ) (by decide +kernel) (vertices_ok _) (by decide +kernel)
    dd654 du654 (by decide +kernel) kd654 ka654 ku654 (by decide +kernel) (by decide +kernel) _ w hw hv
  intro j
  fin_cases j
  · exact cover464
  · exact cover471

def basis655 : Fin 5 → U := ![7,14,15,34,43]
def fs655 : Fin 8 → H := ![0,16,1,19,15,11,14,12]
def ix655 : Fin 8 → Fin 3 := ![0,0,0,0,0,1,0,2]
def cb655 : Fin 3 → Fin 4 → U := ![basis444,basis463,basis471]
def children655 : Fin 3 → List (List U) := ![out444,out463,out471]
def dd655 : H → ℕ := ![1,1,10,10,10,10,15,15,10,10,1,1,1,1,1,1,1,1,1,1,1,1,1,1]
def du655 : H → Fin 8 → ℕ := ![![1,0,0,0,0,0,0,0],![0,0,1,0,0,0,0,0],![0,0,0,0,1,0,1,2],![0,0,0,0,1,2,1,0],![0,0,0,0,1,0,1,0],![0,0,0,0,1,0,1,0],![5,0,0,2,0,0,1,1],![5,0,0,2,0,0,1,1],![0,0,0,0,1,0,1,0],![10,0,0,0,1,0,3,2],![0,0,0,0,0,0,0,0],![0,0,0,0,0,1,0,0],![0,0,0,0,0,0,0,1],![0,0,0,0,0,1,0,1],![0,0,0,0,0,0,1,0],![0,0,0,0,1,0,0,0],![0,1,0,0,0,0,0,0],![5,0,0,0,0,0,1,0],![0,0,5,0,1,0,0,0],![0,0,0,1,0,0,0,0],![0,0,0,0,0,0,0,0],![0,0,0,0,0,0,0,0],![0,0,0,0,0,0,0,0],![0,0,0,0,0,0,0,0]]
def kd655 : Fin 3 → Fin 5 → ℕ := ![![1,1,1,1,1],![1,3,1,1,1],![1,3,3,3,1]]
def ka655 : Fin 3 → Fin 5 → ℤ := ![![1,0,0,0,0],![1,2,0,0,1],![1,1,3,1,0]]
def ku655 : Fin 3 → Fin 5 → Fin 4 → ℤ := ![![![0,0,0,0],![1,0,0,0],![0,1,0,0],![0,0,1,0],![0,0,0,1]],![![0,0,0,0],![0,3,-2,0],![1,0,0,0],![0,1,0,0],![0,0,-1,1]],![![0,0,0,0],![2,1,-1,0],![-1,1,-3,3],![0,3,-1,0],![1,0,0,0]]]
def out655 : List (List U) := output (7 : U) children655
theorem cover655 (w : X → ℝ) (hw : w ∈ space vertices basis655) (hv : good w) : Located chart out655 w := by
  apply W160IntegerNode.internal vertices rows basis655 (7 : U) fs655 ix655 cb655 children655 1 (![1,0,0,0,0] : Fin 5 → ℤ) (by decide +kernel) (vertices_ok _) (by decide +kernel)
    dd655 du655 (by decide +kernel) kd655 ka655 ku655 (by decide +kernel) (by decide +kernel) _ w hw hv
  intro j
  fin_cases j
  · exact cover444
  · exact cover463
  · exact cover471

def basis656 : Fin 5 → U := ![43,48,52,65,66]
def fs656 : Fin 7 → H := ![1,19,15,2,13,10,14]
def ix656 : Fin 7 → Fin 2 := ![0,0,0,0,0,1,0]
def cb656 : Fin 2 → Fin 4 → U := ![basis457,basis471]
def children656 : Fin 2 → List (List U) := ![out457,out471]
def dd656 : H → ℕ := ![15,1,1,10,10,10,15,15,10,10,1,1,1,1,1,1,1,1,1,1,1,1,1,1]
def du656 : H → Fin 7 → ℕ := ![![5,2,4,0,1,2,0],![1,0,0,0,0,0,0],![0,0,0,1,0,0,0],![0,0,1,0,2,1,1],![0,0,1,0,0,1,1],![0,0,1,0,0,1,1],![5,2,1,0,1,2,0],![5,2,1,0,1,2,0],![0,0,1,0,0,1,1],![10,0,3,0,2,1,1],![0,0,0,0,0,1,0],![0,0,0,0,1,1,0],![0,0,0,0,0,0,0],![0,0,0,0,1,0,0],![0,0,0,0,0,0,1],![0,0,1,0,0,0,0],![5,1,1,0,0,1,0],![5,0,1,0,1,1,0],![5,0,1,0,0,0,0],![0,1,0,0,0,0,0],![0,0,0,0,0,0,0],![0,0,0,0,0,0,0],![0,0,0,0,0,0,0],![0,0,0,0,0,0,0]]
def kd656 : Fin 2 → Fin 5 → ℕ := ![![1,1,1,1,1],![1,1,4,1,1]]
def ka656 : Fin 2 → Fin 5 → ℤ := ![![0,0,0,1,0],![0,0,4,1,0]]
def ku656 : Fin 2 → Fin 5 → Fin 4 → ℤ := ![![![1,0,0,0],![0,1,0,0],![0,0,1,0],![0,0,0,0],![0,0,0,1]],![![1,0,0,0],![0,1,0,0],![3,0,0,-3],![0,0,0,0],![0,0,1,0]]]
def out656 : List (List U) := output (65 : U) children656
theorem cover656 (w : X → ℝ) (hw : w ∈ space vertices basis656) (hv : good w) : Located chart out656 w := by
  apply W160IntegerNode.internal vertices rows basis656 (65 : U) fs656 ix656 cb656 children656 1 (![0,0,0,1,0] : Fin 5 → ℤ) (by decide +kernel) (vertices_ok _) (by decide +kernel)
    dd656 du656 (by decide +kernel) kd656 ka656 ku656 (by decide +kernel) (by decide +kernel) _ w hw hv
  intro j
  fin_cases j
  · exact cover457
  · exact cover471

def basis657 : Fin 5 → U := ![7,9,15,35,47]
def fs657 : Fin 8 → H := ![0,16,1,19,5,11,22,12]
def ix657 : Fin 8 → Fin 2 := ![0,0,0,0,0,0,0,1]
def cb657 : Fin 2 → Fin 4 → U := ![basis470,basis472]
def children657 : Fin 2 → List (List U) := ![out470,out472]
def dd657 : H → ℕ := ![1,1,5,5,5,1,5,15,1,5,1,1,1,1,1,1,1,1,1,1,1,1,1,1]
def du657 : H → Fin 8 → ℕ := ![![1,0,0,0,0,0,0,0],![0,0,1,0,0,0,0,0],![0,0,0,0,5,0,0,1],![0,0,0,0,5,1,1,0],![0,0,0,0,5,0,1,0],![0,0,0,0,1,0,0,0],![0,0,5,0,0,1,0,0],![5,0,0,2,0,0,2,1],![0,0,0,0,1,0,0,0],![5,0,0,0,5,0,0,1],![0,0,0,0,0,0,0,0],![0,0,0,0,0,1,0,0],![0,0,0,0,0,0,0,1],![0,0,0,0,0,1,0,1],![0,0,0,0,0,0,0,0],![0,0,0,0,10,0,0,0],![0,1,0,0,0,0,0,0],![5,0,0,0,0,0,1,0],![0,0,5,0,10,0,0,0],![0,0,0,1,0,0,0,0],![0,0,0,0,0,0,0,0],![0,0,0,0,0,0,0,0],![0,0,0,0,0,0,1,0],![0,0,0,0,0,0,0,0]]
def kd657 : Fin 2 → Fin 5 → ℕ := ![![1,1,1,1,1],![1,1,1,1,3]]
def ka657 : Fin 2 → Fin 5 → ℤ := ![![0,1,0,0,0],![1,1,1,1,2]]
def ku657 : Fin 2 → Fin 5 → Fin 4 → ℤ := ![![![1,0,0,0],![0,0,0,0],![0,1,0,0],![0,0,1,0],![0,0,0,1]],![![1,-1,0,0],![0,0,0,0],![0,-1,0,1],![1,-1,-3,3],![0,-2,3,0]]]
def out657 : List (List U) := output (9 : U) children657
theorem cover657 (w : X → ℝ) (hw : w ∈ space vertices basis657) (hv : good w) : Located chart out657 w := by
  apply W160IntegerNode.internal vertices rows basis657 (9 : U) fs657 ix657 cb657 children657 1 (![0,1,0,0,0] : Fin 5 → ℤ) (by decide +kernel) (vertices_ok _) (by decide +kernel)
    dd657 du657 (by decide +kernel) kd657 ka657 ku657 (by decide +kernel) (by decide +kernel) _ w hw hv
  intro j
  fin_cases j
  · exact cover470
  · exact cover472

def basis658 : Fin 5 → U := ![43,48,66,68,70]
def fs658 : Fin 6 → H := ![1,19,15,11,22,14]
def ix658 : Fin 6 → Fin 1 := ![0,0,0,0,0,0]
def cb658 : Fin 1 → Fin 4 → U := ![basis471]
def children658 : Fin 1 → List (List U) := ![out471]
def dd658 : H → ℕ := ![15,1,10,10,10,10,15,15,10,10,1,1,1,1,1,1,1,1,1,1,1,1,1,1]
def du658 : H → Fin 6 → ℕ := ![![5,2,4,1,3,0],![1,0,0,0,0,0],![0,0,1,0,0,1],![0,0,1,2,2,1],![0,0,1,0,2,1],![0,0,1,0,0,1],![5,2,1,1,0,0],![5,2,1,1,3,0],![0,0,1,0,0,1],![10,0,3,2,2,1],![0,0,0,0,0,0],![0,0,0,1,0,0],![0,0,0,0,0,0],![0,0,0,1,0,0],![0,0,0,0,0,1],![0,0,1,0,0,0],![5,1,1,0,1,0],![5,0,1,1,2,0],![5,0,1,0,0,0],![0,1,0,0,0,0],![0,0,0,0,0,0],![0,0,0,0,0,0],![0,0,0,0,1,0],![0,0,0,0,0,0]]
def kd658 : Fin 1 → Fin 5 → ℕ := ![![1,1,1,1,1]]
def ka658 : Fin 1 → Fin 5 → ℤ := ![![0,0,0,1,0]]
def ku658 : Fin 1 → Fin 5 → Fin 4 → ℤ := ![![![1,0,0,0],![0,1,0,0],![0,0,1,0],![0,0,0,0],![0,0,0,1]]]
def out658 : List (List U) := output (68 : U) children658
theorem cover658 (w : X → ℝ) (hw : w ∈ space vertices basis658) (hv : good w) : Located chart out658 w := by
  apply W160IntegerNode.internal vertices rows basis658 (68 : U) fs658 ix658 cb658 children658 1 (![0,0,0,1,0] : Fin 5 → ℤ) (by decide +kernel) (vertices_ok _) (by decide +kernel)
    dd658 du658 (by decide +kernel) kd658 ka658 ku658 (by decide +kernel) (by decide +kernel) _ w hw hv
  intro j
  fin_cases j
  · exact cover471

def basis659 : Fin 5 → U := ![65,66,68,70,74]
def fs659 : Fin 6 → H := ![1,19,2,13,22,10]
def ix659 : Fin 6 → Fin 1 := ![0,0,0,0,0,0]
def cb659 : Fin 1 → Fin 4 → U := ![basis472]
def children659 : Fin 1 → List (List U) := ![out472]
def dd659 : H → ℕ := ![5,1,1,5,5,5,5,5,5,5,1,1,1,1,1,1,1,1,1,1,1,1,1,1]
def du659 : H → Fin 6 → ℕ := ![![5,0,10,1,1,2],![1,0,0,0,0,0],![0,0,1,0,0,0],![0,0,5,1,1,1],![0,0,5,0,1,1],![0,0,5,0,0,1],![5,0,0,1,0,1],![5,0,0,1,1,1],![0,0,5,0,0,1],![5,0,15,1,1,2],![0,0,0,0,0,1],![0,0,0,1,0,1],![0,0,0,0,0,0],![0,0,0,1,0,0],![0,0,0,0,0,0],![0,0,10,0,0,1],![10,0,5,1,1,2],![5,0,10,1,2,2],![5,0,10,0,0,1],![0,1,0,0,0,0],![0,0,0,0,0,0],![0,0,0,0,0,0],![0,0,0,0,1,0],![0,0,0,0,0,0]]
def kd659 : Fin 1 → Fin 5 → ℕ := ![![1,1,1,1,1]]
def ka659 : Fin 1 → Fin 5 → ℤ := ![![1,0,0,0,0]]
def ku659 : Fin 1 → Fin 5 → Fin 4 → ℤ := ![![![0,0,0,0],![1,0,0,0],![0,1,0,0],![0,0,1,0],![0,0,0,1]]]
def out659 : List (List U) := output (65 : U) children659
theorem cover659 (w : X → ℝ) (hw : w ∈ space vertices basis659) (hv : good w) : Located chart out659 w := by
  apply W160IntegerNode.internal vertices rows basis659 (65 : U) fs659 ix659 cb659 children659 1 (![1,0,0,0,0] : Fin 5 → ℤ) (by decide +kernel) (vertices_ok _) (by decide +kernel)
    dd659 du659 (by decide +kernel) kd659 ka659 ku659 (by decide +kernel) (by decide +kernel) _ w hw hv
  intro j
  fin_cases j
  · exact cover472

def basis660 : Fin 5 → U := ![66,67,68,70,74]
def fs660 : Fin 6 → H := ![1,19,2,11,22,21]
def ix660 : Fin 6 → Fin 1 := ![0,0,0,0,0,0]
def cb660 : Fin 1 → Fin 4 → U := ![basis472]
def children660 : Fin 1 → List (List U) := ![out472]
def dd660 : H → ℕ := ![5,1,1,5,5,1,5,5,5,5,1,1,1,1,1,1,1,1,1,1,1,1,1,1]
def du660 : H → Fin 6 → ℕ := ![![5,0,10,1,1,1],![1,0,0,0,0,0],![0,0,1,0,0,0],![0,0,5,1,1,1],![0,0,5,0,1,1],![0,0,1,0,0,0],![5,0,0,1,0,0],![5,0,0,1,1,0],![0,0,5,0,0,1],![5,0,15,1,1,1],![0,0,0,0,0,0],![0,0,0,1,0,0],![0,0,0,0,0,0],![0,0,0,1,0,0],![0,0,0,0,0,0],![0,0,10,0,0,1],![10,0,5,1,1,0],![5,0,10,1,2,1],![5,0,10,0,0,0],![0,1,0,0,0,0],![0,0,0,0,0,0],![0,0,0,0,0,1],![0,0,0,0,1,0],![0,0,0,0,0,0]]
def kd660 : Fin 1 → Fin 5 → ℕ := ![![1,1,1,1,1]]
def ka660 : Fin 1 → Fin 5 → ℤ := ![![0,1,0,0,0]]
def ku660 : Fin 1 → Fin 5 → Fin 4 → ℤ := ![![![1,0,0,0],![0,0,0,0],![0,1,0,0],![0,0,1,0],![0,0,0,1]]]
def out660 : List (List U) := output (67 : U) children660
theorem cover660 (w : X → ℝ) (hw : w ∈ space vertices basis660) (hv : good w) : Located chart out660 w := by
  apply W160IntegerNode.internal vertices rows basis660 (67 : U) fs660 ix660 cb660 children660 1 (![0,1,0,0,0] : Fin 5 → ℤ) (by decide +kernel) (vertices_ok _) (by decide +kernel)
    dd660 du660 (by decide +kernel) kd660 ka660 ku660 (by decide +kernel) (by decide +kernel) _ w hw hv
  intro j
  fin_cases j
  · exact cover472

def basis661 : Fin 5 → U := ![15,23,35,61,72]
def fs661 : Fin 6 → H := ![17,19,3,20,10,13]
def ix661 : Fin 6 → Fin 1 := ![0,0,0,0,0,0]
def cb661 : Fin 1 → Fin 4 → U := ![basis465]
def children661 : Fin 1 → List (List U) := ![out465]
def dd661 : H → ℕ := ![5,15,5,1,5,5,15,15,5,5,1,1,1,1,1,1,1,1,1,1,1,1,1,1]
def du661 : H → Fin 6 → ℕ := ![![1,0,0,1,0,0],![1,2,0,0,2,1],![0,0,5,1,1,1],![0,0,1,0,0,0],![0,0,5,0,1,0],![0,0,5,1,1,0],![1,2,0,0,2,1],![1,2,0,0,2,1],![0,0,5,1,1,0],![1,0,5,1,1,1],![0,0,0,0,1,0],![0,0,0,0,0,0],![0,0,0,0,1,1],![0,0,0,0,0,1],![0,0,0,0,0,0],![0,0,10,1,1,0],![1,1,0,0,1,0],![1,0,0,0,0,0],![1,0,0,1,1,1],![0,1,0,0,0,0],![0,0,0,1,0,0],![0,0,0,0,0,0],![0,0,0,0,0,0],![0,0,0,0,0,0]]
def kd661 : Fin 1 → Fin 5 → ℕ := ![![1,1,1,1,1]]
def ka661 : Fin 1 → Fin 5 → ℤ := ![![0,0,0,0,1]]
def ku661 : Fin 1 → Fin 5 → Fin 4 → ℤ := ![![![1,0,0,0],![0,1,0,0],![0,0,1,0],![0,0,0,1],![0,0,0,0]]]
def out661 : List (List U) := output (72 : U) children661
theorem cover661 (w : X → ℝ) (hw : w ∈ space vertices basis661) (hv : good w) : Located chart out661 w := by
  apply W160IntegerNode.internal vertices rows basis661 (72 : U) fs661 ix661 cb661 children661 1 (![0,0,0,0,1] : Fin 5 → ℤ) (by decide +kernel) (vertices_ok _) (by decide +kernel)
    dd661 du661 (by decide +kernel) kd661 ka661 ku661 (by decide +kernel) (by decide +kernel) _ w hw hv
  intro j
  fin_cases j
  · exact cover465

def basis662 : Fin 5 → U := ![28,30,35,37,77]
def out662 : List (List U) := [List.ofFn basis662]
theorem cover662 (w : X → ℝ) (hw : w ∈ space vertices basis662) (hv : good w) : Located chart out662 w :=
  terminal vertices rows basis662 (![10,3,13,5,0] : Fin 5 → H) (by decide +kernel) w hw hv

def basis663 : Fin 5 → U := ![20,24,28,30,63]
def fs663 : Fin 6 → H := ![0,16,15,18,23,10]
def ix663 : Fin 6 → Fin 1 := ![0,0,0,0,0,0]
def cb663 : Fin 1 → Fin 4 → U := ![basis477]
def children663 : Fin 1 → List (List U) := ![out477]
def dd663 : H → ℕ := ![1,5,5,5,5,1,5,5,5,5,1,1,1,1,1,1,1,1,1,1,1,1,1,1]
def du663 : H → Fin 6 → ℕ := ![![1,0,0,0,0,0],![5,0,0,1,1,1],![0,0,1,1,0,0],![0,0,1,0,1,0],![0,0,1,0,1,1],![0,0,0,0,0,0],![5,0,0,1,1,1],![5,0,0,1,0,1],![5,0,1,0,1,1],![0,0,1,1,0,0],![0,0,0,0,0,1],![0,0,0,0,0,0],![0,0,1,1,0,1],![0,0,1,1,0,0],![0,0,0,0,0,0],![0,0,1,0,0,0],![0,1,0,0,0,0],![0,0,0,0,0,0],![0,0,0,1,0,0],![10,0,0,1,1,1],![5,0,0,0,0,0],![5,0,1,0,2,1],![0,0,0,0,0,0],![0,0,0,0,1,0]]
def kd663 : Fin 1 → Fin 5 → ℕ := ![![1,1,1,1,1]]
def ka663 : Fin 1 → Fin 5 → ℤ := ![![0,0,0,1,0]]
def ku663 : Fin 1 → Fin 5 → Fin 4 → ℤ := ![![![1,0,0,0],![0,1,0,0],![0,0,1,0],![0,0,0,0],![0,0,0,1]]]
def out663 : List (List U) := output (30 : U) children663
theorem cover663 (w : X → ℝ) (hw : w ∈ space vertices basis663) (hv : good w) : Located chart out663 w := by
  apply W160IntegerNode.internal vertices rows basis663 (30 : U) fs663 ix663 cb663 children663 1 (![0,0,0,1,0] : Fin 5 → ℤ) (by decide +kernel) (vertices_ok _) (by decide +kernel)
    dd663 du663 (by decide +kernel) kd663 ka663 ku663 (by decide +kernel) (by decide +kernel) _ w hw hv
  intro j
  fin_cases j
  · exact cover477

def basis664 : Fin 5 → U := ![20,24,28,33,63]
def fs664 : Fin 6 → H := ![0,16,15,18,14,10]
def ix664 : Fin 6 → Fin 1 := ![0,0,0,0,0,0]
def cb664 : Fin 1 → Fin 4 → U := ![basis477]
def children664 : Fin 1 → List (List U) := ![out477]
def dd664 : H → ℕ := ![1,5,5,5,5,1,5,5,5,5,1,1,1,1,1,1,1,1,1,1,1,1,1,1]
def du664 : H → Fin 6 → ℕ := ![![1,0,0,0,0,0],![5,0,0,1,2,1],![0,0,1,1,1,0],![0,0,1,0,1,0],![0,0,1,0,1,1],![0,0,0,0,0,0],![5,0,0,1,1,1],![5,0,0,1,1,1],![5,0,1,0,2,1],![0,0,1,1,1,0],![0,0,0,0,0,1],![0,0,0,0,0,0],![0,0,1,1,1,1],![0,0,1,1,1,0],![0,0,0,0,1,0],![0,0,1,0,0,0],![0,1,0,0,0,0],![0,0,0,0,0,0],![0,0,0,1,0,0],![10,0,0,1,2,1],![5,0,0,0,1,0],![5,0,1,0,2,1],![0,0,0,0,0,0],![0,0,0,0,0,0]]
def kd664 : Fin 1 → Fin 5 → ℕ := ![![1,1,1,1,1]]
def ka664 : Fin 1 → Fin 5 → ℤ := ![![0,0,0,1,0]]
def ku664 : Fin 1 → Fin 5 → Fin 4 → ℤ := ![![![1,0,0,0],![0,1,0,0],![0,0,1,0],![0,0,0,0],![0,0,0,1]]]
def out664 : List (List U) := output (33 : U) children664
theorem cover664 (w : X → ℝ) (hw : w ∈ space vertices basis664) (hv : good w) : Located chart out664 w := by
  apply W160IntegerNode.internal vertices rows basis664 (33 : U) fs664 ix664 cb664 children664 1 (![0,0,0,1,0] : Fin 5 → ℤ) (by decide +kernel) (vertices_ok _) (by decide +kernel)
    dd664 du664 (by decide +kernel) kd664 ka664 ku664 (by decide +kernel) (by decide +kernel) _ w hw hv
  intro j
  fin_cases j
  · exact cover477

def basis665 : Fin 5 → U := ![0,28,35,37,64]
def fs665 : Fin 6 → H := ![0,21,11,23,13,4]
def ix665 : Fin 6 → Fin 1 := ![0,0,0,0,0,0]
def cb665 : Fin 1 → Fin 4 → U := ![basis478]
def children665 : Fin 1 → List (List U) := ![out478]
def dd665 : H → ℕ := ![1,5,5,1,1,5,5,5,1,5,1,1,1,1,1,1,1,1,1,1,1,1,1,1]
def du665 : H → Fin 6 → ℕ := ![![1,0,0,0,0,0],![0,1,0,1,1,0],![0,0,0,1,1,0],![0,0,0,0,0,0],![0,0,0,0,0,1],![0,0,1,1,0,0],![5,0,0,1,1,5],![5,0,0,0,1,5],![1,0,0,0,0,1],![0,0,0,1,1,0],![0,0,1,0,0,5],![0,0,1,0,0,0],![0,0,0,0,1,5],![0,0,0,0,1,0],![0,0,0,0,0,0],![0,0,0,0,0,0],![5,0,0,1,1,5],![0,0,0,0,0,0],![0,0,0,2,1,0],![5,1,0,0,1,0],![5,0,0,0,0,0],![0,1,0,0,0,0],![0,0,0,0,0,0],![0,0,0,1,0,0]]
def kd665 : Fin 1 → Fin 5 → ℕ := ![![1,1,1,1,1]]
def ka665 : Fin 1 → Fin 5 → ℤ := ![![0,0,1,0,0]]
def ku665 : Fin 1 → Fin 5 → Fin 4 → ℤ := ![![![1,0,0,0],![0,1,0,0],![0,0,0,0],![0,0,1,0],![0,0,0,1]]]
def out665 : List (List U) := output (35 : U) children665
theorem cover665 (w : X → ℝ) (hw : w ∈ space vertices basis665) (hv : good w) : Located chart out665 w := by
  apply W160IntegerNode.internal vertices rows basis665 (35 : U) fs665 ix665 cb665 children665 1 (![0,0,1,0,0] : Fin 5 → ℤ) (by decide +kernel) (vertices_ok _) (by decide +kernel)
    dd665 du665 (by decide +kernel) kd665 ka665 ku665 (by decide +kernel) (by decide +kernel) _ w hw hv
  intro j
  fin_cases j
  · exact cover478

def basis666 : Fin 5 → U := ![0,1,28,37,41]
def fs666 : Fin 8 → H := ![0,19,1,21,11,2,3,12]
def ix666 : Fin 8 → Fin 2 := ![0,0,0,0,0,0,0,1]
def cb666 : Fin 2 → Fin 4 → U := ![basis475,basis479]
def children666 : Fin 2 → List (List U) := ![out475,out479]
def dd666 : H → ℕ := ![1,1,1,1,5,5,5,5,5,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]
def du666 : H → Fin 8 → ℕ := ![![1,0,0,0,0,0,0,0],![0,0,1,0,0,0,0,0],![0,0,0,0,0,1,0,0],![0,0,0,0,0,0,1,0],![0,0,0,0,0,0,5,1],![0,0,0,0,1,5,0,0],![5,0,0,0,0,5,5,1],![5,0,0,0,0,0,0,1],![5,0,0,0,0,0,5,1],![0,0,0,0,0,1,0,0],![0,0,0,0,1,0,0,1],![0,0,0,0,1,0,0,0],![0,0,0,0,0,0,0,1],![0,0,0,0,0,0,0,0],![0,0,0,0,0,0,0,0],![0,0,0,0,0,0,0,0],![5,0,0,0,0,5,0,1],![0,0,0,0,0,0,0,0],![0,0,0,0,0,10,0,0],![0,1,0,0,0,0,0,0],![5,0,0,0,0,0,0,0],![0,0,0,1,0,0,0,0],![0,0,0,0,0,0,0,0],![0,0,0,0,0,5,5,0]]
def kd666 : Fin 2 → Fin 5 → ℕ := ![![1,1,1,1,3],![1,1,1,1,1]]
def ka666 : Fin 2 → Fin 5 → ℤ := ![![1,1,0,0,3],![1,0,1,0,0]]
def ku666 : Fin 2 → Fin 5 → Fin 4 → ℤ := ![![![0,0,0,0],![-1,1,0,0],![1,0,0,0],![0,0,1,0],![-3,1,1,1]],![![0,0,0,0],![1,0,0,0],![-1,1,0,0],![0,0,1,0],![0,0,0,1]]]
def out666 : List (List U) := output (0 : U) children666
theorem cover666 (w : X → ℝ) (hw : w ∈ space vertices basis666) (hv : good w) : Located chart out666 w := by
  apply W160IntegerNode.internal vertices rows basis666 (0 : U) fs666 ix666 cb666 children666 1 (![1,0,0,0,0] : Fin 5 → ℤ) (by decide +kernel) (vertices_ok _) (by decide +kernel)
    dd666 du666 (by decide +kernel) kd666 ka666 ku666 (by decide +kernel) (by decide +kernel) _ w hw hv
  intro j
  fin_cases j
  · exact cover475
  · exact cover479

def basis667 : Fin 5 → U := ![1,8,30,37,41]
def fs667 : Fin 9 → H := ![0,19,16,21,1,10,13,18,4]
def ix667 : Fin 9 → Fin 2 := ![0,0,0,0,0,0,0,1,0]
def cb667 : Fin 2 → Fin 4 → U := ![basis479,basis480]
def children667 : Fin 2 → List (List U) := ![out479,out480]
def dd667 : H → ℕ := ![1,1,10,5,1,10,10,1,1,10,1,1,1,1,1,1,1,1,1,1,1,1,1,2]
def du667 : H → Fin 9 → ℕ := ![![1,0,0,0,0,0,0,0,0],![0,0,0,0,1,0,0,0,0],![0,0,0,0,0,0,1,1,0],![0,0,0,0,0,0,1,0,5],![0,0,0,0,0,0,0,0,1],![0,0,0,0,0,2,1,1,0],![10,0,0,0,0,0,1,1,10],![1,0,0,0,0,0,0,0,0],![1,0,0,0,0,0,0,0,1],![0,0,0,0,0,0,1,1,0],![0,0,0,0,0,1,0,0,0],![0,0,0,0,0,1,1,0,0],![0,0,0,0,0,0,0,0,0],![0,0,0,0,0,0,1,0,0],![0,0,0,0,0,0,0,0,0],![0,0,0,0,0,0,0,0,0],![0,0,1,0,0,0,0,0,0],![0,0,0,0,0,0,0,0,0],![0,0,0,0,0,0,0,1,0],![0,1,0,0,0,0,0,0,0],![5,0,0,0,0,0,0,0,0],![0,0,0,1,0,0,0,0,0],![0,0,0,0,0,0,0,0,0],![0,0,0,0,0,0,1,1,10]]
def kd667 : Fin 2 → Fin 5 → ℕ := ![![1,1,1,1,1],![1,1,1,1,3]]
def ka667 : Fin 2 → Fin 5 → ℤ := ![![0,1,0,0,0],![0,1,0,2,2]]
def ku667 : Fin 2 → Fin 5 → Fin 4 → ℤ := ![![![1,0,0,0],![0,0,0,0],![0,1,0,0],![0,0,1,0],![0,0,0,1]],![![1,0,0,0],![0,0,0,0],![0,1,0,0],![-1,1,-2,1],![1,0,-2,2]]]
def out667 : List (List U) := output (8 : U) children667
theorem cover667 (w : X → ℝ) (hw : w ∈ space vertices basis667) (hv : good w) : Located chart out667 w := by
  apply W160IntegerNode.internal vertices rows basis667 (8 : U) fs667 ix667 cb667 children667 1 (![0,1,0,0,0] : Fin 5 → ℤ) (by decide +kernel) (vertices_ok _) (by decide +kernel)
    dd667 du667 (by decide +kernel) kd667 ka667 ku667 (by decide +kernel) (by decide +kernel) _ w hw hv
  intro j
  fin_cases j
  · exact cover479
  · exact cover480

def basis668 : Fin 5 → U := ![55,56,62,66,71]
def fs668 : Fin 6 → H := ![16,1,15,17,14,23]
def ix668 : Fin 6 → Fin 1 := ![0,0,0,0,0,0]
def cb668 : Fin 1 → Fin 4 → U := ![basis482]
def children668 : Fin 1 → List (List U) := ![out482]
def dd668 : H → ℕ := ![5,1,5,5,1,5,5,5,5,5,1,1,1,1,1,1,1,1,1,1,1,1,1,1]
def du668 : H → Fin 6 → ℕ := ![![1,0,2,0,1,1],![0,1,0,0,0,0],![0,0,1,0,1,1],![0,0,1,1,1,2],![0,0,0,0,0,0],![0,0,1,0,1,1],![1,0,1,0,1,2],![1,0,1,0,1,1],![0,5,2,0,1,1],![0,0,1,1,1,1],![0,0,0,0,0,0],![0,0,1,1,1,2],![0,0,0,0,0,0],![0,0,1,1,1,2],![0,0,0,0,1,0],![0,0,1,0,0,0],![1,0,0,0,0,0],![0,0,0,1,0,0],![0,0,0,0,0,0],![1,5,2,0,1,2],![0,5,2,0,1,1],![0,5,1,0,0,1],![0,0,0,0,0,0],![0,0,0,0,0,1]]
def kd668 : Fin 1 → Fin 5 → ℕ := ![![1,1,1,1,1]]
def ka668 : Fin 1 → Fin 5 → ℤ := ![![0,1,0,0,0]]
def ku668 : Fin 1 → Fin 5 → Fin 4 → ℤ := ![![![1,0,0,0],![0,0,0,0],![0,1,0,0],![0,0,1,0],![0,0,0,1]]]
def out668 : List (List U) := output (56 : U) children668
theorem cover668 (w : X → ℝ) (hw : w ∈ space vertices basis668) (hv : good w) : Located chart out668 w := by
  apply W160IntegerNode.internal vertices rows basis668 (56 : U) fs668 ix668 cb668 children668 1 (![0,1,0,0,0] : Fin 5 → ℤ) (by decide +kernel) (vertices_ok _) (by decide +kernel)
    dd668 du668 (by decide +kernel) kd668 ka668 ku668 (by decide +kernel) (by decide +kernel) _ w hw hv
  intro j
  fin_cases j
  · exact cover482

def basis669 : Fin 5 → U := ![11,20,28,31,49]
def fs669 : Fin 7 → H := ![0,16,15,5,13,14,10]
def ix669 : Fin 7 → Fin 2 := ![0,0,0,0,0,0,1]
def cb669 : Fin 2 → Fin 4 → U := ![basis447,basis487]
def children669 : Fin 2 → List (List U) := ![out447,out487]
def dd669 : H → ℕ := ![1,15,10,10,10,1,15,15,10,10,1,1,1,1,1,1,1,1,1,1,1,1,1,1]
def du669 : H → Fin 7 → ℕ := ![![1,0,0,0,0,0,0],![5,2,0,0,2,4,1],![0,0,1,0,1,1,0],![0,0,1,0,1,1,0],![0,0,1,0,1,1,2],![0,0,0,1,0,0,0],![5,2,0,0,2,1,1],![5,2,0,0,2,1,1],![10,0,1,0,1,3,2],![0,0,1,0,1,1,0],![0,0,0,0,0,0,1],![0,0,0,0,0,0,0],![0,0,0,0,1,0,1],![0,0,0,0,1,0,0],![0,0,0,0,0,1,0],![0,0,1,0,0,0,0],![0,1,0,0,0,0,0],![0,0,0,0,0,0,0],![0,0,0,0,0,0,0],![5,1,0,0,1,1,0],![5,0,0,0,0,1,0],![5,0,0,0,1,1,1],![0,0,0,0,0,0,0],![0,0,0,0,0,0,0]]
def kd669 : Fin 2 → Fin 5 → ℕ := ![![1,1,1,1,1],![3,2,1,3,1]]
def ka669 : Fin 2 → Fin 5 → ℤ := ![![0,0,1,0,0],![3,1,1,1,0]]
def ku669 : Fin 2 → Fin 5 → Fin 4 → ℤ := ![![![1,0,0,0],![0,1,0,0],![0,0,0,0],![0,0,1,0],![0,0,0,1]],![![-4,3,4,-3],![0,0,2,-1],![0,0,0,0],![0,3,0,-1],![0,1,0,0]]]
def out669 : List (List U) := output (28 : U) children669
theorem cover669 (w : X → ℝ) (hw : w ∈ space vertices basis669) (hv : good w) : Located chart out669 w := by
  apply W160IntegerNode.internal vertices rows basis669 (28 : U) fs669 ix669 cb669 children669 1 (![0,0,1,0,0] : Fin 5 → ℤ) (by decide +kernel) (vertices_ok _) (by decide +kernel)
    dd669 du669 (by decide +kernel) kd669 ka669 ku669 (by decide +kernel) (by decide +kernel) _ w hw hv
  intro j
  fin_cases j
  · exact cover447
  · exact cover487

def basis670 : Fin 5 → U := ![1,30,40,64,69]
def fs670 : Fin 6 → H := ![1,16,15,10,14,23]
def ix670 : Fin 6 → Fin 2 := ![0,0,0,0,0,1]
def cb670 : Fin 2 → Fin 4 → U := ![basis484,basis490]
def children670 : Fin 2 → List (List U) := ![out484,out490]
def dd670 : H → ℕ := ![10,1,10,10,10,10,15,10,10,10,1,1,1,1,1,1,1,1,1,1,2,1,1,1]
def du670 : H → Fin 6 → ℕ := ![![0,2,3,0,1,0],![1,0,0,0,0,0],![0,0,1,0,1,0],![0,0,1,0,1,2],![0,0,1,0,1,2],![0,0,1,2,1,0],![5,2,1,1,0,2],![0,2,1,0,1,0],![10,0,3,2,1,0],![0,0,1,0,1,0],![0,0,0,1,0,0],![0,0,0,1,0,0],![0,0,0,0,0,0],![0,0,0,0,0,0],![0,0,0,0,1,0],![0,0,1,0,0,0],![0,1,0,0,0,0],![0,0,0,0,0,0],![0,0,0,0,0,0],![5,1,1,0,0,0],![0,2,3,0,3,0],![5,0,1,0,0,1],![0,0,0,0,0,0],![0,0,0,0,0,1]]
def kd670 : Fin 2 → Fin 5 → ℕ := ![![1,1,1,1,3],![1,1,1,1,1]]
def ka670 : Fin 2 → Fin 5 → ℤ := ![![1,0,1,1,1],![1,1,0,0,0]]
def ku670 : Fin 2 → Fin 5 → Fin 4 → ℤ := ![![![0,0,0,0],![1,0,0,0],![-1,1,0,0],![-1,0,0,1],![-1,0,3,0]],![![0,0,0,0],![-1,1,0,0],![1,0,0,0],![0,0,1,0],![0,0,0,1]]]
def out670 : List (List U) := output (1 : U) children670
theorem cover670 (w : X → ℝ) (hw : w ∈ space vertices basis670) (hv : good w) : Located chart out670 w := by
  apply W160IntegerNode.internal vertices rows basis670 (1 : U) fs670 ix670 cb670 children670 1 (![1,0,0,0,0] : Fin 5 → ℤ) (by decide +kernel) (vertices_ok _) (by decide +kernel)
    dd670 du670 (by decide +kernel) kd670 ka670 ku670 (by decide +kernel) (by decide +kernel) _ w hw hv
  intro j
  fin_cases j
  · exact cover484
  · exact cover490

def basis671 : Fin 5 → U := ![0,10,11,28,40]
def fs671 : Fin 8 → H := ![0,19,1,16,15,11,14,12]
def ix671 : Fin 8 → Fin 3 := ![0,0,0,0,0,1,0,2]
def cb671 : Fin 3 → Fin 4 → U := ![basis448,basis485,basis490]
def children671 : Fin 3 → List (List U) := ![out448,out485,out490]
def dd671 : H → ℕ := ![1,1,10,10,10,10,15,15,10,10,1,1,1,1,1,1,1,1,1,1,1,1,1,1]
def du671 : H → Fin 8 → ℕ := ![![1,0,0,0,0,0,0,0],![0,0,1,0,0,0,0,0],![0,0,0,0,1,0,1,0],![0,0,0,0,1,0,1,0],![0,0,0,0,1,0,1,2],![0,0,0,0,1,2,1,0],![5,0,0,2,0,0,1,1],![5,0,0,2,0,0,1,1],![10,0,0,0,1,0,3,2],![0,0,0,0,1,0,1,0],![0,0,0,0,0,1,0,1],![0,0,0,0,0,1,0,0],![0,0,0,0,0,0,0,1],![0,0,0,0,0,0,0,0],![0,0,0,0,0,0,1,0],![0,0,0,0,1,0,0,0],![0,0,0,1,0,0,0,0],![0,0,0,0,0,0,0,0],![0,0,0,0,0,0,0,0],![0,1,0,0,0,0,0,0],![5,0,0,0,0,0,1,0],![0,0,5,0,1,0,0,0],![0,0,0,0,0,0,0,0],![0,0,0,0,0,0,0,0]]
def kd671 : Fin 3 → Fin 5 → ℕ := ![![1,1,1,2,1],![1,3,1,1,1],![1,3,3,1,1]]
def ka671 : Fin 3 → Fin 5 → ℤ := ![![1,0,0,2,0],![1,2,0,0,1],![1,1,3,1,0]]
def ku671 : Fin 3 → Fin 5 → Fin 4 → ℤ := ![![![0,0,0,0],![1,0,0,0],![0,1,0,0],![-3,0,3,0],![0,0,0,1]],![![0,0,0,0],![0,-2,3,0],![1,0,0,0],![0,1,0,0],![0,-1,0,1]],![![0,0,0,0],![2,1,-1,0],![-1,1,-3,3],![-1,1,0,0],![1,0,0,0]]]
def out671 : List (List U) := output (0 : U) children671
theorem cover671 (w : X → ℝ) (hw : w ∈ space vertices basis671) (hv : good w) : Located chart out671 w := by
  apply W160IntegerNode.internal vertices rows basis671 (0 : U) fs671 ix671 cb671 children671 1 (![1,0,0,0,0] : Fin 5 → ℤ) (by decide +kernel) (vertices_ok _) (by decide +kernel)
    dd671 du671 (by decide +kernel) kd671 ka671 ku671 (by decide +kernel) (by decide +kernel) _ w hw hv
  intro j
  fin_cases j
  · exact cover448
  · exact cover485
  · exact cover490

end W160ConcreteFan
