import FaceLayer2
set_option maxRecDepth 100000
set_option maxHeartbeats 12000000

namespace W160ConcreteFan
open scoped BigOperators
open W160ClosedMesh W160FaceFan W160MeshNodes W160SpanBasis W160SpanIntegers W160IntegerNode
def basis501 : Fin 4 → U := ![24,35,63,67]
def fs501 : Fin 6 → H := ![16,20,17,18,3,2]
def ix501 : Fin 6 → Fin 2 := ![0,0,0,0,1,0]
def cb501 : Fin 2 → Fin 3 → U := ![basis290,basis304]
def children501 : Fin 2 → List (List U) := ![out290,out304]
def dd501 : H → ℕ := ![5,10,1,1,1,1,10,10,5,5,1,1,1,1,1,1,1,1,1,2,1,1,1,1]
def du501 : H → Fin 6 → ℕ := ![![0,1,1,0,0,0],![1,1,0,0,0,5],![0,0,0,0,0,1],![0,0,0,0,1,0],![0,0,0,0,1,0],![0,0,0,0,0,0],![1,1,0,0,0,5],![1,1,0,0,0,5],![0,1,0,0,5,0],![0,0,1,0,0,5],![0,0,0,0,0,0],![0,0,0,0,0,0],![0,0,0,0,0,5],![0,0,0,0,0,5],![0,0,0,0,0,0],![0,0,0,0,5,0],![1,0,0,0,0,0],![0,0,1,0,0,0],![0,0,0,1,0,0],![1,3,0,0,0,5],![0,1,0,0,0,0],![0,1,0,0,5,0],![0,0,0,0,0,0],![0,0,0,0,0,0]]
def kd501 : Fin 2 → Fin 4 → ℕ := ![![1,1,1,1],![2,1,2,1]]
def ka501 : Fin 2 → Fin 4 → ℤ := ![![0,0,0,1],![1,0,1,1]]
def ku501 : Fin 2 → Fin 4 → Fin 3 → ℤ := ![![![1,0,0],![0,1,0],![0,0,1],![0,0,0]],![![2,-1,0],![1,0,0],![1,-1,1],![0,0,0]]]
def out501 : List (List U) := output (67 : U) children501
theorem cover501 (w : X → ℝ) (hw : w ∈ space vertices basis501) (hv : good w) : Located chart out501 w := by
  apply W160IntegerNode.internal vertices rows basis501 (67 : U) fs501 ix501 cb501 children501 1 (![0,0,0,1] : Fin 4 → ℤ) (by decide +kernel) (vertices_ok _) (by decide +kernel)
    dd501 du501 (by decide +kernel) kd501 ka501 ku501 (by decide +kernel) (by decide +kernel) _ w hw hv
  intro j
  fin_cases j
  · exact cover290
  · exact cover304

def basis502 : Fin 4 → U := ![67,68,76,77]
def out502 : List (List U) := [List.ofFn basis502]
theorem cover502 (w : X → ℝ) (hw : w ∈ space vertices basis502) (hv : good w) : Located chart out502 w :=
  terminal vertices rows basis502 (![15,22,18,20] : Fin 4 → H) (by decide +kernel) w hw hv

def basis503 : Fin 4 → U := ![35,72,76,77]
def out503 : List (List U) := [List.ofFn basis503]
theorem cover503 (w : X → ℝ) (hw : w ∈ space vertices basis503) (hv : good w) : Located chart out503 w :=
  terminal vertices rows basis503 (![12,5,17,21] : Fin 4 → H) (by decide +kernel) w hw hv

def basis504 : Fin 4 → U := ![37,72,76,77]
def out504 : List (List U) := [List.ofFn basis504]
theorem cover504 (w : X → ℝ) (hw : w ∈ space vertices basis504) (hv : good w) : Located chart out504 w :=
  terminal vertices rows basis504 (![23,15,17,21] : Fin 4 → H) (by decide +kernel) w hw hv

def basis505 : Fin 4 → U := ![18,28,61,72]
def fs505 : Fin 6 → H := ![19,20,21,17,2,4]
def ix505 : Fin 6 → Fin 2 := ![0,0,0,0,1,0]
def cb505 : Fin 2 → Fin 3 → U := ![basis273,basis303]
def children505 : Fin 2 → List (List U) := ![out273,out303]
def dd505 : H → ℕ := ![5,10,1,1,1,1,10,10,5,5,1,1,1,1,1,1,2,1,1,1,1,1,1,1]
def du505 : H → Fin 6 → ℕ := ![![0,1,0,1,0,0],![1,0,0,1,0,5],![0,0,0,0,1,0],![0,0,0,0,0,0],![0,0,0,0,0,1],![0,0,0,0,1,0],![1,0,0,1,0,5],![1,0,0,1,0,5],![0,1,0,0,0,5],![0,0,0,1,5,0],![0,0,0,0,0,5],![0,0,0,0,0,0],![0,0,0,0,0,5],![0,0,0,0,0,0],![0,0,0,0,0,0],![0,0,0,0,5,0],![1,0,0,3,0,5],![0,0,0,1,0,0],![0,0,0,1,5,0],![1,0,0,0,0,0],![0,1,0,0,0,0],![0,0,1,0,0,0],![0,0,0,0,0,0],![0,0,0,0,0,0]]
def kd505 : Fin 2 → Fin 4 → ℕ := ![![1,1,1,1],![2,1,2,1]]
def ka505 : Fin 2 → Fin 4 → ℤ := ![![0,0,0,1],![1,0,1,1]]
def ku505 : Fin 2 → Fin 4 → Fin 3 → ℤ := ![![![1,0,0],![0,1,0],![0,0,1],![0,0,0]],![![2,0,-1],![1,0,0],![1,1,-1],![0,0,0]]]
def out505 : List (List U) := output (72 : U) children505
theorem cover505 (w : X → ℝ) (hw : w ∈ space vertices basis505) (hv : good w) : Located chart out505 w := by
  apply W160IntegerNode.internal vertices rows basis505 (72 : U) fs505 ix505 cb505 children505 1 (![0,0,0,1] : Fin 4 → ℤ) (by decide +kernel) (vertices_ok _) (by decide +kernel)
    dd505 du505 (by decide +kernel) kd505 ka505 ku505 (by decide +kernel) (by decide +kernel) _ w hw hv
  intro j
  fin_cases j
  · exact cover273
  · exact cover303

def basis506 : Fin 4 → U := ![66,71,72,76]
def fs506 : Fin 6 → H := ![1,21,18,17,2,3]
def ix506 : Fin 6 → Fin 2 := ![0,0,0,0,0,1]
def cb506 : Fin 2 → Fin 3 → U := ![basis295,basis306]
def children506 : Fin 2 → List (List U) := ![out295,out306]
def dd506 : H → ℕ := ![1,1,1,1,1,1,1,1,5,5,1,1,1,1,1,1,1,1,1,1,1,1,1,1]
def du506 : H → Fin 6 → ℕ := ![![1,0,0,0,1,1],![1,0,0,0,0,0],![0,0,0,0,1,0],![0,0,0,0,0,1],![0,0,0,0,0,0],![0,0,0,0,1,0],![1,0,0,0,0,1],![1,0,0,0,0,1],![0,1,0,0,5,0],![0,0,1,0,0,5],![0,0,0,0,0,0],![0,0,0,0,0,5],![0,0,0,0,0,0],![0,0,0,0,0,5],![0,0,0,0,0,0],![0,0,0,0,5,0],![5,0,0,1,0,0],![0,0,0,1,0,0],![0,0,1,0,0,0],![5,1,0,0,0,5],![0,1,0,0,5,0],![0,1,0,0,0,0],![0,0,0,0,0,0],![0,0,0,0,0,0]]
def kd506 : Fin 2 → Fin 4 → ℕ := ![![1,1,1,1],![1,2,1,1]]
def ka506 : Fin 2 → Fin 4 → ℤ := ![![1,0,0,1],![1,1,0,0]]
def ku506 : Fin 2 → Fin 4 → Fin 3 → ℤ := ![![![0,0,0],![1,0,0],![0,1,0],![-2,1,1]],![![0,0,0],![1,-1,1],![1,0,0],![0,1,0]]]
def out506 : List (List U) := output (66 : U) children506
theorem cover506 (w : X → ℝ) (hw : w ∈ space vertices basis506) (hv : good w) : Located chart out506 w := by
  apply W160IntegerNode.internal vertices rows basis506 (66 : U) fs506 ix506 cb506 children506 1 (![1,0,0,0] : Fin 4 → ℤ) (by decide +kernel) (vertices_ok _) (by decide +kernel)
    dd506 du506 (by decide +kernel) kd506 ka506 ku506 (by decide +kernel) (by decide +kernel) _ w hw hv
  intro j
  fin_cases j
  · exact cover295
  · exact cover306

def basis507 : Fin 4 → U := ![68,73,76,77]
def out507 : List (List U) := [List.ofFn basis507]
theorem cover507 (w : X → ℝ) (hw : w ∈ space vertices basis507) (hv : good w) : Located chart out507 w :=
  terminal vertices rows basis507 (![3,2,18,21] : Fin 4 → H) (by decide +kernel) w hw hv

def basis508 : Fin 4 → U := ![72,73,76,77]
def out508 : List (List U) := [List.ofFn basis508]
theorem cover508 (w : X → ℝ) (hw : w ∈ space vertices basis508) (hv : good w) : Located chart out508 w :=
  terminal vertices rows basis508 (![15,22,17,21] : Fin 4 → H) (by decide +kernel) w hw hv

end W160ConcreteFan
