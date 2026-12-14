import FaceLayer2
set_option maxRecDepth 100000
set_option maxHeartbeats 12000000

namespace W160ConcreteFan
open scoped BigOperators
open W160ClosedMesh W160FaceFan W160MeshNodes W160SpanBasis W160SpanIntegers W160IntegerNode
def basis433 : Fin 4 → U := ![9,15,16,72]
def fs433 : Fin 5 → H := ![0,19,15,1,17]
def ix433 : Fin 5 → Fin 1 := ![0,0,0,0,0]
def cb433 : Fin 1 → Fin 3 → U := ![basis249]
def children433 : Fin 1 → List (List U) := ![out249]
def dd433 : H → ℕ := ![1,1,5,5,5,1,1,5,1,5,1,1,1,1,1,1,1,1,1,1,1,1,1,1]
def du433 : H → Fin 5 → ℕ := ![![1,0,0,0,0],![0,0,0,1,0],![5,0,0,20,1],![0,0,0,5,1],![0,0,0,5,1],![1,0,0,1,0],![0,0,0,1,0],![0,1,0,5,1],![1,0,0,1,0],![0,0,1,10,1],![0,0,0,0,0],![0,0,0,0,0],![0,0,0,15,1],![0,0,0,15,1],![0,0,0,0,0],![0,0,1,0,0],![0,0,0,0,0],![0,0,0,0,1],![0,0,1,5,0],![0,1,0,0,0],![5,1,0,0,0],![0,0,0,0,0],![0,1,0,0,1],![0,0,0,0,0]]
def kd433 : Fin 1 → Fin 4 → ℕ := ![![1,1,1,1]]
def ka433 : Fin 1 → Fin 4 → ℤ := ![![1,0,0,0]]
def ku433 : Fin 1 → Fin 4 → Fin 3 → ℤ := ![![![0,0,0],![1,0,0],![0,1,0],![0,0,1]]]
def out433 : List (List U) := output (9 : U) children433
theorem cover433 (w : X → ℝ) (hw : w ∈ space vertices basis433) (hv : good w) : Located chart out433 w := by
  apply W160IntegerNode.internal vertices rows basis433 (9 : U) fs433 ix433 cb433 children433 1 (![1,0,0,0] : Fin 4 → ℤ) (by decide +kernel) (vertices_ok _) (by decide +kernel)
    dd433 du433 (by decide +kernel) kd433 ka433 ku433 (by decide +kernel) (by decide +kernel) _ w hw hv
  intro j
  fin_cases j
  · exact cover249

def basis434 : Fin 4 → U := ![15,16,17,39]
def fs434 : Fin 5 → H := ![0,19,15,23,12]
def ix434 : Fin 5 → Fin 2 := ![0,0,0,0,1]
def cb434 : Fin 2 → Fin 3 → U := ![basis232,basis250]
def children434 : Fin 2 → List (List U) := ![out232,out250]
def dd434 : H → ℕ := ![1,15,15,15,15,15,15,15,15,15,1,1,1,1,1,1,1,1,3,1,1,1,1,1]
def du434 : H → Fin 5 → ℕ := ![![1,0,0,0,0],![0,0,0,1,1],![15,0,0,4,4],![0,0,0,1,1],![0,0,0,1,1],![15,0,0,4,1],![0,0,0,1,1],![0,3,0,1,1],![15,0,0,1,1],![0,0,3,2,2],![0,0,0,0,0],![0,0,0,0,0],![0,0,0,0,1],![0,0,0,0,1],![0,0,0,0,0],![0,0,1,0,0],![0,0,0,0,0],![0,0,0,0,0],![0,0,3,4,1],![0,1,0,0,0],![5,1,0,1,0],![0,0,0,0,0],![0,1,0,1,0],![0,0,0,1,0]]
def kd434 : Fin 2 → Fin 4 → ℕ := ![![1,1,1,1],![1,3,9,1]]
def ka434 : Fin 2 → Fin 4 → ℤ := ![![1,0,0,0],![1,3,3,0]]
def ku434 : Fin 2 → Fin 4 → Fin 3 → ℤ := ![![![0,0,0],![1,0,0],![0,1,0],![0,0,1]],![![0,0,0],![0,-2,2],![8,-2,0],![1,0,0]]]
def out434 : List (List U) := output (15 : U) children434
theorem cover434 (w : X → ℝ) (hw : w ∈ space vertices basis434) (hv : good w) : Located chart out434 w := by
  apply W160IntegerNode.internal vertices rows basis434 (15 : U) fs434 ix434 cb434 children434 1 (![1,0,0,0] : Fin 4 → ℤ) (by decide +kernel) (vertices_ok _) (by decide +kernel)
    dd434 du434 (by decide +kernel) kd434 ka434 ku434 (by decide +kernel) (by decide +kernel) _ w hw hv
  intro j
  fin_cases j
  · exact cover232
  · exact cover250

def basis435 : Fin 4 → U := ![39,59,72,73]
def out435 : List (List U) := [List.ofFn basis435]
theorem cover435 (w : X → ℝ) (hw : w ∈ space vertices basis435) (hv : good w) : Located chart out435 w :=
  terminal vertices rows basis435 (![1,17,15,19] : Fin 4 → H) (by decide +kernel) w hw hv

def basis436 : Fin 4 → U := ![58,59,67,73]
def fs436 : Fin 5 → H := ![19,15,18,21,23]
def ix436 : Fin 5 → Fin 1 := ![0,0,0,0,0]
def cb436 : Fin 1 → Fin 3 → U := ![basis226]
def children436 : Fin 1 → List (List U) := ![out226]
def dd436 : H → ℕ := ![5,1,5,5,5,5,1,5,5,5,1,1,1,1,1,1,1,1,1,1,1,1,1,1]
def du436 : H → Fin 5 → ℕ := ![![1,1,0,0,1],![0,0,0,0,0],![1,0,1,0,1],![0,0,0,1,1],![0,0,0,1,1],![1,0,1,0,1],![0,0,0,0,0],![1,0,0,0,1],![1,1,0,0,1],![0,1,0,0,1],![0,0,0,0,0],![0,0,0,0,0],![0,0,0,0,0],![0,0,0,0,0],![0,0,0,0,0],![0,1,0,0,0],![0,0,0,0,0],![0,0,0,1,1],![0,0,1,0,0],![1,0,0,0,0],![2,0,1,0,1],![0,0,0,1,0],![1,0,0,0,2],![0,0,0,0,1]]
def kd436 : Fin 1 → Fin 4 → ℕ := ![![1,1,1,1]]
def ka436 : Fin 1 → Fin 4 → ℤ := ![![0,0,0,1]]
def ku436 : Fin 1 → Fin 4 → Fin 3 → ℤ := ![![![1,0,0],![0,1,0],![0,0,1],![0,0,0]]]
def out436 : List (List U) := output (73 : U) children436
theorem cover436 (w : X → ℝ) (hw : w ∈ space vertices basis436) (hv : good w) : Located chart out436 w := by
  apply W160IntegerNode.internal vertices rows basis436 (73 : U) fs436 ix436 cb436 children436 1 (![0,0,0,1] : Fin 4 → ℤ) (by decide +kernel) (vertices_ok _) (by decide +kernel)
    dd436 du436 (by decide +kernel) kd436 ka436 ku436 (by decide +kernel) (by decide +kernel) _ w hw hv
  intro j
  fin_cases j
  · exact cover226

def basis437 : Fin 4 → U := ![64,65,68,72]
def fs437 : Fin 6 → H := ![2,22,19,15,3,6]
def ix437 : Fin 6 → Fin 2 := ![0,0,0,0,0,1]
def cb437 : Fin 2 → Fin 3 → U := ![basis228,basis251]
def children437 : Fin 2 → List (List U) := ![out228,out251]
def dd437 : H → ℕ := ![1,1,1,1,1,1,1,5,1,5,1,1,1,1,1,1,1,1,1,1,1,1,1,1]
def du437 : H → Fin 6 → ℕ := ![![1,0,0,0,1,1],![0,0,0,0,0,0],![1,0,0,0,0,0],![0,0,0,0,1,0],![0,0,0,0,1,0],![1,0,0,0,0,1],![0,0,0,0,0,1],![0,1,0,0,0,5],![1,0,0,0,0,1],![0,0,0,1,5,0],![0,0,0,0,0,5],![0,0,0,0,0,5],![0,0,0,0,0,0],![0,0,0,0,0,0],![0,0,0,0,0,0],![0,0,0,1,0,0],![0,0,0,0,5,5],![0,0,0,0,10,0],![0,0,0,1,0,0],![0,0,1,0,0,0],![5,0,1,0,0,0],![0,0,0,0,0,0],![0,1,0,0,0,0],![0,0,0,0,0,0]]
def kd437 : Fin 2 → Fin 4 → ℕ := ![![1,1,1,1],![1,2,1,1]]
def ka437 : Fin 2 → Fin 4 → ℤ := ![![1,0,0,0],![1,1,0,0]]
def ku437 : Fin 2 → Fin 4 → Fin 3 → ℤ := ![![![0,0,0],![1,0,0],![0,1,0],![0,0,1]],![![0,0,0],![1,1,-1],![1,0,0],![0,1,0]]]
def out437 : List (List U) := output (64 : U) children437
theorem cover437 (w : X → ℝ) (hw : w ∈ space vertices basis437) (hv : good w) : Located chart out437 w := by
  apply W160IntegerNode.internal vertices rows basis437 (64 : U) fs437 ix437 cb437 children437 1 (![1,0,0,0] : Fin 4 → ℤ) (by decide +kernel) (vertices_ok _) (by decide +kernel)
    dd437 du437 (by decide +kernel) kd437 ka437 ku437 (by decide +kernel) (by decide +kernel) _ w hw hv
  intro j
  fin_cases j
  · exact cover228
  · exact cover251

def basis438 : Fin 4 → U := ![66,68,70,72]
def fs438 : Fin 6 → H := ![20,22,19,15,4,6]
def ix438 : Fin 6 → Fin 2 := ![0,0,0,0,0,1]
def cb438 : Fin 2 → Fin 3 → U := ![basis229,basis251]
def children438 : Fin 2 → List (List U) := ![out229,out251]
def dd438 : H → ℕ := ![10,1,10,1,1,10,1,5,10,5,1,1,1,1,1,1,1,1,1,1,1,1,1,1]
def du438 : H → Fin 6 → ℕ := ![![1,0,0,1,10,10],![0,0,0,0,0,0],![1,0,0,1,0,0],![0,0,0,0,1,1],![0,0,0,0,1,0],![1,0,0,1,0,0],![0,0,0,0,0,1],![0,1,0,0,0,5],![1,0,0,1,0,0],![0,0,0,1,5,5],![0,0,0,0,0,0],![0,0,0,0,0,5],![0,0,0,0,0,0],![0,0,0,0,0,5],![0,0,0,0,0,0],![0,0,0,1,0,0],![0,0,0,0,5,5],![0,0,0,0,10,5],![0,0,0,1,0,0],![0,0,1,0,0,0],![1,0,0,0,0,0],![0,0,0,0,0,0],![0,1,0,0,0,0],![0,0,0,0,0,0]]
def kd438 : Fin 2 → Fin 4 → ℕ := ![![1,1,1,1],![1,1,3,1]]
def ka438 : Fin 2 → Fin 4 → ℤ := ![![1,0,0,0],![1,0,1,0]]
def ku438 : Fin 2 → Fin 4 → Fin 3 → ℤ := ![![![0,0,0],![1,0,0],![0,1,0],![0,0,1]],![![0,0,0],![1,0,0],![1,2,-1],![0,1,0]]]
def out438 : List (List U) := output (66 : U) children438
theorem cover438 (w : X → ℝ) (hw : w ∈ space vertices basis438) (hv : good w) : Located chart out438 w := by
  apply W160IntegerNode.internal vertices rows basis438 (66 : U) fs438 ix438 cb438 children438 1 (![1,0,0,0] : Fin 4 → ℤ) (by decide +kernel) (vertices_ok _) (by decide +kernel)
    dd438 du438 (by decide +kernel) kd438 ka438 ku438 (by decide +kernel) (by decide +kernel) _ w hw hv
  intro j
  fin_cases j
  · exact cover229
  · exact cover251

def basis439 : Fin 4 → U := ![8,56,71,73]
def fs439 : Fin 5 → H := ![22,15,18,21,23]
def ix439 : Fin 5 → Fin 1 := ![0,0,0,0,0]
def cb439 : Fin 1 → Fin 3 → U := ![basis230]
def children439 : Fin 1 → List (List U) := ![out230]
def dd439 : H → ℕ := ![5,1,5,5,1,5,5,5,5,5,1,1,1,1,1,1,1,1,1,1,1,1,1,1]
def du439 : H → Fin 5 → ℕ := ![![1,1,0,1,0],![0,0,0,0,0],![1,1,0,0,1],![0,0,0,1,1],![0,0,0,0,0],![1,1,0,0,1],![0,0,0,1,1],![1,0,0,1,0],![1,1,0,1,0],![0,1,0,0,1],![0,0,0,0,0],![0,0,0,1,1],![0,0,0,0,0],![0,0,0,1,1],![0,0,0,0,0],![0,1,0,0,0],![0,0,0,0,0],![0,0,0,0,0],![0,0,1,0,0],![1,0,0,2,0],![2,1,0,1,0],![0,0,0,1,0],![1,0,0,0,0],![0,0,0,0,1]]
def kd439 : Fin 1 → Fin 4 → ℕ := ![![1,1,1,1]]
def ka439 : Fin 1 → Fin 4 → ℤ := ![![0,0,0,1]]
def ku439 : Fin 1 → Fin 4 → Fin 3 → ℤ := ![![![1,0,0],![0,1,0],![0,0,1],![0,0,0]]]
def out439 : List (List U) := output (73 : U) children439
theorem cover439 (w : X → ℝ) (hw : w ∈ space vertices basis439) (hv : good w) : Located chart out439 w := by
  apply W160IntegerNode.internal vertices rows basis439 (73 : U) fs439 ix439 cb439 children439 1 (![0,0,0,1] : Fin 4 → ℤ) (by decide +kernel) (vertices_ok _) (by decide +kernel)
    dd439 du439 (by decide +kernel) kd439 ka439 ku439 (by decide +kernel) (by decide +kernel) _ w hw hv
  intro j
  fin_cases j
  · exact cover230

def basis440 : Fin 4 → U := ![66,71,72,73]
def out440 : List (List U) := [List.ofFn basis440]
theorem cover440 (w : X → ℝ) (hw : w ∈ space vertices basis440) (hv : good w) : Located chart out440 w :=
  terminal vertices rows basis440 (![16,21,18,22] : Fin 4 → H) (by decide +kernel) w hw hv

def basis441 : Fin 4 → U := ![67,71,72,73]
def out441 : List (List U) := [List.ofFn basis441]
theorem cover441 (w : X → ℝ) (hw : w ∈ space vertices basis441) (hv : good w) : Located chart out441 w :=
  terminal vertices rows basis441 (![4,6,18,22] : Fin 4 → H) (by decide +kernel) w hw hv

def basis442 : Fin 4 → U := ![11,15,18,61]
def fs442 : Fin 6 → H := ![0,3,16,21,10,13]
def ix442 : Fin 6 → Fin 2 := ![0,0,0,0,0,1]
def cb442 : Fin 2 → Fin 3 → U := ![basis180,basis252]
def children442 : Fin 2 → List (List U) := ![out180,out252]
def dd442 : H → ℕ := ![1,15,15,1,15,15,15,15,15,15,1,1,1,1,1,3,1,1,1,1,1,1,1,1]
def du442 : H → Fin 6 → ℕ := ![![1,0,0,0,0,0],![0,0,1,0,1,1],![0,0,1,0,1,4],![0,1,0,0,0,0],![5,0,0,2,2,1],![0,0,1,0,1,1],![0,0,1,0,1,1],![0,0,1,0,1,1],![5,0,0,2,2,1],![15,0,1,0,1,4],![0,0,0,0,1,0],![0,0,0,0,0,0],![0,0,0,0,1,1],![0,0,0,0,0,1],![0,0,0,0,0,0],![10,0,0,1,1,2],![0,0,1,0,0,0],![5,0,0,0,0,0],![0,0,1,0,0,1],![0,0,0,0,0,0],![0,0,0,0,0,0],![0,0,0,1,0,0],![0,0,0,0,0,0],![0,0,0,0,0,0]]
def kd442 : Fin 2 → Fin 4 → ℕ := ![![1,1,1,1],![1,1,1,1]]
def ka442 : Fin 2 → Fin 4 → ℤ := ![![1,1,0,0],![0,1,0,0]]
def ku442 : Fin 2 → Fin 4 → Fin 3 → ℤ := ![![![2,-2,0],![0,0,0],![1,0,0],![0,0,1]],![![1,0,0],![0,0,0],![0,1,0],![0,0,1]]]
def out442 : List (List U) := output (15 : U) children442
theorem cover442 (w : X → ℝ) (hw : w ∈ space vertices basis442) (hv : good w) : Located chart out442 w := by
  apply W160IntegerNode.internal vertices rows basis442 (15 : U) fs442 ix442 cb442 children442 1 (![0,1,0,0] : Fin 4 → ℤ) (by decide +kernel) (vertices_ok _) (by decide +kernel)
    dd442 du442 (by decide +kernel) kd442 ka442 ku442 (by decide +kernel) (by decide +kernel) _ w hw hv
  intro j
  fin_cases j
  · exact cover180
  · exact cover252

def basis443 : Fin 4 → U := ![11,12,18,61]
def fs443 : Fin 7 → H := ![0,3,15,18,22,21,10]
def ix443 : Fin 7 → Fin 3 := ![0,0,0,0,1,0,2]
def cb443 : Fin 3 → Fin 3 → U := ![basis201,basis252,basis255]
def children443 : Fin 3 → List (List U) := ![out201,out252,out255]
def dd443 : H → ℕ := ![1,15,15,1,15,15,15,15,10,15,1,1,1,1,1,1,1,1,1,1,1,1,1,1]
def du443 : H → Fin 7 → ℕ := ![![1,0,0,0,0,0,0],![0,0,0,1,0,0,1],![0,0,0,1,0,0,1],![0,1,0,0,0,0,0],![5,0,0,0,2,2,2],![0,0,0,1,0,0,1],![0,0,0,1,0,0,1],![0,0,0,1,3,0,1],![0,0,1,0,0,1,1],![15,0,0,1,0,0,1],![0,0,0,0,0,0,1],![0,0,0,0,0,0,0],![0,0,0,0,0,0,1],![0,0,0,0,0,0,0],![0,0,0,0,0,0,0],![0,0,1,0,0,0,0],![0,0,0,1,1,0,0],![5,0,0,0,1,0,0],![0,0,0,1,0,0,0],![0,0,0,0,0,0,0],![0,0,0,0,0,0,0],![0,0,0,0,0,1,0],![0,0,0,0,1,0,0],![0,0,0,0,0,0,0]]
def kd443 : Fin 3 → Fin 4 → ℕ := ![![1,1,4,2],![1,3,1,1],![2,6,2,4]]
def ka443 : Fin 3 → Fin 4 → ℤ := ![![0,0,4,4],![0,4,0,0],![2,6,2,2]]
def ku443 : Fin 3 → Fin 4 → Fin 3 → ℤ := ![![![1,0,0],![0,1,0],![3,-3,0],![0,-3,1]],![![1,0,0],![3,-4,0],![0,1,0],![0,0,1]],![![2,-1,-1],![2,1,-3],![1,-1,0],![0,-1,3]]]
def out443 : List (List U) := output (19 : U) children443
theorem cover443 (w : X → ℝ) (hw : w ∈ space vertices basis443) (hv : good w) : Located chart out443 w := by
  apply W160IntegerNode.internal vertices rows basis443 (19 : U) fs443 ix443 cb443 children443 4 (![-3,3,4,0] : Fin 4 → ℤ) (by decide +kernel) (vertices_ok _) (by decide +kernel)
    dd443 du443 (by decide +kernel) kd443 ka443 ku443 (by decide +kernel) (by decide +kernel) _ w hw hv
  intro j
  fin_cases j
  · exact cover201
  · exact cover252
  · exact cover255

def basis444 : Fin 4 → U := ![14,15,34,43]
def fs444 : Fin 7 → H := ![0,16,15,1,11,14,12]
def ix444 : Fin 7 → Fin 3 := ![0,0,0,1,0,0,2]
def cb444 : Fin 3 → Fin 3 → U := ![basis164,basis204,basis257]
def children444 : Fin 3 → List (List U) := ![out164,out204,out257]
def dd444 : H → ℕ := ![1,1,15,15,15,15,15,15,15,15,1,1,1,1,1,1,1,1,1,1,1,1,1,1]
def du444 : H → Fin 7 → ℕ := ![![1,0,0,0,0,0,0],![0,0,0,1,0,0,0],![5,0,0,0,0,1,4],![5,0,0,0,3,1,1],![5,0,0,0,0,1,1],![5,0,0,0,0,1,1],![5,0,0,0,0,1,1],![5,0,0,0,0,1,1],![5,0,0,0,0,1,1],![20,0,0,0,0,4,4],![0,0,0,0,0,0,0],![0,0,0,0,1,0,0],![0,0,0,0,0,0,1],![0,0,0,0,1,0,1],![0,0,0,0,0,1,0],![0,0,1,0,0,0,0],![0,1,0,0,0,0,0],![5,0,0,0,0,1,0],![0,1,0,0,0,0,1],![0,0,0,0,0,0,0],![0,0,0,0,0,0,0],![0,0,0,0,0,0,0],![0,0,0,0,0,0,0],![0,0,0,0,0,0,0]]
def kd444 : Fin 3 → Fin 4 → ℕ := ![![1,1,1,1],![1,1,1,1],![9,1,9,1]]
def ka444 : Fin 3 → Fin 4 → ℤ := ![![0,1,0,0],![1,1,3,0],![3,1,3,0]]
def ku444 : Fin 3 → Fin 4 → Fin 3 → ℤ := ![![![1,0,0],![0,0,0],![0,1,0],![0,0,1]],![![1,-1,0],![0,0,0],![1,-4,1],![1,0,0]],![![7,2,-3],![0,0,0],![1,8,-3],![1,0,0]]]
def out444 : List (List U) := output (15 : U) children444
theorem cover444 (w : X → ℝ) (hw : w ∈ space vertices basis444) (hv : good w) : Located chart out444 w := by
  apply W160IntegerNode.internal vertices rows basis444 (15 : U) fs444 ix444 cb444 children444 1 (![0,1,0,0] : Fin 4 → ℤ) (by decide +kernel) (vertices_ok _) (by decide +kernel)
    dd444 du444 (by decide +kernel) kd444 ka444 ku444 (by decide +kernel) (by decide +kernel) _ w hw hv
  intro j
  fin_cases j
  · exact cover164
  · exact cover204
  · exact cover257

def basis445 : Fin 4 → U := ![9,15,47,68]
def fs445 : Fin 5 → H := ![16,1,11,22,12]
def ix445 : Fin 5 → Fin 2 := ![0,0,0,0,1]
def cb445 : Fin 2 → Fin 3 → U := ![basis256,basis258]
def children445 : Fin 2 → List (List U) := ![out256,out258]
def dd445 : H → ℕ := ![5,1,5,15,15,5,5,15,5,5,1,1,1,1,1,1,1,1,1,1,1,1,1,1]
def du445 : H → Fin 5 → ℕ := ![![1,0,1,0,0],![0,1,0,0,0],![0,5,1,0,1],![1,0,4,2,1],![1,0,1,2,1],![0,5,1,0,0],![0,5,1,0,0],![1,0,1,2,1],![0,5,1,0,0],![1,5,2,0,1],![0,0,0,0,0],![0,0,1,0,0],![0,0,0,0,1],![0,0,1,0,1],![0,0,0,0,0],![0,10,2,0,0],![1,0,0,0,0],![1,0,1,1,0],![0,15,2,0,0],![0,0,0,0,0],![0,0,0,0,0],![0,0,0,0,0],![0,0,0,1,0],![0,0,0,0,0]]
def kd445 : Fin 2 → Fin 4 → ℕ := ![![1,1,1,2],![1,1,3,1]]
def ka445 : Fin 2 → Fin 4 → ℤ := ![![1,0,0,2],![1,1,2,0]]
def ku445 : Fin 2 → Fin 4 → Fin 3 → ℤ := ![![![0,0,0],![1,0,0],![0,1,0],![0,-3,3]],![![0,0,0],![-1,0,1],![-2,3,0],![1,0,0]]]
def out445 : List (List U) := output (9 : U) children445
theorem cover445 (w : X → ℝ) (hw : w ∈ space vertices basis445) (hv : good w) : Located chart out445 w := by
  apply W160IntegerNode.internal vertices rows basis445 (9 : U) fs445 ix445 cb445 children445 1 (![1,0,0,0] : Fin 4 → ℤ) (by decide +kernel) (vertices_ok _) (by decide +kernel)
    dd445 du445 (by decide +kernel) kd445 ka445 ku445 (by decide +kernel) (by decide +kernel) _ w hw hv
  intro j
  fin_cases j
  · exact cover256
  · exact cover258

def basis446 : Fin 4 → U := ![9,15,68,72]
def fs446 : Fin 5 → H := ![16,1,20,22,12]
def ix446 : Fin 5 → Fin 1 := ![0,0,0,0,0]
def cb446 : Fin 1 → Fin 3 → U := ![basis253]
def children446 : Fin 1 → List (List U) := ![out253]
def dd446 : H → ℕ := ![5,1,5,15,15,5,1,15,5,5,1,1,1,1,1,1,1,1,1,1,1,1,1,1]
def du446 : H → Fin 5 → ℕ := ![![1,0,1,0,0],![0,1,0,0,0],![0,5,1,0,1],![1,0,0,2,1],![1,0,0,2,1],![0,5,1,0,0],![0,1,0,0,0],![1,0,0,2,1],![0,5,1,0,0],![1,5,1,0,1],![0,0,0,0,0],![0,0,0,0,0],![0,0,0,0,1],![0,0,0,0,1],![0,0,0,0,0],![0,10,1,0,0],![1,0,0,0,0],![1,0,0,1,0],![0,15,1,0,0],![0,0,0,0,0],![0,0,1,0,0],![0,0,0,0,0],![0,0,0,1,0],![0,0,0,0,0]]
def kd446 : Fin 1 → Fin 4 → ℕ := ![![1,1,1,1]]
def ka446 : Fin 1 → Fin 4 → ℤ := ![![0,0,0,1]]
def ku446 : Fin 1 → Fin 4 → Fin 3 → ℤ := ![![![1,0,0],![0,1,0],![0,0,1],![0,0,0]]]
def out446 : List (List U) := output (72 : U) children446
theorem cover446 (w : X → ℝ) (hw : w ∈ space vertices basis446) (hv : good w) : Located chart out446 w := by
  apply W160IntegerNode.internal vertices rows basis446 (72 : U) fs446 ix446 cb446 children446 1 (![0,0,0,1] : Fin 4 → ℤ) (by decide +kernel) (vertices_ok _) (by decide +kernel)
    dd446 du446 (by decide +kernel) kd446 ka446 ku446 (by decide +kernel) (by decide +kernel) _ w hw hv
  intro j
  fin_cases j
  · exact cover253

def basis447 : Fin 4 → U := ![11,20,31,49]
def fs447 : Fin 6 → H := ![0,15,5,13,14,10]
def ix447 : Fin 6 → Fin 2 := ![0,0,0,0,1,0]
def cb447 : Fin 2 → Fin 3 → U := ![basis259,basis260]
def children447 : Fin 2 → List (List U) := ![out259,out260]
def dd447 : H → ℕ := ![1,15,15,15,15,1,15,15,15,15,1,1,1,1,1,1,1,1,1,1,1,1,1,1]
def du447 : H → Fin 6 → ℕ := ![![1,0,0,0,0,0],![5,0,0,2,4,1],![5,0,0,2,1,1],![5,0,0,2,1,1],![5,0,0,2,1,4],![0,0,1,0,0,0],![5,0,0,2,1,1],![5,0,0,2,1,1],![20,0,0,2,4,4],![5,0,0,2,1,1],![0,0,0,0,0,1],![0,0,0,0,0,0],![0,0,0,1,0,1],![0,0,0,1,0,0],![0,0,0,0,1,0],![0,1,0,0,0,0],![0,0,0,0,0,0],![0,0,0,0,0,0],![0,0,0,0,0,0],![5,0,0,1,1,0],![5,0,0,0,1,0],![5,0,0,1,1,1],![0,0,0,0,0,0],![0,0,0,0,0,0]]
def kd447 : Fin 2 → Fin 4 → ℕ := ![![1,4,1,1],![1,1,3,3]]
def ka447 : Fin 2 → Fin 4 → ℤ := ![![0,4,0,0],![0,0,4,4]]
def ku447 : Fin 2 → Fin 4 → Fin 3 → ℤ := ![![![1,0,0],![3,-3,0],![0,1,0],![0,0,1]],![![1,0,0],![0,1,0],![3,-4,0],![3,-6,2]]]
def out447 : List (List U) := output (33 : U) children447
theorem cover447 (w : X → ℝ) (hw : w ∈ space vertices basis447) (hv : good w) : Located chart out447 w := by
  apply W160IntegerNode.internal vertices rows basis447 (33 : U) fs447 ix447 cb447 children447 4 (![-3,4,3,0] : Fin 4 → ℤ) (by decide +kernel) (vertices_ok _) (by decide +kernel)
    dd447 du447 (by decide +kernel) kd447 ka447 ku447 (by decide +kernel) (by decide +kernel) _ w hw hv
  intro j
  fin_cases j
  · exact cover259
  · exact cover260

def basis448 : Fin 4 → U := ![10,11,31,40]
def fs448 : Fin 7 → H := ![0,19,15,1,11,14,12]
def ix448 : Fin 7 → Fin 3 := ![0,0,0,1,0,0,2]
def cb448 : Fin 3 → Fin 3 → U := ![basis165,basis203,basis263]
def children448 : Fin 3 → List (List U) := ![out165,out203,out263]
def dd448 : H → ℕ := ![1,1,15,15,15,15,15,15,15,15,1,1,1,1,1,1,1,1,1,1,1,1,1,1]
def du448 : H → Fin 7 → ℕ := ![![1,0,0,0,0,0,0],![0,0,0,1,0,0,0],![5,0,0,0,0,1,1],![5,0,0,0,0,1,1],![5,0,0,0,0,1,4],![5,0,0,0,3,1,1],![5,0,0,0,0,1,1],![5,0,0,0,0,1,1],![20,0,0,0,0,4,4],![5,0,0,0,0,1,1],![0,0,0,0,1,0,1],![0,0,0,0,1,0,0],![0,0,0,0,0,0,1],![0,0,0,0,0,0,0],![0,0,0,0,0,1,0],![0,0,1,0,0,0,0],![0,0,0,0,0,0,0],![0,0,0,0,0,0,0],![0,0,0,0,0,0,0],![0,1,0,0,0,0,0],![5,0,0,0,0,1,0],![0,1,0,0,0,0,1],![0,0,0,0,0,0,0],![0,0,0,0,0,0,0]]
def kd448 : Fin 3 → Fin 4 → ℕ := ![![1,1,1,1],![1,1,1,1],![9,1,9,1]]
def ka448 : Fin 3 → Fin 4 → ℤ := ![![0,1,0,0],![1,1,3,0],![3,1,3,0]]
def ku448 : Fin 3 → Fin 4 → Fin 3 → ℤ := ![![![1,0,0],![0,0,0],![0,1,0],![0,0,1]],![![1,-1,0],![0,0,0],![1,-4,1],![1,0,0]],![![7,2,-3],![0,0,0],![1,8,-3],![1,0,0]]]
def out448 : List (List U) := output (11 : U) children448
theorem cover448 (w : X → ℝ) (hw : w ∈ space vertices basis448) (hv : good w) : Located chart out448 w := by
  apply W160IntegerNode.internal vertices rows basis448 (11 : U) fs448 ix448 cb448 children448 1 (![0,1,0,0] : Fin 4 → ℤ) (by decide +kernel) (vertices_ok _) (by decide +kernel)
    dd448 du448 (by decide +kernel) kd448 ka448 ku448 (by decide +kernel) (by decide +kernel) _ w hw hv
  intro j
  fin_cases j
  · exact cover165
  · exact cover203
  · exact cover263

def basis449 : Fin 4 → U := ![40,49,53,69]
def fs449 : Fin 6 → H := ![15,4,1,13,10,14]
def ix449 : Fin 6 → Fin 2 := ![0,0,0,1,0,0]
def cb449 : Fin 2 → Fin 3 → U := ![basis182,basis263]
def children449 : Fin 2 → List (List U) := ![out182,out263]
def dd449 : H → ℕ := ![10,1,10,10,1,10,10,10,5,10,1,1,1,1,1,1,1,1,1,1,2,1,1,1]
def du449 : H → Fin 6 → ℕ := ![![3,0,0,1,0,1],![0,0,1,0,0,0],![1,0,0,1,0,1],![1,0,0,1,0,1],![0,1,0,0,0,0],![1,0,0,1,2,1],![1,0,0,1,0,1],![1,0,0,1,0,1],![2,0,0,0,0,2],![1,0,0,1,0,1],![0,0,0,0,1,0],![0,0,0,1,1,0],![0,0,0,0,0,0],![0,0,0,1,0,0],![0,0,0,0,0,1],![1,0,0,0,0,0],![0,0,0,0,0,0],![0,0,0,0,0,0],![0,0,0,0,0,0],![1,0,5,1,0,0],![3,0,0,1,0,3],![1,0,5,0,0,0],![0,0,0,0,0,0],![0,0,0,0,0,0]]
def kd449 : Fin 2 → Fin 4 → ℕ := ![![1,1,1,3],![1,1,4,1]]
def ka449 : Fin 2 → Fin 4 → ℤ := ![![0,0,0,4],![0,0,4,0]]
def ku449 : Fin 2 → Fin 4 → Fin 3 → ℤ := ![![![1,0,0],![0,1,0],![0,0,1],![3,0,-4]],![![1,0,0],![0,1,0],![3,0,-3],![0,0,1]]]
def out449 : List (List U) := output (71 : U) children449
theorem cover449 (w : X → ℝ) (hw : w ∈ space vertices basis449) (hv : good w) : Located chart out449 w := by
  apply W160IntegerNode.internal vertices rows basis449 (71 : U) fs449 ix449 cb449 children449 4 (![-3,0,4,3] : Fin 4 → ℤ) (by decide +kernel) (vertices_ok _) (by decide +kernel)
    dd449 du449 (by decide +kernel) kd449 ka449 ku449 (by decide +kernel) (by decide +kernel) _ w hw hv
  intro j
  fin_cases j
  · exact cover182
  · exact cover263

def basis450 : Fin 4 → U := ![11,15,20,63]
def fs450 : Fin 6 → H := ![0,5,19,18,13,10]
def ix450 : Fin 6 → Fin 2 := ![0,0,0,0,0,1]
def cb450 : Fin 2 → Fin 3 → U := ![basis183,basis265]
def children450 : Fin 2 → List (List U) := ![out183,out265]
def dd450 : H → ℕ := ![1,15,15,15,15,1,15,15,15,15,1,1,1,1,1,3,1,1,1,1,1,1,1,1]
def du450 : H → Fin 6 → ℕ := ![![1,0,0,0,0,0],![0,0,1,0,1,1],![5,0,0,2,2,1],![0,0,1,0,1,1],![0,0,1,0,1,4],![0,1,0,0,0,0],![0,0,1,0,1,1],![0,0,1,0,1,1],![15,0,1,0,1,4],![5,0,0,2,2,1],![0,0,0,0,0,1],![0,0,0,0,0,0],![0,0,0,0,1,1],![0,0,0,0,1,0],![0,0,0,0,0,0],![10,0,0,1,1,2],![0,0,0,0,0,0],![0,0,0,0,0,0],![0,0,0,1,0,0],![0,0,1,0,0,0],![5,0,0,0,0,0],![0,0,1,0,0,1],![0,0,0,0,0,0],![0,0,0,0,0,0]]
def kd450 : Fin 2 → Fin 4 → ℕ := ![![1,1,1,1],![1,1,2,1]]
def ka450 : Fin 2 → Fin 4 → ℤ := ![![1,1,0,0],![1,0,1,0]]
def ku450 : Fin 2 → Fin 4 → Fin 3 → ℤ := ![![![0,0,0],![-2,2,0],![1,0,0],![0,0,1]],![![0,0,0],![1,0,0],![-1,2,0],![0,0,1]]]
def out450 : List (List U) := output (11 : U) children450
theorem cover450 (w : X → ℝ) (hw : w ∈ space vertices basis450) (hv : good w) : Located chart out450 w := by
  apply W160IntegerNode.internal vertices rows basis450 (11 : U) fs450 ix450 cb450 children450 1 (![1,0,0,0] : Fin 4 → ℤ) (by decide +kernel) (vertices_ok _) (by decide +kernel)
    dd450 du450 (by decide +kernel) kd450 ka450 ku450 (by decide +kernel) (by decide +kernel) _ w hw hv
  intro j
  fin_cases j
  · exact cover183
  · exact cover265

def basis451 : Fin 4 → U := ![5,11,42,69]
def fs451 : Fin 5 → H := ![19,1,22,11,12]
def ix451 : Fin 5 → Fin 2 := ![0,0,0,0,1]
def cb451 : Fin 2 → Fin 3 → U := ![basis262,basis268]
def children451 : Fin 2 → List (List U) := ![out262,out268]
def dd451 : H → ℕ := ![5,1,15,5,5,15,5,15,5,5,1,1,1,1,1,1,1,1,1,1,1,1,1,1]
def du451 : H → Fin 5 → ℕ := ![![1,0,0,1,0],![0,1,0,0,0],![1,0,2,1,1],![0,5,0,1,0],![0,5,0,1,1],![1,0,2,4,1],![0,5,0,1,0],![1,0,2,1,1],![1,5,0,2,1],![0,5,0,1,0],![0,0,0,1,1],![0,0,0,1,0],![0,0,0,0,1],![0,0,0,0,0],![0,0,0,0,0],![0,10,0,2,0],![0,0,0,0,0],![0,0,0,0,0],![0,0,0,0,0],![1,0,0,0,0],![1,0,1,1,0],![0,15,0,2,0],![0,0,1,0,0],![0,0,0,0,0]]
def kd451 : Fin 2 → Fin 4 → ℕ := ![![1,1,1,1],![1,1,3,1]]
def ka451 : Fin 2 → Fin 4 → ℤ := ![![1,0,0,0],![1,1,2,0]]
def ku451 : Fin 2 → Fin 4 → Fin 3 → ℤ := ![![![0,0,0],![1,0,0],![0,1,0],![0,0,1]],![![0,0,0],![0,-1,1],![3,-2,0],![1,0,0]]]
def out451 : List (List U) := output (5 : U) children451
theorem cover451 (w : X → ℝ) (hw : w ∈ space vertices basis451) (hv : good w) : Located chart out451 w := by
  apply W160IntegerNode.internal vertices rows basis451 (5 : U) fs451 ix451 cb451 children451 1 (![1,0,0,0] : Fin 4 → ℤ) (by decide +kernel) (vertices_ok _) (by decide +kernel)
    dd451 du451 (by decide +kernel) kd451 ka451 ku451 (by decide +kernel) (by decide +kernel) _ w hw hv
  intro j
  fin_cases j
  · exact cover262
  · exact cover268

def basis452 : Fin 4 → U := ![5,11,72,73]
def fs452 : Fin 5 → H := ![19,1,22,18,10]
def ix452 : Fin 5 → Fin 1 := ![0,0,0,0,0]
def cb452 : Fin 1 → Fin 3 → U := ![basis266]
def children452 : Fin 1 → List (List U) := ![out266]
def dd452 : H → ℕ := ![5,1,15,1,5,15,1,15,5,5,1,1,1,1,1,1,1,1,1,1,1,1,1,1]
def du452 : H → Fin 5 → ℕ := ![![1,0,0,1,0],![0,1,0,0,0],![1,0,2,3,1],![0,1,0,0,0],![0,5,0,0,1],![1,0,2,3,1],![0,1,0,0,0],![1,0,2,0,1],![1,5,0,1,1],![0,5,0,1,0],![0,0,0,0,1],![0,0,0,0,0],![0,0,0,0,1],![0,0,0,0,0],![0,0,0,0,0],![0,10,0,1,0],![0,0,0,0,0],![0,0,0,0,0],![0,0,0,1,0],![1,0,0,0,0],![1,0,1,1,0],![0,15,0,0,0],![0,0,1,0,0],![0,0,0,0,0]]
def kd452 : Fin 1 → Fin 4 → ℕ := ![![1,1,1,1]]
def ka452 : Fin 1 → Fin 4 → ℤ := ![![0,0,1,0]]
def ku452 : Fin 1 → Fin 4 → Fin 3 → ℤ := ![![![1,0,0],![0,1,0],![0,0,0],![0,0,1]]]
def out452 : List (List U) := output (72 : U) children452
theorem cover452 (w : X → ℝ) (hw : w ∈ space vertices basis452) (hv : good w) : Located chart out452 w := by
  apply W160IntegerNode.internal vertices rows basis452 (72 : U) fs452 ix452 cb452 children452 1 (![0,0,1,0] : Fin 4 → ℤ) (by decide +kernel) (vertices_ok _) (by decide +kernel)
    dd452 du452 (by decide +kernel) kd452 ka452 ku452 (by decide +kernel) (by decide +kernel) _ w hw hv
  intro j
  fin_cases j
  · exact cover266

def basis453 : Fin 4 → U := ![15,16,24,63]
def fs453 : Fin 7 → H := ![0,5,15,21,22,18,12]
def ix453 : Fin 7 → Fin 3 := ![0,0,0,0,1,0,2]
def cb453 : Fin 3 → Fin 3 → U := ![basis249,basis265,basis269]
def children453 : Fin 3 → List (List U) := ![out249,out265,out269]
def dd453 : H → ℕ := ![1,15,15,15,15,1,15,15,15,10,1,1,1,1,1,1,1,1,1,1,1,1,1,1]
def du453 : H → Fin 7 → ℕ := ![![1,0,0,0,0,0,0],![0,0,0,1,0,0,1],![5,0,0,0,2,2,2],![0,0,0,1,0,0,1],![0,0,0,1,0,0,1],![0,1,0,0,0,0,0],![0,0,0,1,0,0,1],![0,0,0,1,3,0,1],![15,0,0,1,0,0,1],![0,0,1,0,0,1,1],![0,0,0,0,0,0,0],![0,0,0,0,0,0,0],![0,0,0,0,0,0,1],![0,0,0,0,0,0,1],![0,0,0,0,0,0,0],![0,0,1,0,0,0,0],![0,0,0,0,0,0,0],![0,0,0,0,0,0,0],![0,0,0,0,0,1,0],![0,0,0,1,1,0,0],![5,0,0,0,1,0,0],![0,0,0,1,0,0,0],![0,0,0,0,1,0,0],![0,0,0,0,0,0,0]]
def kd453 : Fin 3 → Fin 4 → ℕ := ![![1,1,4,2],![1,3,1,1],![2,6,2,4]]
def ka453 : Fin 3 → Fin 4 → ℤ := ![![0,0,4,4],![0,4,0,0],![2,6,2,2]]
def ku453 : Fin 3 → Fin 4 → Fin 3 → ℤ := ![![![1,0,0],![0,1,0],![3,-3,0],![0,-3,1]],![![1,0,0],![3,-4,0],![0,1,0],![0,0,1]],![![2,-1,-1],![2,1,-3],![1,-1,0],![0,-1,3]]]
def out453 : List (List U) := output (25 : U) children453
theorem cover453 (w : X → ℝ) (hw : w ∈ space vertices basis453) (hv : good w) : Located chart out453 w := by
  apply W160IntegerNode.internal vertices rows basis453 (25 : U) fs453 ix453 cb453 children453 4 (![-3,3,4,0] : Fin 4 → ℤ) (by decide +kernel) (vertices_ok _) (by decide +kernel)
    dd453 du453 (by decide +kernel) kd453 ka453 ku453 (by decide +kernel) (by decide +kernel) _ w hw hv
  intro j
  fin_cases j
  · exact cover249
  · exact cover265
  · exact cover269

def basis454 : Fin 4 → U := ![18,19,28,61]
def fs454 : Fin 5 → H := ![0,19,15,21,22]
def ix454 : Fin 5 → Fin 1 := ![0,0,0,0,0]
def cb454 : Fin 1 → Fin 3 → U := ![basis273]
def children454 : Fin 1 → List (List U) := ![out273]
def dd454 : H → ℕ := ![1,5,5,1,5,5,5,5,5,5,1,1,1,1,1,1,1,1,1,1,1,1,1,1]
def du454 : H → Fin 5 → ℕ := ![![1,0,0,0,0],![5,0,0,1,1],![0,0,1,0,1],![0,0,0,0,0],![0,0,1,1,2],![0,0,1,0,1],![5,0,0,1,1],![5,0,0,1,2],![0,0,1,1,1],![5,0,1,0,1],![0,0,1,1,2],![0,0,0,0,0],![0,0,1,1,2],![0,0,0,0,0],![0,0,0,0,0],![0,0,1,0,0],![10,0,0,1,2],![5,0,0,0,1],![5,0,1,0,1],![0,1,0,0,0],![0,0,0,0,0],![0,0,0,1,0],![0,0,0,0,1],![0,0,0,0,0]]
def kd454 : Fin 1 → Fin 4 → ℕ := ![![1,1,1,1]]
def ka454 : Fin 1 → Fin 4 → ℤ := ![![0,1,0,0]]
def ku454 : Fin 1 → Fin 4 → Fin 3 → ℤ := ![![![1,0,0],![0,0,0],![0,1,0],![0,0,1]]]
def out454 : List (List U) := output (19 : U) children454
theorem cover454 (w : X → ℝ) (hw : w ∈ space vertices basis454) (hv : good w) : Located chart out454 w := by
  apply W160IntegerNode.internal vertices rows basis454 (19 : U) fs454 ix454 cb454 children454 1 (![0,1,0,0] : Fin 4 → ℤ) (by decide +kernel) (vertices_ok _) (by decide +kernel)
    dd454 du454 (by decide +kernel) kd454 ka454 ku454 (by decide +kernel) (by decide +kernel) _ w hw hv
  intro j
  fin_cases j
  · exact cover273

def basis455 : Fin 4 → U := ![18,28,32,61]
def fs455 : Fin 5 → H := ![0,19,15,14,21]
def ix455 : Fin 5 → Fin 1 := ![0,0,0,0,0]
def cb455 : Fin 1 → Fin 3 → U := ![basis273]
def children455 : Fin 1 → List (List U) := ![out273]
def dd455 : H → ℕ := ![1,5,5,1,5,5,5,5,5,5,1,1,1,1,1,1,1,1,1,1,1,1,1,1]
def du455 : H → Fin 5 → ℕ := ![![1,0,0,0,0],![5,0,0,2,1],![0,0,1,1,0],![0,0,0,0,0],![0,0,1,1,1],![0,0,1,1,0],![5,0,0,1,1],![5,0,0,1,1],![0,0,1,1,1],![5,0,1,2,0],![0,0,1,1,1],![0,0,0,0,0],![0,0,1,1,1],![0,0,0,0,0],![0,0,0,1,0],![0,0,1,0,0],![10,0,0,2,1],![5,0,0,1,0],![5,0,1,2,0],![0,1,0,0,0],![0,0,0,0,0],![0,0,0,0,1],![0,0,0,0,0],![0,0,0,0,0]]
def kd455 : Fin 1 → Fin 4 → ℕ := ![![1,1,1,1]]
def ka455 : Fin 1 → Fin 4 → ℤ := ![![0,0,1,0]]
def ku455 : Fin 1 → Fin 4 → Fin 3 → ℤ := ![![![1,0,0],![0,1,0],![0,0,0],![0,0,1]]]
def out455 : List (List U) := output (32 : U) children455
theorem cover455 (w : X → ℝ) (hw : w ∈ space vertices basis455) (hv : good w) : Located chart out455 w := by
  apply W160IntegerNode.internal vertices rows basis455 (32 : U) fs455 ix455 cb455 children455 1 (![0,0,1,0] : Fin 4 → ℤ) (by decide +kernel) (vertices_ok _) (by decide +kernel)
    dd455 du455 (by decide +kernel) kd455 ka455 ku455 (by decide +kernel) (by decide +kernel) _ w hw hv
  intro j
  fin_cases j
  · exact cover273

def basis456 : Fin 4 → U := ![18,23,28,61]
def fs456 : Fin 5 → H := ![0,19,5,13,21]
def ix456 : Fin 5 → Fin 2 := ![0,0,0,0,1]
def cb456 : Fin 2 → Fin 3 → U := ![basis270,basis274]
def children456 : Fin 2 → List (List U) := ![out270,out274]
def dd456 : H → ℕ := ![1,5,5,1,5,1,5,5,5,5,1,1,1,1,1,1,1,1,1,1,1,1,1,1]
def du456 : H → Fin 5 → ℕ := ![![1,0,0,0,0],![5,0,0,1,1],![0,0,5,1,0],![0,0,0,0,0],![0,0,5,0,1],![0,0,1,0,0],![5,0,0,1,1],![5,0,0,1,1],![0,0,5,0,1],![5,0,5,1,0],![0,0,5,0,1],![0,0,0,0,0],![0,0,5,1,1],![0,0,0,1,0],![0,0,0,0,0],![0,0,5,0,0],![10,0,0,1,1],![5,0,0,0,0],![5,0,5,1,0],![0,1,0,0,0],![0,0,0,0,0],![0,0,0,0,1],![0,0,0,0,0],![0,0,0,0,0]]
def kd456 : Fin 2 → Fin 4 → ℕ := ![![1,2,1,2],![1,1,1,1]]
def ka456 : Fin 2 → Fin 4 → ℤ := ![![1,2,0,2],![1,0,2,0]]
def ku456 : Fin 2 → Fin 4 → Fin 3 → ℤ := ![![![0,0,0],![-1,1,0],![1,0,0],![-1,0,1]],![![0,0,0],![1,0,0],![-2,1,0],![0,0,1]]]
def out456 : List (List U) := output (18 : U) children456
theorem cover456 (w : X → ℝ) (hw : w ∈ space vertices basis456) (hv : good w) : Located chart out456 w := by
  apply W160IntegerNode.internal vertices rows basis456 (18 : U) fs456 ix456 cb456 children456 1 (![1,0,0,0] : Fin 4 → ℤ) (by decide +kernel) (vertices_ok _) (by decide +kernel)
    dd456 du456 (by decide +kernel) kd456 ka456 ku456 (by decide +kernel) (by decide +kernel) _ w hw hv
  intro j
  fin_cases j
  · exact cover270
  · exact cover274

def basis457 : Fin 4 → U := ![43,48,52,66]
def fs457 : Fin 5 → H := ![19,1,13,10,2]
def ix457 : Fin 5 → Fin 2 := ![0,0,0,0,1]
def cb457 : Fin 2 → Fin 3 → U := ![basis272,basis276]
def children457 : Fin 2 → List (List U) := ![out272,out276]
def dd457 : H → ℕ := ![5,1,1,5,5,5,5,5,5,5,1,1,1,1,1,1,1,1,1,1,1,1,1,1]
def du457 : H → Fin 5 → ℕ := ![![1,0,0,1,5],![0,1,0,0,0],![0,0,0,0,1],![0,0,1,1,5],![0,0,0,1,5],![0,0,0,1,5],![1,0,0,1,5],![1,0,0,1,5],![0,0,0,1,5],![1,0,0,2,20],![0,0,0,1,0],![0,0,1,1,0],![0,0,0,0,0],![0,0,1,0,0],![0,0,0,1,10],![0,0,0,0,0],![1,5,0,1,0],![1,0,0,2,15],![0,5,0,0,0],![1,0,0,0,0],![0,0,0,0,0],![0,0,0,0,0],![0,0,0,0,0],![0,0,0,0,0]]
def kd457 : Fin 2 → Fin 4 → ℕ := ![![1,1,2,1],![1,1,1,1]]
def ka457 : Fin 2 → Fin 4 → ℤ := ![![1,0,1,1],![1,1,0,0]]
def ku457 : Fin 2 → Fin 4 → Fin 3 → ℤ := ![![![0,0,0],![1,0,0],![-1,2,0],![-1,0,1]],![![0,0,0],![-2,2,0],![1,0,0],![0,0,1]]]
def out457 : List (List U) := output (43 : U) children457
theorem cover457 (w : X → ℝ) (hw : w ∈ space vertices basis457) (hv : good w) : Located chart out457 w := by
  apply W160IntegerNode.internal vertices rows basis457 (43 : U) fs457 ix457 cb457 children457 1 (![1,0,0,0] : Fin 4 → ℤ) (by decide +kernel) (vertices_ok _) (by decide +kernel)
    dd457 du457 (by decide +kernel) kd457 ka457 ku457 (by decide +kernel) (by decide +kernel) _ w hw hv
  intro j
  fin_cases j
  · exact cover272
  · exact cover276

def basis458 : Fin 4 → U := ![50,52,60,64]
def fs458 : Fin 5 → H := ![19,1,13,20,4]
def ix458 : Fin 5 → Fin 2 := ![0,0,0,0,1]
def cb458 : Fin 2 → Fin 3 → U := ![basis276,basis277]
def children458 : Fin 2 → List (List U) := ![out276,out277]
def dd458 : H → ℕ := ![5,1,1,5,1,5,5,5,5,5,1,1,1,1,1,1,1,1,1,1,1,1,1,1]
def du458 : H → Fin 5 → ℕ := ![![1,0,0,0,5],![0,1,0,0,0],![0,0,0,0,0],![0,0,1,0,5],![0,0,0,0,1],![0,0,0,1,5],![1,0,0,0,5],![1,0,0,0,5],![0,0,0,1,5],![0,5,1,0,5],![0,0,0,1,5],![0,0,1,1,5],![0,0,0,0,0],![0,0,1,0,0],![0,0,0,0,5],![0,0,0,0,0],![1,5,0,0,5],![0,5,1,0,5],![0,5,0,0,0],![1,0,0,0,0],![0,0,0,1,0],![0,0,0,0,0],![0,0,0,0,0],![0,0,0,0,0]]
def kd458 : Fin 2 → Fin 4 → ℕ := ![![1,1,1,1],![1,2,2,1]]
def ka458 : Fin 2 → Fin 4 → ℤ := ![![1,0,0,2],![1,2,2,0]]
def ku458 : Fin 2 → Fin 4 → Fin 3 → ℤ := ![![![0,0,0],![1,0,0],![0,1,0],![-2,0,1]],![![0,0,0],![-1,1,0],![-1,0,1],![1,0,0]]]
def out458 : List (List U) := output (50 : U) children458
theorem cover458 (w : X → ℝ) (hw : w ∈ space vertices basis458) (hv : good w) : Located chart out458 w := by
  apply W160IntegerNode.internal vertices rows basis458 (50 : U) fs458 ix458 cb458 children458 1 (![1,0,0,0] : Fin 4 → ℤ) (by decide +kernel) (vertices_ok _) (by decide +kernel)
    dd458 du458 (by decide +kernel) kd458 ka458 ku458 (by decide +kernel) (by decide +kernel) _ w hw hv
  intro j
  fin_cases j
  · exact cover276
  · exact cover277

def basis459 : Fin 4 → U := ![9,19,35,68]
def fs459 : Fin 5 → H := ![0,19,3,13,5]
def ix459 : Fin 5 → Fin 1 := ![0,0,0,0,0]
def cb459 : Fin 1 → Fin 3 → U := ![basis278]
def children459 : Fin 1 → List (List U) := ![out278]
def dd459 : H → ℕ := ![1,5,5,1,1,1,5,5,1,5,1,1,1,1,1,1,1,1,1,1,1,1,1,1]
def du459 : H → Fin 5 → ℕ := ![![1,0,0,0,0],![0,1,0,0,5],![0,0,0,1,5],![0,0,1,0,0],![0,0,1,0,2],![0,0,0,0,1],![0,1,0,0,5],![5,0,0,1,10],![0,0,0,0,1],![5,0,0,1,5],![0,0,0,0,10],![0,0,0,0,0],![0,0,0,1,10],![0,0,0,1,0],![0,0,0,0,0],![0,0,0,0,0],![5,1,0,0,10],![5,0,5,0,5],![0,1,0,0,5],![0,1,0,0,0],![0,0,0,0,0],![0,0,0,0,0],![0,0,5,0,5],![0,0,0,0,0]]
def kd459 : Fin 1 → Fin 4 → ℕ := ![![1,1,1,1]]
def ka459 : Fin 1 → Fin 4 → ℤ := ![![0,1,0,0]]
def ku459 : Fin 1 → Fin 4 → Fin 3 → ℤ := ![![![1,0,0],![0,0,0],![0,1,0],![0,0,1]]]
def out459 : List (List U) := output (19 : U) children459
theorem cover459 (w : X → ℝ) (hw : w ∈ space vertices basis459) (hv : good w) : Located chart out459 w := by
  apply W160IntegerNode.internal vertices rows basis459 (19 : U) fs459 ix459 cb459 children459 1 (![0,1,0,0] : Fin 4 → ℤ) (by decide +kernel) (vertices_ok _) (by decide +kernel)
    dd459 du459 (by decide +kernel) kd459 ka459 ku459 (by decide +kernel) (by decide +kernel) _ w hw hv
  intro j
  fin_cases j
  · exact cover278

def basis460 : Fin 4 → U := ![7,35,66,73]
def fs460 : Fin 5 → H := ![17,1,5,3,12]
def ix460 : Fin 5 → Fin 1 := ![0,0,0,0,0]
def cb460 : Fin 1 → Fin 3 → U := ![basis275]
def children460 : Fin 1 → List (List U) := ![out275]
def dd460 : H → ℕ := ![5,1,5,1,1,1,5,5,1,5,1,1,1,1,1,1,1,1,1,1,1,1,1,1]
def du460 : H → Fin 5 → ℕ := ![![1,0,5,0,0],![0,1,0,0,0],![0,0,5,0,1],![0,0,0,1,0],![0,0,0,0,0],![0,0,1,0,0],![1,0,0,0,1],![1,0,5,0,1],![0,0,1,0,0],![1,0,0,0,1],![0,0,0,0,0],![0,0,0,5,0],![0,0,0,0,1],![0,0,0,5,1],![0,0,0,0,0],![0,0,0,0,0],![1,5,0,0,0],![1,0,0,0,0],![0,5,0,0,0],![1,0,5,0,1],![0,0,10,0,0],![0,0,0,0,0],![0,0,5,0,0],![0,0,0,0,0]]
def kd460 : Fin 1 → Fin 4 → ℕ := ![![1,1,1,1]]
def ka460 : Fin 1 → Fin 4 → ℤ := ![![0,0,0,1]]
def ku460 : Fin 1 → Fin 4 → Fin 3 → ℤ := ![![![1,0,0],![0,1,0],![0,0,1],![0,0,0]]]
def out460 : List (List U) := output (73 : U) children460
theorem cover460 (w : X → ℝ) (hw : w ∈ space vertices basis460) (hv : good w) : Located chart out460 w := by
  apply W160IntegerNode.internal vertices rows basis460 (73 : U) fs460 ix460 cb460 children460 1 (![0,0,0,1] : Fin 4 → ℤ) (by decide +kernel) (vertices_ok _) (by decide +kernel)
    dd460 du460 (by decide +kernel) kd460 ka460 ku460 (by decide +kernel) (by decide +kernel) _ w hw hv
  intro j
  fin_cases j
  · exact cover275

def basis461 : Fin 4 → U := ![9,16,35,68]
def fs461 : Fin 7 → H := ![0,16,17,1,5,3,12]
def ix461 : Fin 7 → Fin 2 := ![0,0,0,0,1,0,0]
def cb461 : Fin 2 → Fin 3 → U := ![basis142,basis278]
def children461 : Fin 2 → List (List U) := ![out142,out278]
def dd461 : H → ℕ := ![1,1,5,1,1,1,1,5,1,10,1,1,1,1,1,1,1,1,1,1,1,1,1,1]
def du461 : H → Fin 7 → ℕ := ![![1,0,0,0,0,0,0],![0,0,0,1,0,0,0],![0,0,0,0,5,0,1],![0,0,0,0,0,1,0],![0,0,0,0,0,1,0],![0,0,0,0,1,0,0],![0,0,0,1,0,0,0],![5,0,0,0,0,0,1],![0,0,0,0,1,0,0],![0,1,0,0,0,5,1],![0,0,0,0,0,0,0],![0,0,0,0,0,0,0],![0,0,0,0,0,0,1],![0,0,0,0,0,0,1],![0,0,0,0,0,0,0],![0,0,0,0,0,0,0],![0,1,0,0,0,0,0],![0,0,1,0,0,0,0],![0,0,0,5,0,0,0],![0,0,0,5,5,0,0],![0,0,0,0,10,0,0],![0,0,0,0,0,0,0],![0,0,0,0,5,5,0],![0,0,0,0,0,0,0]]
def kd461 : Fin 2 → Fin 4 → ℕ := ![![1,1,1,1],![1,3,1,1]]
def ka461 : Fin 2 → Fin 4 → ℤ := ![![0,0,0,1],![0,1,0,0]]
def ku461 : Fin 2 → Fin 4 → Fin 3 → ℤ := ![![![1,0,0],![0,1,0],![0,0,1],![2,-3,1]],![![1,0,0],![2,1,-1],![0,1,0],![0,0,1]]]
def out461 : List (List U) := output (73 : U) children461
theorem cover461 (w : X → ℝ) (hw : w ∈ space vertices basis461) (hv : good w) : Located chart out461 w := by
  apply W160IntegerNode.internal vertices rows basis461 (73 : U) fs461 ix461 cb461 children461 1 (![-2,3,-1,1] : Fin 4 → ℤ) (by decide +kernel) (vertices_ok _) (by decide +kernel)
    dd461 du461 (by decide +kernel) kd461 ka461 ku461 (by decide +kernel) (by decide +kernel) _ w hw hv
  intro j
  fin_cases j
  · exact cover142
  · exact cover278

def basis462 : Fin 4 → U := ![66,68,73,76]
def out462 : List (List U) := [List.ofFn basis462]
theorem cover462 (w : X → ℝ) (hw : w ∈ space vertices basis462) (hv : good w) : Located chart out462 w :=
  terminal vertices rows basis462 (![11,4,2,1] : Fin 4 → H) (by decide +kernel) w hw hv

def basis463 : Fin 4 → U := ![15,34,35,48]
def fs463 : Fin 5 → H := ![0,19,15,14,12]
def ix463 : Fin 5 → Fin 2 := ![0,0,0,0,1]
def cb463 : Fin 2 → Fin 3 → U := ![basis271,basis281]
def children463 : Fin 2 → List (List U) := ![out271,out281]
def dd463 : H → ℕ := ![1,15,10,10,10,10,15,15,10,10,1,1,1,1,1,1,1,1,1,1,1,1,1,1]
def du463 : H → Fin 5 → ℕ := ![![1,0,0,0,0],![5,2,0,4,1],![0,0,1,1,2],![0,0,1,1,0],![0,0,1,1,0],![0,0,1,1,0],![5,2,0,1,1],![5,2,0,1,1],![0,0,1,1,0],![10,0,1,3,2],![0,0,0,0,0],![0,0,0,0,0],![0,0,0,0,1],![0,0,0,0,1],![0,0,0,1,0],![0,0,1,0,0],![5,1,0,1,0],![5,0,0,1,0],![5,0,0,1,1],![0,1,0,0,0],![0,0,0,0,0],![0,0,0,0,0],![0,0,0,0,0],![0,0,0,0,0]]
def kd463 : Fin 2 → Fin 4 → ℕ := ![![1,1,1,1],![1,3,1,1]]
def ka463 : Fin 2 → Fin 4 → ℤ := ![![1,0,0,0],![1,1,1,0]]
def ku463 : Fin 2 → Fin 4 → Fin 3 → ℤ := ![![![0,0,0],![1,0,0],![0,1,0],![0,0,1]],![![0,0,0],![3,-1,0],![0,-1,1],![1,0,0]]]
def out463 : List (List U) := output (15 : U) children463
theorem cover463 (w : X → ℝ) (hw : w ∈ space vertices basis463) (hv : good w) : Located chart out463 w := by
  apply W160IntegerNode.internal vertices rows basis463 (15 : U) fs463 ix463 cb463 children463 1 (![1,0,0,0] : Fin 4 → ℤ) (by decide +kernel) (vertices_ok _) (by decide +kernel)
    dd463 du463 (by decide +kernel) kd463 ka463 ku463 (by decide +kernel) (by decide +kernel) _ w hw hv
  intro j
  fin_cases j
  · exact cover271
  · exact cover281

def basis464 : Fin 4 → U := ![37,48,74,76]
def out464 : List (List U) := [List.ofFn basis464]
theorem cover464 (w : X → ℝ) (hw : w ∈ space vertices basis464) (hv : good w) : Located chart out464 w :=
  terminal vertices rows basis464 (![23,14,15,19] : Fin 4 → H) (by decide +kernel) w hw hv

def basis465 : Fin 4 → U := ![15,23,35,61]
def fs465 : Fin 5 → H := ![0,19,3,10,13]
def ix465 : Fin 5 → Fin 2 := ![0,0,0,0,1]
def cb465 : Fin 2 → Fin 3 → U := ![basis274,basis282]
def children465 : Fin 2 → List (List U) := ![out274,out282]
def dd465 : H → ℕ := ![1,15,5,1,5,5,15,15,5,5,1,1,1,1,1,1,1,1,1,1,1,1,1,1]
def du465 : H → Fin 5 → ℕ := ![![1,0,0,0,0],![5,2,0,2,1],![0,0,5,1,1],![0,0,1,0,0],![0,0,5,1,0],![0,0,5,1,0],![5,2,0,2,1],![5,2,0,2,1],![0,0,5,1,0],![5,0,5,1,1],![0,0,0,1,0],![0,0,0,0,0],![0,0,0,1,1],![0,0,0,0,1],![0,0,0,0,0],![0,0,10,1,0],![5,1,0,1,0],![5,0,0,0,0],![5,0,0,1,1],![0,1,0,0,0],![0,0,0,0,0],![0,0,0,0,0],![0,0,0,0,0],![0,0,0,0,0]]
def kd465 : Fin 2 → Fin 4 → ℕ := ![![1,1,1,1],![1,2,1,1]]
def ka465 : Fin 2 → Fin 4 → ℤ := ![![1,0,0,0],![1,1,1,0]]
def ku465 : Fin 2 → Fin 4 → Fin 3 → ℤ := ![![![0,0,0],![1,0,0],![0,1,0],![0,0,1]],![![0,0,0],![2,-1,0],![0,-1,1],![1,0,0]]]
def out465 : List (List U) := output (15 : U) children465
theorem cover465 (w : X → ℝ) (hw : w ∈ space vertices basis465) (hv : good w) : Located chart out465 w := by
  apply W160IntegerNode.internal vertices rows basis465 (15 : U) fs465 ix465 cb465 children465 1 (![1,0,0,0] : Fin 4 → ℤ) (by decide +kernel) (vertices_ok _) (by decide +kernel)
    dd465 du465 (by decide +kernel) kd465 ka465 ku465 (by decide +kernel) (by decide +kernel) _ w hw hv
  intro j
  fin_cases j
  · exact cover274
  · exact cover282

end W160ConcreteFan
