import FaceLayer3
set_option maxRecDepth 100000
set_option maxHeartbeats 12000000

namespace W160ConcreteFan
open scoped BigOperators
open W160ClosedMesh W160FaceFan W160MeshNodes W160SpanBasis W160SpanIntegers W160IntegerNode
def basis509 : Fin 5 → U := ![2,3,5,6,7]
def out509 : List (List U) := [List.ofFn basis509]
theorem cover509 (w : X → ℝ) (hw : w ∈ space vertices basis509) (hv : good w) : Located chart out509 w :=
  terminal vertices rows basis509 (![14,21,22,18,19] : Fin 5 → H) (by decide +kernel) w hw hv

def basis510 : Fin 5 → U := ![2,3,4,5,6]
def fs510 : Fin 6 → H := ![22,17,18,20,14,21]
def ix510 : Fin 6 → Fin 1 := ![0,0,0,0,0,0]
def cb510 : Fin 1 → Fin 4 → U := ![basis309]
def children510 : Fin 1 → List (List U) := ![out309]
def dd510 : H → ℕ := ![1,1,5,5,5,5,5,5,5,5,1,1,1,1,1,1,1,1,1,1,1,1,1,1]
def du510 : H → Fin 6 → ℕ := ![![0,0,0,0,0,0],![0,0,0,0,0,0],![1,0,2,0,1,1],![0,1,1,0,1,1],![1,0,1,0,1,2],![0,0,1,1,1,1],![0,0,1,0,1,1],![1,0,1,0,1,1],![0,0,1,1,1,2],![0,1,2,0,1,1],![0,0,1,1,1,2],![0,0,1,0,2,1],![1,0,2,0,1,2],![0,1,2,0,1,1],![0,0,0,0,1,0],![0,0,1,0,0,1],![0,0,0,0,0,0],![0,1,0,0,0,0],![0,0,1,0,0,0],![0,0,0,0,0,0],![0,0,0,1,0,0],![0,0,0,0,0,1],![1,0,0,0,0,0],![0,0,0,0,0,0]]
def kd510 : Fin 1 → Fin 5 → ℕ := ![![1,1,1,1,1]]
def ka510 : Fin 1 → Fin 5 → ℤ := ![![0,1,0,0,0]]
def ku510 : Fin 1 → Fin 5 → Fin 4 → ℤ := ![![![1,0,0,0],![0,0,0,0],![0,1,0,0],![0,0,1,0],![0,0,0,1]]]
def out510 : List (List U) := output (3 : U) children510
theorem cover510 (w : X → ℝ) (hw : w ∈ space vertices basis510) (hv : good w) : Located chart out510 w := by
  apply W160IntegerNode.internal vertices rows basis510 (3 : U) fs510 ix510 cb510 children510 1 (![0,1,0,0,0] : Fin 5 → ℤ) (by decide +kernel) (vertices_ok _) (by decide +kernel)
    dd510 du510 (by decide +kernel) kd510 ka510 ku510 (by decide +kernel) (by decide +kernel) _ w hw hv
  intro j
  fin_cases j
  · exact cover309

def basis511 : Fin 5 → U := ![0,5,6,7,9]
def out511 : List (List U) := [List.ofFn basis511]
theorem cover511 (w : X → ℝ) (hw : w ∈ space vertices basis511) (hv : good w) : Located chart out511 w :=
  terminal vertices rows basis511 (![16,20,15,19,17] : Fin 5 → H) (by decide +kernel) w hw hv

def basis512 : Fin 5 → U := ![3,5,6,7,9]
def out512 : List (List U) := [List.ofFn basis512]
theorem cover512 (w : X → ℝ) (hw : w ∈ space vertices basis512) (hv : good w) : Located chart out512 w :=
  terminal vertices rows basis512 (![21,20,18,19,17] : Fin 5 → H) (by decide +kernel) w hw hv

def basis513 : Fin 5 → U := ![2,4,5,6,7]
def fs513 : Fin 6 → H := ![22,17,19,15,20,14]
def ix513 : Fin 6 → Fin 1 := ![0,0,0,0,0,0]
def cb513 : Fin 1 → Fin 4 → U := ![basis310]
def children513 : Fin 1 → List (List U) := ![out310]
def dd513 : H → ℕ := ![1,1,5,5,5,5,5,5,5,5,1,1,1,1,1,1,1,1,1,1,1,1,1,1]
def du513 : H → Fin 6 → ℕ := ![![0,0,0,0,0,0],![0,0,0,0,0,0],![1,0,1,2,0,1],![0,1,1,1,0,1],![1,0,0,1,0,1],![0,0,0,1,1,1],![0,0,1,1,0,1],![1,0,1,1,0,1],![0,0,0,1,1,1],![0,1,1,2,0,1],![0,0,0,1,1,1],![0,0,1,1,0,2],![1,0,1,2,0,1],![0,1,2,2,0,1],![0,0,0,0,0,1],![0,0,0,1,0,0],![0,0,0,0,0,0],![0,1,0,0,0,0],![0,0,0,1,0,0],![0,0,1,0,0,0],![0,0,0,0,1,0],![0,0,0,0,0,0],![1,0,0,0,0,0],![0,0,0,0,0,0]]
def kd513 : Fin 1 → Fin 5 → ℕ := ![![1,1,1,1,1]]
def ka513 : Fin 1 → Fin 5 → ℤ := ![![0,0,0,1,0]]
def ku513 : Fin 1 → Fin 5 → Fin 4 → ℤ := ![![![1,0,0,0],![0,1,0,0],![0,0,1,0],![0,0,0,0],![0,0,0,1]]]
def out513 : List (List U) := output (6 : U) children513
theorem cover513 (w : X → ℝ) (hw : w ∈ space vertices basis513) (hv : good w) : Located chart out513 w := by
  apply W160IntegerNode.internal vertices rows basis513 (6 : U) fs513 ix513 cb513 children513 1 (![0,0,0,1,0] : Fin 5 → ℤ) (by decide +kernel) (vertices_ok _) (by decide +kernel)
    dd513 du513 (by decide +kernel) kd513 ka513 ku513 (by decide +kernel) (by decide +kernel) _ w hw hv
  intro j
  fin_cases j
  · exact cover310

def basis514 : Fin 5 → U := ![1,3,6,7,11]
def fs514 : Fin 11 → H := ![1,21,23,19,15,18,13,5,7,10,11]
def ix514 : Fin 11 → Fin 4 := ![0,0,0,0,0,0,1,0,2,0,3]
def cb514 : Fin 4 → Fin 4 → U := ![basis311,basis314,basis315,basis316]
def children514 : Fin 4 → List (List U) := ![out311,out314,out315,out316]
def dd514 : H → ℕ := ![1,1,10,5,5,1,5,1,5,10,1,1,1,1,1,1,1,1,1,1,1,1,1,1]
def du514 : H → Fin 11 → ℕ := ![![0,0,0,0,0,0,0,0,0,0,0],![1,0,0,0,0,0,0,0,0,0,0],![0,0,0,0,1,1,1,0,0,0,0],![5,0,0,0,0,0,0,0,0,0,1],![5,0,0,0,0,0,0,0,0,1,0],![0,0,0,0,0,0,0,1,0,0,0],![5,0,0,0,0,0,0,0,0,0,1],![0,0,0,0,0,0,0,0,1,0,0],![5,0,0,0,0,0,0,0,0,1,0],![0,0,0,0,1,1,1,0,0,0,0],![0,0,0,0,0,0,0,0,0,1,0],![0,0,0,0,0,0,0,0,0,0,1],![0,0,0,0,1,0,0,0,5,0,0],![0,0,0,0,0,0,1,0,0,0,0],![0,0,0,0,0,0,0,0,0,0,0],![0,0,0,0,1,0,0,0,0,0,0],![0,0,0,0,0,0,0,0,0,0,0],![0,0,0,0,0,0,0,0,0,0,0],![0,0,0,0,0,1,0,0,0,0,0],![0,0,0,1,0,0,0,0,0,0,0],![0,0,0,0,0,0,0,0,0,0,0],![0,1,0,0,0,0,0,0,0,0,0],![0,0,0,0,0,0,0,0,0,0,0],![0,0,1,0,0,0,0,0,0,0,0]]
def kd514 : Fin 4 → Fin 5 → ℕ := ![![1,1,1,1,1],![1,4,2,1,1],![1,2,2,1,3],![1,2,2,1,1]]
def ka514 : Fin 4 → Fin 5 → ℤ := ![![0,0,0,1,0],![0,1,1,1,0],![0,1,1,1,1],![1,1,1,1,0]]
def ku514 : Fin 4 → Fin 5 → Fin 4 → ℤ := ![![![1,0,0,0],![0,1,0,0],![0,0,1,0],![0,0,0,0],![0,0,0,1]],![![1,0,0,0],![1,3,0,-1],![0,0,2,-1],![0,0,0,0],![0,1,0,0]],![![1,0,0,0],![1,-1,2,-1],![0,0,2,-1],![0,0,0,0],![1,-2,4,-1]],![![1,-1,-2,2],![3,0,-2,0],![2,1,-2,0],![0,0,0,0],![1,0,0,0]]]
def out514 : List (List U) := output (7 : U) children514
theorem cover514 (w : X → ℝ) (hw : w ∈ space vertices basis514) (hv : good w) : Located chart out514 w := by
  apply W160IntegerNode.internal vertices rows basis514 (7 : U) fs514 ix514 cb514 children514 1 (![0,0,0,1,0] : Fin 5 → ℤ) (by decide +kernel) (vertices_ok _) (by decide +kernel)
    dd514 du514 (by decide +kernel) kd514 ka514 ku514 (by decide +kernel) (by decide +kernel) _ w hw hv
  intro j
  fin_cases j
  · exact cover311
  · exact cover314
  · exact cover315
  · exact cover316

def basis515 : Fin 5 → U := ![7,9,15,16,35]
def out515 : List (List U) := [List.ofFn basis515]
theorem cover515 (w : X → ℝ) (hw : w ∈ space vertices basis515) (hv : good w) : Located chart out515 w :=
  terminal vertices rows basis515 (![11,17,15,20,16] : Fin 5 → H) (by decide +kernel) w hw hv

def basis516 : Fin 5 → U := ![0,6,7,9,15]
def fs516 : Fin 8 → H := ![1,16,19,10,15,17,3,11]
def ix516 : Fin 8 → Fin 2 := ![0,0,0,0,0,0,1,0]
def cb516 : Fin 2 → Fin 4 → U := ![basis317,basis318]
def children516 : Fin 2 → List (List U) := ![out317,out318]
def dd516 : H → ℕ := ![1,1,5,1,10,10,5,5,10,5,1,1,2,1,1,1,1,1,1,1,1,1,1,1]
def du516 : H → Fin 8 → ℕ := ![![0,0,0,0,0,0,0,0],![1,0,0,0,0,0,0,0],![5,0,0,0,1,0,5,0],![0,0,0,0,0,0,1,0],![0,0,0,1,1,2,0,0],![0,0,0,1,1,0,0,0],![5,0,0,0,0,0,0,1],![5,0,0,0,0,1,0,1],![0,0,0,1,1,0,0,0],![5,0,0,0,1,0,5,0],![0,0,0,1,0,0,0,0],![0,0,0,0,0,0,0,1],![10,0,0,1,1,0,10,0],![0,0,1,0,1,0,5,0],![0,0,0,0,0,0,0,0],![0,0,0,0,1,0,0,0],![0,1,0,0,0,0,0,0],![0,0,0,0,0,1,0,0],![5,0,0,0,1,0,0,0],![0,0,1,0,0,0,0,0],![0,0,0,0,0,0,0,0],![0,0,0,0,0,0,0,0],![0,0,0,0,0,1,0,0],![0,0,0,0,0,0,0,0]]
def kd516 : Fin 2 → Fin 5 → ℕ := ![![1,1,1,1,1],![1,2,1,1,3]]
def ka516 : Fin 2 → Fin 5 → ℤ := ![![0,0,0,1,0],![0,1,1,1,1]]
def ku516 : Fin 2 → Fin 5 → Fin 4 → ℤ := ![![![1,0,0,0],![0,1,0,0],![0,0,1,0],![0,0,0,0],![0,0,0,1]],![![1,0,0,0],![1,-2,2,0],![1,-2,0,1],![0,0,0,0],![0,-2,4,0]]]
def out516 : List (List U) := output (9 : U) children516
theorem cover516 (w : X → ℝ) (hw : w ∈ space vertices basis516) (hv : good w) : Located chart out516 w := by
  apply W160IntegerNode.internal vertices rows basis516 (9 : U) fs516 ix516 cb516 children516 1 (![0,0,0,1,0] : Fin 5 → ℤ) (by decide +kernel) (vertices_ok _) (by decide +kernel)
    dd516 du516 (by decide +kernel) kd516 ka516 ku516 (by decide +kernel) (by decide +kernel) _ w hw hv
  intro j
  fin_cases j
  · exact cover317
  · exact cover318

def basis517 : Fin 5 → U := ![7,20,24,28,30]
def fs517 : Fin 6 → H := ![16,18,23,10,15,11]
def ix517 : Fin 6 → Fin 1 := ![0,0,0,0,0,0]
def cb517 : Fin 1 → Fin 4 → U := ![basis322]
def children517 : Fin 1 → List (List U) := ![out322]
def dd517 : H → ℕ := ![1,5,5,5,5,1,5,5,5,5,1,1,1,1,1,1,1,1,1,1,1,1,1,1]
def du517 : H → Fin 6 → ℕ := ![![0,0,0,0,0,0],![1,0,1,0,1,0],![0,1,0,0,1,1],![0,0,1,0,1,1],![0,0,1,1,1,0],![0,0,0,0,0,0],![1,0,1,0,1,1],![1,0,0,0,1,1],![0,0,1,1,1,0],![0,1,0,0,1,1],![0,0,0,1,0,0],![0,0,0,0,0,1],![1,0,0,0,2,1],![0,1,0,0,1,2],![0,0,0,0,0,0],![0,0,0,0,1,0],![1,0,0,0,0,0],![0,0,0,0,0,0],![0,1,0,0,0,0],![1,0,1,0,1,1],![0,0,0,0,0,0],![0,0,2,1,1,0],![0,0,0,0,0,0],![0,0,1,0,0,0]]
def kd517 : Fin 1 → Fin 5 → ℕ := ![![1,1,1,1,1]]
def ka517 : Fin 1 → Fin 5 → ℤ := ![![1,0,0,0,0]]
def ku517 : Fin 1 → Fin 5 → Fin 4 → ℤ := ![![![0,0,0,0],![1,0,0,0],![0,1,0,0],![0,0,1,0],![0,0,0,1]]]
def out517 : List (List U) := output (7 : U) children517
theorem cover517 (w : X → ℝ) (hw : w ∈ space vertices basis517) (hv : good w) : Located chart out517 w := by
  apply W160IntegerNode.internal vertices rows basis517 (7 : U) fs517 ix517 cb517 children517 1 (![1,0,0,0,0] : Fin 5 → ℤ) (by decide +kernel) (vertices_ok _) (by decide +kernel)
    dd517 du517 (by decide +kernel) kd517 ka517 ku517 (by decide +kernel) (by decide +kernel) _ w hw hv
  intro j
  fin_cases j
  · exact cover322

def basis518 : Fin 5 → U := ![7,25,28,30,35]
def out518 : List (List U) := [List.ofFn basis518]
theorem cover518 (w : X → ℝ) (hw : w ∈ space vertices basis518) (hv : good w) : Located chart out518 w :=
  terminal vertices rows basis518 (![11,20,10,23,18] : Fin 5 → H) (by decide +kernel) w hw hv

def basis519 : Fin 5 → U := ![20,24,25,28,30]
def fs519 : Fin 6 → H := ![16,18,23,10,20,15]
def ix519 : Fin 6 → Fin 1 := ![0,0,0,0,0,0]
def cb519 : Fin 1 → Fin 4 → U := ![basis322]
def children519 : Fin 1 → List (List U) := ![out322]
def dd519 : H → ℕ := ![1,5,5,5,5,1,5,5,5,5,1,1,1,1,1,1,1,1,1,1,1,1,1,1]
def du519 : H → Fin 6 → ℕ := ![![0,0,0,0,0,0],![1,0,1,0,1,1],![0,1,0,0,2,1],![0,0,1,0,1,1],![0,0,1,1,1,1],![0,0,0,0,0,0],![1,0,1,0,1,1],![1,0,0,0,2,1],![0,0,1,1,1,1],![0,1,0,0,1,1],![0,0,0,1,0,0],![0,0,0,0,0,0],![1,0,0,0,2,2],![0,1,0,0,2,1],![0,0,0,0,0,0],![0,0,0,0,0,1],![1,0,0,0,0,0],![0,0,0,0,0,0],![0,1,0,0,0,0],![1,0,1,0,2,1],![0,0,0,0,1,0],![0,0,2,1,1,1],![0,0,0,0,1,0],![0,0,1,0,0,0]]
def kd519 : Fin 1 → Fin 5 → ℕ := ![![1,1,1,1,1]]
def ka519 : Fin 1 → Fin 5 → ℤ := ![![0,0,1,0,0]]
def ku519 : Fin 1 → Fin 5 → Fin 4 → ℤ := ![![![1,0,0,0],![0,1,0,0],![0,0,0,0],![0,0,1,0],![0,0,0,1]]]
def out519 : List (List U) := output (25 : U) children519
theorem cover519 (w : X → ℝ) (hw : w ∈ space vertices basis519) (hv : good w) : Located chart out519 w := by
  apply W160IntegerNode.internal vertices rows basis519 (25 : U) fs519 ix519 cb519 children519 1 (![0,0,1,0,0] : Fin 5 → ℤ) (by decide +kernel) (vertices_ok _) (by decide +kernel)
    dd519 du519 (by decide +kernel) kd519 ka519 ku519 (by decide +kernel) (by decide +kernel) _ w hw hv
  intro j
  fin_cases j
  · exact cover322

def basis520 : Fin 5 → U := ![8,15,17,26,37]
def fs520 : Fin 6 → H := ![16,21,20,15,7,11]
def ix520 : Fin 6 → Fin 1 := ![0,0,0,0,0,0]
def cb520 : Fin 1 → Fin 4 → U := ![basis327]
def children520 : Fin 1 → List (List U) := ![out327]
def dd520 : H → ℕ := ![1,5,5,5,5,5,5,1,5,5,1,1,1,1,1,1,1,1,1,1,1,1,1,1]
def du520 : H → Fin 6 → ℕ := ![![0,0,0,0,0,0],![1,1,0,0,5,0],![1,2,0,0,20,1],![0,1,0,0,5,1],![0,1,0,0,5,0],![1,1,1,0,5,1],![1,1,0,0,5,1],![0,0,0,0,1,0],![0,1,0,0,5,0],![1,1,0,1,10,1],![0,0,0,0,0,0],![0,0,0,0,0,1],![0,0,0,1,5,0],![0,0,0,1,5,1],![0,0,0,0,0,0],![0,0,0,1,0,0],![1,0,0,0,0,0],![0,0,0,0,0,0],![2,2,0,0,15,1],![0,0,0,0,0,0],![0,0,1,0,0,0],![0,1,0,0,0,0],![0,0,1,0,0,0],![1,1,1,0,0,1]]
def kd520 : Fin 1 → Fin 5 → ℕ := ![![1,1,1,1,1]]
def ka520 : Fin 1 → Fin 5 → ℤ := ![![1,0,0,0,0]]
def ku520 : Fin 1 → Fin 5 → Fin 4 → ℤ := ![![![0,0,0,0],![1,0,0,0],![0,1,0,0],![0,0,1,0],![0,0,0,1]]]
def out520 : List (List U) := output (8 : U) children520
theorem cover520 (w : X → ℝ) (hw : w ∈ space vertices basis520) (hv : good w) : Located chart out520 w := by
  apply W160IntegerNode.internal vertices rows basis520 (8 : U) fs520 ix520 cb520 children520 1 (![1,0,0,0,0] : Fin 5 → ℤ) (by decide +kernel) (vertices_ok _) (by decide +kernel)
    dd520 du520 (by decide +kernel) kd520 ka520 ku520 (by decide +kernel) (by decide +kernel) _ w hw hv
  intro j
  fin_cases j
  · exact cover327

def basis521 : Fin 5 → U := ![1,8,21,30,37]
def fs521 : Fin 6 → H := ![16,19,12,13,10,11]
def ix521 : Fin 6 → Fin 1 := ![0,0,0,0,0,0]
def cb521 : Fin 1 → Fin 4 → U := ![basis324]
def children521 : Fin 1 → List (List U) := ![out324]
def dd521 : H → ℕ := ![1,5,5,5,5,5,5,1,5,5,1,1,1,1,1,1,1,1,1,1,1,1,1,1]
def du521 : H → Fin 6 → ℕ := ![![0,0,0,0,0,0],![1,1,1,0,0,0],![1,0,1,1,0,0],![0,1,1,0,0,1],![0,1,1,0,1,0],![1,0,1,0,0,1],![1,1,1,0,0,1],![0,0,0,0,0,0],![0,1,1,0,1,0],![1,0,1,1,0,0],![0,0,0,0,1,0],![0,0,0,0,0,1],![0,0,1,0,0,0],![0,0,0,1,0,0],![0,0,0,0,0,0],![0,0,1,0,0,0],![1,0,0,0,0,0],![0,0,0,0,0,0],![2,0,1,1,0,0],![0,1,0,0,0,0],![0,0,0,0,0,0],![0,2,1,0,1,0],![0,0,0,0,0,0],![1,1,1,0,0,1]]
def kd521 : Fin 1 → Fin 5 → ℕ := ![![1,1,1,1,1]]
def ka521 : Fin 1 → Fin 5 → ℤ := ![![0,0,0,1,0]]
def ku521 : Fin 1 → Fin 5 → Fin 4 → ℤ := ![![![1,0,0,0],![0,1,0,0],![0,0,1,0],![0,0,0,0],![0,0,0,1]]]
def out521 : List (List U) := output (30 : U) children521
theorem cover521 (w : X → ℝ) (hw : w ∈ space vertices basis521) (hv : good w) : Located chart out521 w := by
  apply W160IntegerNode.internal vertices rows basis521 (30 : U) fs521 ix521 cb521 children521 1 (![0,0,0,1,0] : Fin 5 → ℤ) (by decide +kernel) (vertices_ok _) (by decide +kernel)
    dd521 du521 (by decide +kernel) kd521 ka521 ku521 (by decide +kernel) (by decide +kernel) _ w hw hv
  intro j
  fin_cases j
  · exact cover324

def basis522 : Fin 5 → U := ![1,8,27,30,37]
def out522 : List (List U) := [List.ofFn basis522]
theorem cover522 (w : X → ℝ) (hw : w ∈ space vertices basis522) (hv : good w) : Located chart out522 w :=
  terminal vertices rows basis522 (![10,13,20,19,16] : Fin 5 → H) (by decide +kernel) w hw hv

def basis523 : Fin 5 → U := ![8,26,27,30,37]
def out523 : List (List U) := [List.ofFn basis523]
theorem cover523 (w : X → ℝ) (hw : w ∈ space vertices basis523) (hv : good w) : Located chart out523 w :=
  terminal vertices rows basis523 (![11,12,20,19,16] : Fin 5 → H) (by decide +kernel) w hw hv

def basis524 : Fin 5 → U := ![7,8,15,24,35]
def fs524 : Fin 8 → H := ![16,23,5,19,7,21,15,11]
def ix524 : Fin 8 → Fin 3 := ![0,0,0,0,1,0,0,2]
def cb524 : Fin 3 → Fin 4 → U := ![basis323,basis329,basis335]
def children524 : Fin 3 → List (List U) := ![out323,out329,out335]
def dd524 : H → ℕ := ![1,10,5,10,10,1,10,1,10,5,1,1,1,1,1,1,1,1,1,1,1,1,1,1]
def du524 : H → Fin 8 → ℕ := ![![0,0,0,0,0,0,0,0],![2,0,0,0,0,1,1,0],![1,0,0,0,0,0,2,1],![0,0,0,0,0,1,1,2],![0,0,0,0,0,1,1,0],![0,0,1,0,0,0,0,0],![2,0,0,0,0,1,1,2],![0,0,0,0,1,0,0,0],![0,0,0,0,0,1,1,0],![1,0,0,0,0,0,2,1],![0,0,0,0,0,0,0,0],![0,0,0,0,0,0,0,1],![0,0,0,0,5,0,1,0],![0,0,0,0,5,0,1,1],![0,0,0,0,0,0,0,0],![0,0,0,0,0,0,1,0],![1,0,0,0,0,0,0,0],![0,0,0,0,0,0,0,0],![1,0,5,0,0,0,1,0],![0,0,0,1,0,0,0,0],![0,0,0,0,0,0,0,0],![0,0,0,0,0,1,0,0],![0,0,0,0,0,0,0,0],![0,1,0,0,0,0,0,0]]
def kd524 : Fin 3 → Fin 5 → ℕ := ![![1,1,1,2,1],![1,1,3,2,1],![1,1,1,1,1]]
def ka524 : Fin 3 → Fin 5 → ℤ := ![![1,0,0,1,1],![1,0,1,1,1],![1,1,0,0,0]]
def ku524 : Fin 3 → Fin 5 → Fin 4 → ℤ := ![![![0,0,0,0],![1,0,0,0],![0,1,0,0],![-1,0,2,0],![-1,0,0,1]],![![0,0,0,0],![1,0,0,0],![-1,4,-1,0],![-1,2,0,0],![-1,0,0,1]],![![0,0,0,0],![0,-2,2,0],![1,0,0,0],![0,1,0,0],![0,0,0,1]]]
def out524 : List (List U) := output (7 : U) children524
theorem cover524 (w : X → ℝ) (hw : w ∈ space vertices basis524) (hv : good w) : Located chart out524 w := by
  apply W160IntegerNode.internal vertices rows basis524 (7 : U) fs524 ix524 cb524 children524 1 (![1,0,0,0,0] : Fin 5 → ℤ) (by decide +kernel) (vertices_ok _) (by decide +kernel)
    dd524 du524 (by decide +kernel) kd524 ka524 ku524 (by decide +kernel) (by decide +kernel) _ w hw hv
  intro j
  fin_cases j
  · exact cover323
  · exact cover329
  · exact cover335

def basis525 : Fin 5 → U := ![7,8,16,25,35]
def fs525 : Fin 8 → H := ![16,23,5,19,7,21,20,11]
def ix525 : Fin 8 → Fin 3 := ![0,0,0,0,1,0,0,2]
def cb525 : Fin 3 → Fin 4 → U := ![basis326,basis330,basis336]
def children525 : Fin 3 → List (List U) := ![out326,out330,out336]
def dd525 : H → ℕ := ![1,10,5,10,10,1,10,1,10,5,1,1,1,1,1,1,1,1,1,1,1,1,1,1]
def du525 : H → Fin 8 → ℕ := ![![0,0,0,0,0,0,0,0],![2,0,0,0,0,1,1,0],![1,0,0,0,0,0,2,1],![0,0,0,0,0,1,1,2],![0,0,0,0,0,1,1,0],![0,0,1,0,0,0,0,0],![2,0,0,0,0,1,1,2],![0,0,0,0,1,0,0,0],![0,0,0,0,0,1,1,0],![1,0,0,0,0,0,1,1],![0,0,0,0,0,0,0,0],![0,0,0,0,0,0,0,1],![0,0,0,0,5,0,0,0],![0,0,0,0,5,0,0,1],![0,0,0,0,0,0,0,0],![0,0,0,0,0,0,0,0],![1,0,0,0,0,0,0,0],![0,0,0,0,0,0,0,0],![1,0,5,0,0,0,0,0],![0,0,0,1,0,0,0,0],![0,0,0,0,0,0,1,0],![0,0,0,0,0,1,0,0],![0,0,0,0,0,0,1,0],![0,1,0,0,0,0,0,0]]
def kd525 : Fin 3 → Fin 5 → ℕ := ![![1,1,3,1,1],![1,1,3,1,1],![1,2,1,1,1]]
def ka525 : Fin 3 → Fin 5 → ℤ := ![![1,0,2,1,1],![1,0,3,1,1],![1,2,0,0,0]]
def ku525 : Fin 3 → Fin 5 → Fin 4 → ℤ := ![![![0,0,0,0],![1,0,0,0],![-2,3,0,0],![-1,0,1,0],![-1,0,0,1]],![![0,0,0,0],![1,0,0,0],![-3,4,-1,0],![-1,1,0,0],![-1,0,0,1]],![![0,0,0,0],![-3,3,0,0],![1,0,0,0],![0,0,1,0],![0,0,0,1]]]
def out525 : List (List U) := output (7 : U) children525
theorem cover525 (w : X → ℝ) (hw : w ∈ space vertices basis525) (hv : good w) : Located chart out525 w := by
  apply W160IntegerNode.internal vertices rows basis525 (7 : U) fs525 ix525 cb525 children525 1 (![1,0,0,0,0] : Fin 5 → ℤ) (by decide +kernel) (vertices_ok _) (by decide +kernel)
    dd525 du525 (by decide +kernel) kd525 ka525 ku525 (by decide +kernel) (by decide +kernel) _ w hw hv
  intro j
  fin_cases j
  · exact cover326
  · exact cover330
  · exact cover336

def basis526 : Fin 5 → U := ![15,16,17,24,35]
def fs526 : Fin 8 → H := ![16,23,5,19,7,21,20,15]
def ix526 : Fin 8 → Fin 3 := ![0,0,0,0,1,0,0,2]
def cb526 : Fin 3 → Fin 4 → U := ![basis320,basis331,basis336]
def children526 : Fin 3 → List (List U) := ![out320,out331,out336]
def dd526 : H → ℕ := ![1,10,5,10,10,1,10,1,10,5,1,1,1,1,1,1,1,1,1,1,1,1,1,1]
def du526 : H → Fin 8 → ℕ := ![![0,0,0,0,0,0,0,0],![2,0,0,0,0,1,1,1],![1,0,0,0,0,0,2,2],![0,0,0,0,0,1,1,1],![0,0,0,0,0,1,1,1],![0,0,1,0,0,0,0,0],![2,0,0,0,0,1,1,1],![0,0,0,0,1,0,0,0],![0,0,0,0,0,1,1,1],![1,0,0,0,0,0,1,2],![0,0,0,0,0,0,0,0],![0,0,0,0,0,0,0,0],![0,0,0,0,5,0,0,1],![0,0,0,0,5,0,0,1],![0,0,0,0,0,0,0,0],![0,0,0,0,0,0,0,1],![1,0,0,0,0,0,0,0],![0,0,0,0,0,0,0,0],![1,0,5,0,0,0,0,1],![0,0,0,1,0,0,0,0],![0,0,0,0,0,0,1,0],![0,0,0,0,0,1,0,0],![0,0,0,0,0,0,1,0],![0,1,0,0,0,0,0,0]]
def kd526 : Fin 3 → Fin 5 → ℕ := ![![1,3,3,1,1],![1,3,3,2,1],![1,1,1,4,1]]
def ka526 : Fin 3 → Fin 5 → ℤ := ![![1,3,9,0,0],![1,9,3,3,3],![1,0,0,3,0]]
def ku526 : Fin 3 → Fin 5 → Fin 4 → ℤ := ![![![0,0,0,0],![-4,4,0,0],![-12,4,2,0],![1,0,0,0],![0,0,0,1]],![![0,0,0,0],![-12,4,2,0],![-4,4,0,0],![-2,0,1,0],![-4,0,1,1]],![![0,0,0,0],![1,0,0,0],![0,1,0,0],![-3,0,4,0],![0,0,0,1]]]
def out526 : List (List U) := output (15 : U) children526
theorem cover526 (w : X → ℝ) (hw : w ∈ space vertices basis526) (hv : good w) : Located chart out526 w := by
  apply W160IntegerNode.internal vertices rows basis526 (15 : U) fs526 ix526 cb526 children526 1 (![1,0,0,0,0] : Fin 5 → ℤ) (by decide +kernel) (vertices_ok _) (by decide +kernel)
    dd526 du526 (by decide +kernel) kd526 ka526 ku526 (by decide +kernel) (by decide +kernel) _ w hw hv
  intro j
  fin_cases j
  · exact cover320
  · exact cover331
  · exact cover336

def basis527 : Fin 5 → U := ![0,1,7,8,28]
def fs527 : Fin 12 → H := ![1,16,18,23,5,19,7,13,21,3,10,11]
def ix527 : Fin 12 → Fin 5 := ![0,0,0,0,1,0,2,0,0,0,3,4]
def cb527 : Fin 5 → Fin 4 → U := ![basis313,basis321,basis328,basis334,basis337]
def children527 : Fin 5 → List (List U) := ![out313,out321,out328,out334,out337]
def dd527 : H → ℕ := ![1,1,10,1,10,1,5,1,10,10,1,1,1,1,1,1,1,1,1,1,1,1,1,1]
def du527 : H → Fin 12 → ℕ := ![![0,0,0,0,0,0,0,0,0,0,0,0],![1,0,0,0,0,0,0,0,0,0,0,0],![0,0,1,0,0,0,0,1,0,0,0,0],![0,0,0,0,0,0,0,0,0,1,0,0],![0,0,0,0,0,0,0,0,1,0,1,0],![0,0,0,0,1,0,0,0,0,0,0,0],![5,0,0,0,0,0,0,0,0,0,0,1],![0,0,0,0,0,0,1,0,0,0,0,0],![0,0,0,0,0,0,0,0,1,0,1,0],![0,0,1,0,0,0,0,1,0,0,0,0],![0,0,0,0,0,0,0,0,0,0,1,0],![0,0,0,0,0,0,0,0,0,0,0,1],![0,0,0,0,0,0,5,0,0,0,0,0],![0,0,0,0,0,0,0,1,0,0,0,0],![0,0,0,0,0,0,0,0,0,0,0,0],![0,0,0,0,0,0,0,0,0,0,0,0],![0,1,0,0,0,0,0,0,0,0,0,0],![0,0,0,0,0,0,0,0,0,0,0,0],![0,0,1,0,0,0,0,0,0,0,0,0],![0,0,0,0,0,1,0,0,0,0,0,0],![0,0,0,0,0,0,0,0,0,0,0,0],![0,0,0,0,0,0,0,0,1,0,0,0],![0,0,0,0,0,0,0,0,0,0,0,0],![0,0,0,1,0,0,0,0,0,0,0,0]]
def kd527 : Fin 5 → Fin 5 → ℕ := ![![1,1,1,1,1],![1,1,1,1,1],![1,1,1,1,1],![1,2,1,1,2],![1,1,1,1,1]]
def ka527 : Fin 5 → Fin 5 → ℤ := ![![1,0,0,0,1],![1,1,0,1,0],![1,0,1,0,1],![1,1,0,0,1],![1,1,1,1,0]]
def ku527 : Fin 5 → Fin 5 → Fin 4 → ℤ := ![![![0,0,0,0],![1,0,0,0],![0,1,0,0],![0,0,1,0],![-1,0,0,1]],![![0,0,0,0],![0,-1,1,0],![1,0,0,0],![0,-2,1,1],![0,1,0,0]],![![0,0,0,0],![1,0,0,0],![-2,2,1,-1],![0,1,0,0],![-1,0,1,0]],![![0,0,0,0],![0,1,1,-1],![1,0,0,0],![0,1,0,0],![0,-1,1,1]],![![0,0,0,0],![-1,1,0,0],![-2,1,2,-1],![-2,1,1,0],![1,0,0,0]]]
def out527 : List (List U) := output (0 : U) children527
theorem cover527 (w : X → ℝ) (hw : w ∈ space vertices basis527) (hv : good w) : Located chart out527 w := by
  apply W160IntegerNode.internal vertices rows basis527 (0 : U) fs527 ix527 cb527 children527 1 (![1,0,0,0,0] : Fin 5 → ℤ) (by decide +kernel) (vertices_ok _) (by decide +kernel)
    dd527 du527 (by decide +kernel) kd527 ka527 ku527 (by decide +kernel) (by decide +kernel) _ w hw hv
  intro j
  fin_cases j
  · exact cover313
  · exact cover321
  · exact cover328
  · exact cover334
  · exact cover337

def basis528 : Fin 5 → U := ![11,15,18,20,21]
def fs528 : Fin 11 → H := ![16,18,23,5,19,7,13,21,3,10,15]
def ix528 : Fin 11 → Fin 4 := ![0,0,0,0,1,0,0,2,3,0,0]
def cb528 : Fin 4 → Fin 4 → U := ![basis319,basis325,basis332,basis333]
def children528 : Fin 4 → List (List U) := ![out319,out325,out332,out333]
def dd528 : H → ℕ := ![1,5,10,1,10,1,5,1,10,10,1,1,1,1,1,1,1,1,1,1,1,1,1,1]
def du528 : H → Fin 11 → ℕ := ![![0,0,0,0,0,0,0,0,0,0,0],![1,0,0,0,0,0,0,0,5,0,0],![0,1,0,0,0,0,1,0,0,0,1],![0,0,0,0,0,0,0,0,1,0,0],![0,0,0,0,0,0,0,1,0,1,1],![0,0,0,1,0,0,0,0,0,0,0],![1,0,0,0,0,0,0,0,5,0,0],![0,0,0,0,0,1,0,0,0,0,0],![0,0,0,0,0,0,0,1,0,1,1],![0,1,0,0,0,0,1,0,0,0,1],![0,0,0,0,0,0,0,0,0,1,0],![0,0,0,0,0,0,0,0,0,0,0],![0,0,0,0,0,5,0,0,0,0,1],![0,0,0,0,0,0,1,0,0,0,0],![0,0,0,0,0,0,0,0,0,0,0],![0,0,0,0,0,0,0,0,0,0,1],![1,0,0,0,0,0,0,0,0,0,0],![0,0,0,0,0,0,0,0,0,0,0],![0,1,0,0,0,0,0,0,0,0,0],![0,0,0,0,1,0,0,0,0,0,0],![0,0,0,0,0,0,0,0,0,0,0],![0,0,0,0,0,0,0,1,0,0,0],![0,0,0,0,0,0,0,0,0,0,0],![0,0,1,0,0,0,0,0,0,0,0]]
def kd528 : Fin 4 → Fin 5 → ℕ := ![![1,1,1,1,2],![1,1,1,2,1],![2,1,4,2,2],![3,3,1,2,2]]
def ka528 : Fin 4 → Fin 5 → ℤ := ![![0,0,0,0,1],![0,0,0,1,0],![1,0,1,1,1],![1,1,0,1,1]]
def ku528 : Fin 4 → Fin 5 → Fin 4 → ℤ := ![![![1,0,0,0],![0,1,0,0],![0,0,1,0],![0,0,0,1],![2,1,0,-2]],![![1,0,0,0],![0,1,0,0],![0,0,1,0],![2,1,0,-2],![0,0,0,1]],![![-1,4,-1,-1],![1,0,0,0],![-3,8,-1,-1],![0,2,0,-1],![0,2,-1,0]],![![4,0,-1,-1],![-2,6,-1,-1],![1,0,0,0],![0,2,0,-1],![2,0,-1,0]]]
def out528 : List (List U) := output (30 : U) children528
theorem cover528 (w : X → ℝ) (hw : w ∈ space vertices basis528) (hv : good w) : Located chart out528 w := by
  apply W160IntegerNode.internal vertices rows basis528 (30 : U) fs528 ix528 cb528 children528 1 (![-2,-1,0,2,2] : Fin 5 → ℤ) (by decide +kernel) (vertices_ok _) (by decide +kernel)
    dd528 du528 (by decide +kernel) kd528 ka528 ku528 (by decide +kernel) (by decide +kernel) _ w hw hv
  intro j
  fin_cases j
  · exact cover319
  · exact cover325
  · exact cover332
  · exact cover333

def basis529 : Fin 5 → U := ![5,17,27,37,39]
def out529 : List (List U) := [List.ofFn basis529]
theorem cover529 (w : X → ℝ) (hw : w ∈ space vertices basis529) (hv : good w) : Located chart out529 w :=
  terminal vertices rows basis529 (![10,13,21,16,0] : Fin 5 → H) (by decide +kernel) w hw hv

def basis530 : Fin 5 → U := ![0,1,8,37,41]
def out530 : List (List U) := [List.ofFn basis530]
theorem cover530 (w : X → ℝ) (hw : w ∈ space vertices basis530) (hv : good w) : Located chart out530 w :=
  terminal vertices rows basis530 (![12,21,13,1,0] : Fin 5 → H) (by decide +kernel) w hw hv

def basis531 : Fin 5 → U := ![2,3,5,10,40]
def fs531 : Fin 6 → H := ![0,15,14,1,22,13]
def ix531 : Fin 6 → Fin 1 := ![0,0,0,0,0,0]
def cb531 : Fin 1 → Fin 4 → U := ![basis340]
def children531 : Fin 1 → List (List U) := ![out340]
def dd531 : H → ℕ := ![1,1,5,5,5,5,5,5,5,5,1,1,1,1,1,1,1,1,1,1,1,1,1,1]
def du531 : H → Fin 6 → ℕ := ![![1,0,0,0,0,0],![0,0,0,1,0,0],![5,0,0,5,1,1],![5,0,0,5,0,1],![5,1,0,10,1,1],![10,0,1,5,1,1],![5,0,0,5,0,1],![5,0,0,5,1,1],![20,0,0,20,1,2],![5,0,0,5,0,1],![15,0,0,15,1,2],![5,0,1,0,0,1],![0,1,0,5,1,1],![0,0,0,0,0,1],![0,0,1,0,0,0],![0,1,0,0,0,0],![0,0,0,0,0,0],![0,0,0,0,0,0],![0,0,0,0,0,0],![0,0,0,0,0,0],![5,0,1,0,1,0],![0,1,0,5,0,0],![0,0,0,0,1,0],![0,0,0,0,0,0]]
def kd531 : Fin 1 → Fin 5 → ℕ := ![![1,1,1,1,1]]
def ka531 : Fin 1 → Fin 5 → ℤ := ![![0,0,1,0,0]]
def ku531 : Fin 1 → Fin 5 → Fin 4 → ℤ := ![![![1,0,0,0],![0,1,0,0],![0,0,0,0],![0,0,1,0],![0,0,0,1]]]
def out531 : List (List U) := output (5 : U) children531
theorem cover531 (w : X → ℝ) (hw : w ∈ space vertices basis531) (hv : good w) : Located chart out531 w := by
  apply W160IntegerNode.internal vertices rows basis531 (5 : U) fs531 ix531 cb531 children531 1 (![0,0,1,0,0] : Fin 5 → ℤ) (by decide +kernel) (vertices_ok _) (by decide +kernel)
    dd531 du531 (by decide +kernel) kd531 ka531 ku531 (by decide +kernel) (by decide +kernel) _ w hw hv
  intro j
  fin_cases j
  · exact cover340

def basis532 : Fin 5 → U := ![0,1,5,27,39]
def fs532 : Fin 7 → H := ![0,11,22,16,1,21,12]
def ix532 : Fin 7 → Fin 2 := ![0,0,0,0,0,1,0]
def cb532 : Fin 2 → Fin 4 → U := ![basis339,basis342]
def children532 : Fin 2 → List (List U) := ![out339,out342]
def dd532 : H → ℕ := ![1,1,5,5,5,5,5,5,5,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]
def du532 : H → Fin 7 → ℕ := ![![1,0,0,0,0,0,0],![0,0,0,0,1,0,0],![5,0,1,0,5,0,0],![5,0,0,0,0,1,0],![5,0,0,0,0,1,1],![20,0,0,0,5,1,1],![5,0,0,1,0,1,0],![5,0,0,0,0,0,1],![10,0,0,0,0,1,1],![1,0,0,0,1,0,0],![0,1,0,0,0,0,1],![0,1,0,0,0,0,0],![0,0,0,0,0,0,1],![0,0,0,0,0,0,0],![0,0,0,0,0,0,0],![0,0,0,0,0,0,0],![0,0,0,1,0,0,0],![0,0,0,0,0,0,0],![10,0,0,0,10,0,0],![0,0,0,0,0,0,0],![5,0,1,0,0,0,0],![0,0,0,0,0,1,0],![0,0,1,0,0,0,0],![10,0,0,0,5,1,0]]
def kd532 : Fin 2 → Fin 5 → ℕ := ![![1,1,1,1,1],![1,1,1,2,1]]
def ka532 : Fin 2 → Fin 5 → ℤ := ![![1,1,0,0,0],![0,1,0,1,0]]
def ku532 : Fin 2 → Fin 5 → Fin 4 → ℤ := ![![![1,-2,1,0],![0,0,0,0],![1,0,0,0],![0,1,0,0],![0,0,0,1]],![![1,0,0,0],![0,0,0,0],![0,1,0,0],![-1,1,1,0],![0,0,0,1]]]
def out532 : List (List U) := output (1 : U) children532
theorem cover532 (w : X → ℝ) (hw : w ∈ space vertices basis532) (hv : good w) : Located chart out532 w := by
  apply W160IntegerNode.internal vertices rows basis532 (1 : U) fs532 ix532 cb532 children532 1 (![0,1,0,0,0] : Fin 5 → ℤ) (by decide +kernel) (vertices_ok _) (by decide +kernel)
    dd532 du532 (by decide +kernel) kd532 ka532 ku532 (by decide +kernel) (by decide +kernel) _ w hw hv
  intro j
  fin_cases j
  · exact cover339
  · exact cover342

def basis533 : Fin 5 → U := ![6,7,9,15,47]
def out533 : List (List U) := [List.ofFn basis533]
theorem cover533 (w : X → ℝ) (hw : w ∈ space vertices basis533) (hv : good w) : Located chart out533 w :=
  terminal vertices rows basis533 (![10,19,22,1,0] : Fin 5 → H) (by decide +kernel) w hw hv

def basis534 : Fin 5 → U := ![4,6,7,9,43]
def fs534 : Fin 6 → H := ![0,15,14,22,19,10]
def ix534 : Fin 6 → Fin 1 := ![0,0,0,0,0,0]
def cb534 : Fin 1 → Fin 4 → U := ![basis344]
def children534 : Fin 1 → List (List U) := ![out344]
def dd534 : H → ℕ := ![1,1,5,5,5,5,5,5,5,5,1,1,1,1,1,1,1,1,1,1,1,1,1,1]
def du534 : H → Fin 6 → ℕ := ![![1,0,0,0,0,0],![0,0,0,0,0,0],![5,1,0,1,1,1],![10,0,1,1,1,1],![5,0,0,1,0,1],![5,0,0,0,0,1],![5,0,0,0,1,1],![5,0,0,1,1,1],![5,0,0,0,0,1],![20,0,0,1,1,2],![0,0,0,0,0,1],![5,0,1,0,1,1],![0,1,0,1,1,1],![15,0,0,1,2,2],![0,0,1,0,0,0],![0,1,0,0,0,0],![0,0,0,0,0,0],![5,0,1,1,0,0],![0,1,0,0,0,0],![0,0,0,0,1,0],![0,0,0,0,0,0],![0,0,0,0,0,0],![0,0,0,1,0,0],![0,0,0,0,0,0]]
def kd534 : Fin 1 → Fin 5 → ℕ := ![![1,1,1,1,1]]
def ka534 : Fin 1 → Fin 5 → ℤ := ![![0,0,1,0,0]]
def ku534 : Fin 1 → Fin 5 → Fin 4 → ℤ := ![![![1,0,0,0],![0,1,0,0],![0,0,0,0],![0,0,1,0],![0,0,0,1]]]
def out534 : List (List U) := output (7 : U) children534
theorem cover534 (w : X → ℝ) (hw : w ∈ space vertices basis534) (hv : good w) : Located chart out534 w := by
  apply W160IntegerNode.internal vertices rows basis534 (7 : U) fs534 ix534 cb534 children534 1 (![0,0,1,0,0] : Fin 5 → ℤ) (by decide +kernel) (vertices_ok _) (by decide +kernel)
    dd534 du534 (by decide +kernel) kd534 ka534 ku534 (by decide +kernel) (by decide +kernel) _ w hw hv
  intro j
  fin_cases j
  · exact cover344

def basis535 : Fin 5 → U := ![4,6,9,14,43]
def fs535 : Fin 6 → H := ![0,15,14,1,22,10]
def ix535 : Fin 6 → Fin 1 := ![0,0,0,0,0,0]
def cb535 : Fin 1 → Fin 4 → U := ![basis345]
def children535 : Fin 1 → List (List U) := ![out345]
def dd535 : H → ℕ := ![1,1,5,5,5,5,5,5,5,5,1,1,1,1,1,1,1,1,1,1,1,1,1,1]
def du535 : H → Fin 6 → ℕ := ![![1,0,0,0,0,0],![0,0,0,1,0,0],![5,1,0,10,1,1],![10,0,1,5,1,1],![5,0,0,5,1,1],![5,0,0,5,0,1],![5,0,0,5,0,1],![5,0,0,5,1,1],![5,0,0,5,0,1],![20,0,0,20,1,2],![0,0,0,0,0,1],![5,0,1,0,0,1],![0,1,0,5,1,1],![15,0,0,15,1,2],![0,0,1,0,0,0],![0,1,0,0,0,0],![0,0,0,0,0,0],![5,0,1,0,1,0],![0,1,0,5,0,0],![0,0,0,0,0,0],![0,0,0,0,0,0],![0,0,0,0,0,0],![0,0,0,0,1,0],![0,0,0,0,0,0]]
def kd535 : Fin 1 → Fin 5 → ℕ := ![![1,1,1,1,1]]
def ka535 : Fin 1 → Fin 5 → ℤ := ![![0,0,1,0,0]]
def ku535 : Fin 1 → Fin 5 → Fin 4 → ℤ := ![![![1,0,0,0],![0,1,0,0],![0,0,0,0],![0,0,1,0],![0,0,0,1]]]
def out535 : List (List U) := output (9 : U) children535
theorem cover535 (w : X → ℝ) (hw : w ∈ space vertices basis535) (hv : good w) : Located chart out535 w := by
  apply W160IntegerNode.internal vertices rows basis535 (9 : U) fs535 ix535 cb535 children535 1 (![0,0,1,0,0] : Fin 5 → ℤ) (by decide +kernel) (vertices_ok _) (by decide +kernel)
    dd535 du535 (by decide +kernel) kd535 ka535 ku535 (by decide +kernel) (by decide +kernel) _ w hw hv
  intro j
  fin_cases j
  · exact cover345

def basis536 : Fin 5 → U := ![9,11,13,15,38]
def fs536 : Fin 8 → H := ![0,15,23,22,7,18,13,10]
def ix536 : Fin 8 → Fin 2 := ![0,1,0,0,0,0,0,0]
def cb536 : Fin 2 → Fin 4 → U := ![basis312,basis338]
def children536 : Fin 2 → List (List U) := ![out312,out338]
def dd536 : H → ℕ := ![1,15,15,5,5,15,15,1,15,15,1,1,1,1,1,1,1,1,1,1,1,1,1,1]
def du536 : H → Fin 8 → ℕ := ![![1,0,0,0,0,0,0,0],![0,0,1,0,0,1,0,1],![0,0,1,0,0,1,3,1],![5,0,1,0,5,0,0,0],![5,0,1,0,5,0,0,1],![0,0,1,0,0,1,0,1],![0,0,1,0,0,1,0,1],![0,0,0,0,1,0,0,0],![15,0,1,0,0,1,0,4],![15,0,1,0,0,1,3,1],![0,0,0,0,0,0,0,1],![0,0,0,0,0,0,0,0],![0,0,0,0,0,0,1,1],![0,0,0,0,0,0,1,0],![0,0,0,0,0,0,0,0],![0,1,0,0,0,0,0,0],![0,0,0,0,0,0,0,0],![5,0,0,1,0,0,0,0],![0,0,0,0,0,1,0,0],![0,0,0,0,0,0,0,0],![0,0,0,0,0,0,0,0],![5,0,1,0,0,0,0,1],![0,0,0,1,0,0,0,0],![0,0,1,0,0,0,0,0]]
def kd536 : Fin 2 → Fin 5 → ℕ := ![![1,1,1,1,8],![1,3,1,3,1]]
def ka536 : Fin 2 → Fin 5 → ℤ := ![![0,0,0,0,2],![0,2,0,2,0]]
def ku536 : Fin 2 → Fin 5 → Fin 4 → ℤ := ![![![1,0,0,0],![0,1,0,0],![0,0,1,0],![0,0,0,1],![0,-3,9,0]],![![1,0,0,0],![0,9,0,-8],![0,1,0,0],![3,0,6,-8],![0,0,0,1]]]
def out536 : List (List U) := output (67 : U) children536
theorem cover536 (w : X → ℝ) (hw : w ∈ space vertices basis536) (hv : good w) : Located chart out536 w := by
  apply W160IntegerNode.internal vertices rows basis536 (67 : U) fs536 ix536 cb536 children536 2 (![0,3,-9,0,8] : Fin 5 → ℤ) (by decide +kernel) (vertices_ok _) (by decide +kernel)
    dd536 du536 (by decide +kernel) kd536 ka536 ku536 (by decide +kernel) (by decide +kernel) _ w hw hv
  intro j
  fin_cases j
  · exact cover312
  · exact cover338

def basis537 : Fin 5 → U := ![3,5,9,11,42]
def fs537 : Fin 7 → H := ![0,17,20,11,1,22,13]
def ix537 : Fin 7 → Fin 1 := ![0,0,0,0,0,0,0]
def cb537 : Fin 1 → Fin 4 → U := ![basis353]
def children537 : Fin 1 → List (List U) := ![out353]
def dd537 : H → ℕ := ![1,1,5,5,5,5,5,5,5,5,1,1,1,1,1,1,1,1,1,1,1,1,1,1]
def du537 : H → Fin 7 → ℕ := ![![1,0,0,0,0,0,0],![0,0,0,0,1,0,0],![0,0,1,0,5,0,1],![5,0,0,0,5,0,1],![5,0,1,1,20,0,1],![0,0,1,1,5,0,0],![0,0,0,1,5,0,0],![0,0,1,0,5,0,1],![5,0,1,2,20,0,0],![5,0,0,0,5,0,1],![0,0,1,2,15,0,0],![0,0,0,1,0,0,0],![0,0,1,1,15,0,1],![0,0,0,0,0,0,1],![0,0,0,0,0,0,0],![5,0,0,1,10,0,0],![0,0,0,0,0,0,0],![0,1,0,0,0,0,0],![0,0,0,0,0,0,0],![0,0,0,0,0,0,0],![0,0,1,0,0,0,0],![5,0,0,1,15,0,0],![0,0,0,0,0,1,0],![0,0,0,0,0,0,0]]
def kd537 : Fin 1 → Fin 5 → ℕ := ![![1,1,1,1,1]]
def ka537 : Fin 1 → Fin 5 → ℤ := ![![0,0,0,1,0]]
def ku537 : Fin 1 → Fin 5 → Fin 4 → ℤ := ![![![1,0,0,0],![0,1,0,0],![0,0,1,0],![0,0,0,0],![0,0,0,1]]]
def out537 : List (List U) := output (11 : U) children537
theorem cover537 (w : X → ℝ) (hw : w ∈ space vertices basis537) (hv : good w) : Located chart out537 w := by
  apply W160IntegerNode.internal vertices rows basis537 (11 : U) fs537 ix537 cb537 children537 1 (![0,0,0,1,0] : Fin 5 → ℤ) (by decide +kernel) (vertices_ok _) (by decide +kernel)
    dd537 du537 (by decide +kernel) kd537 ka537 ku537 (by decide +kernel) (by decide +kernel) _ w hw hv
  intro j
  fin_cases j
  · exact cover353

def basis538 : Fin 5 → U := ![3,6,9,11,47]
def fs538 : Fin 7 → H := ![0,21,18,11,1,10,22]
def ix538 : Fin 7 → Fin 1 := ![0,0,0,0,0,0,0]
def cb538 : Fin 1 → Fin 4 → U := ![basis355]
def children538 : Fin 1 → List (List U) := ![out355]
def dd538 : H → ℕ := ![1,1,15,15,5,15,15,15,5,15,1,1,1,1,1,2,1,1,1,1,1,1,1,1]
def du538 : H → Fin 7 → ℕ := ![![1,0,0,0,0,0,0],![0,0,0,0,1,0,0],![0,0,4,1,0,1,3],![15,0,1,1,0,1,3],![5,0,0,0,5,1,1],![0,0,1,1,0,1,0],![0,0,1,1,0,1,0],![0,0,1,1,0,1,3],![5,0,0,0,5,1,0],![15,0,4,1,0,1,3],![0,0,0,0,0,1,0],![0,0,0,1,0,0,0],![0,0,1,0,0,1,1],![0,0,1,1,0,0,1],![0,0,0,0,0,0,0],![10,0,1,0,5,1,0],![0,0,0,0,0,0,0],![5,0,0,0,0,0,1],![0,0,1,0,0,0,0],![0,0,0,0,0,0,0],![0,0,0,0,0,0,0],![0,1,0,0,0,0,0],![0,0,0,0,0,0,1],![0,0,0,0,0,0,0]]
def kd538 : Fin 1 → Fin 5 → ℕ := ![![1,1,1,1,1]]
def ka538 : Fin 1 → Fin 5 → ℤ := ![![0,0,1,0,0]]
def ku538 : Fin 1 → Fin 5 → Fin 4 → ℤ := ![![![1,0,0,0],![0,1,0,0],![0,0,0,0],![0,0,1,0],![0,0,0,1]]]
def out538 : List (List U) := output (9 : U) children538
theorem cover538 (w : X → ℝ) (hw : w ∈ space vertices basis538) (hv : good w) : Located chart out538 w := by
  apply W160IntegerNode.internal vertices rows basis538 (9 : U) fs538 ix538 cb538 children538 1 (![0,0,1,0,0] : Fin 5 → ℤ) (by decide +kernel) (vertices_ok _) (by decide +kernel)
    dd538 du538 (by decide +kernel) kd538 ka538 ku538 (by decide +kernel) (by decide +kernel) _ w hw hv
  intro j
  fin_cases j
  · exact cover355

def basis539 : Fin 5 → U := ![9,38,45,58,67]
def out539 : List (List U) := [List.ofFn basis539]
theorem cover539 (w : X → ℝ) (hw : w ∈ space vertices basis539) (hv : good w) : Located chart out539 w :=
  terminal vertices rows basis539 (![12,1,11,20,15] : Fin 5 → H) (by decide +kernel) w hw hv

def basis540 : Fin 5 → U := ![9,20,24,25,63]
def fs540 : Fin 6 → H := ![0,17,20,22,18,10]
def ix540 : Fin 6 → Fin 1 := ![0,0,0,0,0,0]
def cb540 : Fin 1 → Fin 4 → U := ![basis356]
def children540 : Fin 1 → List (List U) := ![out356]
def dd540 : H → ℕ := ![1,5,5,5,5,1,5,5,5,5,1,1,1,1,1,1,1,1,1,1,1,1,1,1]
def du540 : H → Fin 6 → ℕ := ![![1,0,0,0,0,0],![0,0,1,0,1,1],![0,0,1,1,2,1],![5,0,0,1,1,1],![5,0,0,1,1,2],![0,0,0,0,0,0],![0,0,1,0,1,1],![0,0,1,1,1,1],![5,0,1,0,1,2],![5,0,0,1,2,1],![0,0,0,0,0,1],![0,0,0,0,0,0],![0,0,1,1,2,2],![0,0,1,1,2,1],![0,0,0,0,0,0],![5,0,0,0,1,1],![0,0,0,0,0,0],![0,1,0,0,0,0],![0,0,0,0,1,0],![0,0,2,0,1,1],![0,0,1,0,0,0],![5,0,1,0,1,2],![0,0,0,1,0,0],![0,0,0,0,0,0]]
def kd540 : Fin 1 → Fin 5 → ℕ := ![![1,1,1,1,1]]
def ka540 : Fin 1 → Fin 5 → ℤ := ![![0,1,0,0,0]]
def ku540 : Fin 1 → Fin 5 → Fin 4 → ℤ := ![![![1,0,0,0],![0,0,0,0],![0,1,0,0],![0,0,1,0],![0,0,0,1]]]
def out540 : List (List U) := output (20 : U) children540
theorem cover540 (w : X → ℝ) (hw : w ∈ space vertices basis540) (hv : good w) : Located chart out540 w := by
  apply W160IntegerNode.internal vertices rows basis540 (20 : U) fs540 ix540 cb540 children540 1 (![0,1,0,0,0] : Fin 5 → ℤ) (by decide +kernel) (vertices_ok _) (by decide +kernel)
    dd540 du540 (by decide +kernel) kd540 ka540 ku540 (by decide +kernel) (by decide +kernel) _ w hw hv
  intro j
  fin_cases j
  · exact cover356

def basis541 : Fin 5 → U := ![0,51,64,65,68]
def out541 : List (List U) := [List.ofFn basis541]
theorem cover541 (w : X → ℝ) (hw : w ∈ space vertices basis541) (hv : good w) : Located chart out541 w :=
  terminal vertices rows basis541 (![12,23,19,15,22] : Fin 5 → H) (by decide +kernel) w hw hv

def basis542 : Fin 5 → U := ![50,51,52,64,68]
def fs542 : Fin 6 → H := ![22,19,13,20,14,18]
def ix542 : Fin 6 → Fin 1 := ![0,0,0,0,0,0]
def cb542 : Fin 1 → Fin 4 → U := ![basis361]
def children542 : Fin 1 → List (List U) := ![out361]
def dd542 : H → ℕ := ![5,1,1,5,5,5,5,5,5,5,1,1,1,1,1,1,1,1,1,1,1,1,1,1]
def du542 : H → Fin 6 → ℕ := ![![1,1,0,0,1,1],![0,0,0,0,0,0],![0,0,0,0,0,0],![1,0,1,0,1,1],![1,0,0,0,1,1],![0,0,0,1,1,2],![0,1,0,0,1,2],![1,1,0,0,1,1],![0,0,0,1,1,1],![1,0,1,0,1,1],![0,0,0,1,1,2],![0,1,0,0,2,2],![0,0,0,0,0,0],![0,0,1,0,0,0],![0,0,0,0,1,0],![0,0,0,0,0,0],![1,1,0,0,1,2],![2,0,1,0,1,1],![0,0,0,0,0,1],![0,1,0,0,0,0],![0,0,0,1,0,0],![0,0,0,0,0,0],![1,0,0,0,0,0],![0,0,0,0,0,1]]
def kd542 : Fin 1 → Fin 5 → ℕ := ![![1,1,1,1,1]]
def ka542 : Fin 1 → Fin 5 → ℤ := ![![0,1,0,0,0]]
def ku542 : Fin 1 → Fin 5 → Fin 4 → ℤ := ![![![1,0,0,0],![0,0,0,0],![0,1,0,0],![0,0,1,0],![0,0,0,1]]]
def out542 : List (List U) := output (51 : U) children542
theorem cover542 (w : X → ℝ) (hw : w ∈ space vertices basis542) (hv : good w) : Located chart out542 w := by
  apply W160IntegerNode.internal vertices rows basis542 (51 : U) fs542 ix542 cb542 children542 1 (![0,1,0,0,0] : Fin 5 → ℤ) (by decide +kernel) (vertices_ok _) (by decide +kernel)
    dd542 du542 (by decide +kernel) kd542 ka542 ku542 (by decide +kernel) (by decide +kernel) _ w hw hv
  intro j
  fin_cases j
  · exact cover361

def basis543 : Fin 5 → U := ![0,64,65,66,68]
def out543 : List (List U) := [List.ofFn basis543]
theorem cover543 (w : X → ℝ) (hw : w ∈ space vertices basis543) (hv : good w) : Located chart out543 w :=
  terminal vertices rows basis543 (![12,20,15,13,22] : Fin 5 → H) (by decide +kernel) w hw hv

def basis544 : Fin 5 → U := ![51,64,65,66,68]
def out544 : List (List U) := [List.ofFn basis544]
theorem cover544 (w : X → ℝ) (hw : w ∈ space vertices basis544) (hv : good w) : Located chart out544 w :=
  terminal vertices rows basis544 (![23,20,15,13,22] : Fin 5 → H) (by decide +kernel) w hw hv

def basis545 : Fin 5 → U := ![50,52,64,65,68]
def fs545 : Fin 6 → H := ![22,19,13,15,20,14]
def ix545 : Fin 6 → Fin 1 := ![0,0,0,0,0,0]
def cb545 : Fin 1 → Fin 4 → U := ![basis361]
def children545 : Fin 1 → List (List U) := ![out361]
def dd545 : H → ℕ := ![5,1,1,5,5,5,5,5,5,5,1,1,1,1,1,1,1,1,1,1,1,1,1,1]
def du545 : H → Fin 6 → ℕ := ![![1,1,0,2,0,1],![0,0,0,0,0,0],![0,0,0,0,0,0],![1,0,1,1,0,1],![1,0,0,1,0,1],![0,0,0,1,1,1],![0,1,0,1,0,1],![1,1,0,1,0,1],![0,0,0,1,1,1],![1,0,1,2,0,1],![0,0,0,1,1,1],![0,1,0,1,0,2],![0,0,0,0,0,0],![0,0,1,0,0,0],![0,0,0,0,0,1],![0,0,0,1,0,0],![1,1,0,2,0,1],![2,0,1,2,0,1],![0,0,0,1,0,0],![0,1,0,0,0,0],![0,0,0,0,1,0],![0,0,0,0,0,0],![1,0,0,0,0,0],![0,0,0,0,0,0]]
def kd545 : Fin 1 → Fin 5 → ℕ := ![![1,1,1,1,1]]
def ka545 : Fin 1 → Fin 5 → ℤ := ![![0,0,0,1,0]]
def ku545 : Fin 1 → Fin 5 → Fin 4 → ℤ := ![![![1,0,0,0],![0,1,0,0],![0,0,1,0],![0,0,0,0],![0,0,0,1]]]
def out545 : List (List U) := output (65 : U) children545
theorem cover545 (w : X → ℝ) (hw : w ∈ space vertices basis545) (hv : good w) : Located chart out545 w := by
  apply W160IntegerNode.internal vertices rows basis545 (65 : U) fs545 ix545 cb545 children545 1 (![0,0,0,1,0] : Fin 5 → ℤ) (by decide +kernel) (vertices_ok _) (by decide +kernel)
    dd545 du545 (by decide +kernel) kd545 ka545 ku545 (by decide +kernel) (by decide +kernel) _ w hw hv
  intro j
  fin_cases j
  · exact cover361

def basis546 : Fin 5 → U := ![5,9,11,12,67]
def fs546 : Fin 6 → H := ![0,16,15,1,13,20]
def ix546 : Fin 6 → Fin 1 := ![0,0,0,0,0,0]
def cb546 : Fin 1 → Fin 4 → U := ![basis362]
def children546 : Fin 1 → List (List U) := ![out362]
def dd546 : H → ℕ := ![1,1,5,5,5,5,1,5,5,5,1,1,1,1,1,1,1,1,1,1,1,1,1,1]
def du546 : H → Fin 6 → ℕ := ![![1,0,0,0,0,0],![0,0,0,1,0,0],![0,0,0,5,1,1],![5,0,0,5,1,0],![5,0,0,20,1,1],![0,0,0,5,0,1],![0,0,0,1,0,0],![0,1,0,5,1,1],![0,0,1,10,0,1],![5,0,0,5,1,0],![0,0,0,15,0,1],![0,0,0,0,0,0],![0,0,0,15,1,1],![0,0,0,0,1,0],![0,0,0,0,0,0],![0,0,1,0,0,0],![0,1,0,0,0,0],![5,1,0,0,1,0],![0,0,0,0,0,0],![0,0,0,0,0,0],![0,0,0,0,0,1],![0,0,1,5,0,0],![0,1,0,0,1,1],![0,0,0,0,0,0]]
def kd546 : Fin 1 → Fin 5 → ℕ := ![![1,1,1,1,1]]
def ka546 : Fin 1 → Fin 5 → ℤ := ![![1,0,0,0,0]]
def ku546 : Fin 1 → Fin 5 → Fin 4 → ℤ := ![![![0,0,0,0],![1,0,0,0],![0,1,0,0],![0,0,1,0],![0,0,0,1]]]
def out546 : List (List U) := output (5 : U) children546
theorem cover546 (w : X → ℝ) (hw : w ∈ space vertices basis546) (hv : good w) : Located chart out546 w := by
  apply W160IntegerNode.internal vertices rows basis546 (5 : U) fs546 ix546 cb546 children546 1 (![1,0,0,0,0] : Fin 5 → ℤ) (by decide +kernel) (vertices_ok _) (by decide +kernel)
    dd546 du546 (by decide +kernel) kd546 ka546 ku546 (by decide +kernel) (by decide +kernel) _ w hw hv
  intro j
  fin_cases j
  · exact cover362

end W160ConcreteFan
