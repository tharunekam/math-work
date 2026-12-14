import FaceLayer1
set_option maxRecDepth 100000
set_option maxHeartbeats 12000000

namespace W160ConcreteFan
open scoped BigOperators
open W160ClosedMesh W160FaceFan W160MeshNodes W160SpanBasis W160SpanIntegers W160IntegerNode
def basis231 : Fin 3 → U := ![36,62,71]
def fs231 : Fin 4 → H := ![15,18,3,1]
def ix231 : Fin 4 → Fin 2 := ![0,0,0,1]
def cb231 : Fin 2 → Fin 2 → U := ![basis081,basis091]
def children231 : Fin 2 → List (List U) := ![out081,out091]
def dd231 : H → ℕ := ![5,1,5,1,1,5,1,1,5,5,1,1,1,1,1,1,1,1,1,1,1,1,1,1]
def du231 : H → Fin 4 → ℕ := ![![1,0,5,0],![0,0,0,1],![1,0,0,5],![0,0,1,0],![0,0,0,0],![1,0,0,5],![0,0,1,0],![0,0,1,0],![1,0,5,5],![1,0,0,5],![0,0,0,0],![0,0,5,0],![0,0,0,0],![0,0,5,0],![0,0,0,5],![1,0,0,0],![0,0,0,0],![0,0,0,0],![0,1,0,0],![0,0,10,0],![1,0,5,5],![0,0,5,0],![0,0,0,0],![0,0,0,0]]
def kd231 : Fin 2 → Fin 3 → ℕ := ![![1,1,1],![1,2,1]]
def ka231 : Fin 2 → Fin 3 → ℤ := ![![1,0,0],![1,1,0]]
def ku231 : Fin 2 → Fin 3 → Fin 2 → ℤ := ![![![0,0],![1,0],![0,1]],![![0,0],![2,-1],![1,0]]]
def out231 : List (List U) := output (36 : U) children231
theorem cover231 (w : X → ℝ) (hw : w ∈ space vertices basis231) (hv : good w) : Located chart out231 w := by
  apply W160IntegerNode.internal vertices rows basis231 (36 : U) fs231 ix231 cb231 children231 1 (![1,0,0] : Fin 3 → ℤ) (by decide +kernel) (vertices_ok _) (by decide +kernel)
    dd231 du231 (by decide +kernel) kd231 ka231 ku231 (by decide +kernel) (by decide +kernel) _ w hw hv
  intro j
  fin_cases j
  · exact cover081
  · exact cover091

def basis232 : Fin 3 → U := ![16,17,39]
def fs232 : Fin 4 → H := ![0,19,23,12]
def ix232 : Fin 4 → Fin 2 := ![0,0,0,1]
def cb232 : Fin 2 → Fin 2 → U := ![basis022,basis093]
def children232 : Fin 2 → List (List U) := ![out022,out093]
def dd232 : H → ℕ := ![1,15,15,15,15,15,15,5,15,15,1,1,1,1,1,1,1,1,3,1,3,1,3,1]
def du232 : H → Fin 4 → ℕ := ![![1,0,0,0],![0,0,1,1],![15,0,4,4],![0,0,1,1],![0,0,1,1],![15,0,4,1],![0,0,1,1],![5,0,0,1],![15,0,1,1],![0,0,2,2],![0,0,0,0],![0,0,0,0],![0,0,0,1],![0,0,0,1],![0,0,0,0],![0,0,0,0],![0,0,0,0],![0,0,0,0],![0,0,4,1],![0,1,0,0],![30,0,2,2],![0,0,0,0],![15,0,2,2],![0,0,1,0]]
def kd232 : Fin 2 → Fin 3 → ℕ := ![![1,1,1],![1,9,1]]
def ka232 : Fin 2 → Fin 3 → ℤ := ![![1,0,0],![1,3,0]]
def ku232 : Fin 2 → Fin 3 → Fin 2 → ℤ := ![![![0,0],![1,0],![0,1]],![![0,0],![8,-2],![1,0]]]
def out232 : List (List U) := output (16 : U) children232
theorem cover232 (w : X → ℝ) (hw : w ∈ space vertices basis232) (hv : good w) : Located chart out232 w := by
  apply W160IntegerNode.internal vertices rows basis232 (16 : U) fs232 ix232 cb232 children232 1 (![1,0,0] : Fin 3 → ℤ) (by decide +kernel) (vertices_ok _) (by decide +kernel)
    dd232 du232 (by decide +kernel) kd232 ka232 ku232 (by decide +kernel) (by decide +kernel) _ w hw hv
  intro j
  fin_cases j
  · exact cover022
  · exact cover093

def basis233 : Fin 3 → U := ![8,46,73]
def out233 : List (List U) := [List.ofFn basis233]
theorem cover233 (w : X → ℝ) (hw : w ∈ space vertices basis233) (hv : good w) : Located chart out233 w :=
  terminal vertices rows basis233 (![13,4,19] : Fin 3 → H) (by decide +kernel) w hw hv

def basis234 : Fin 3 → U := ![7,53,73]
def out234 : List (List U) := [List.ofFn basis234]
theorem cover234 (w : X → ℝ) (hw : w ∈ space vertices basis234) (hv : good w) : Located chart out234 w :=
  terminal vertices rows basis234 (![12,10,22] : Fin 3 → H) (by decide +kernel) w hw hv

def basis235 : Fin 3 → U := ![40,53,73]
def out235 : List (List U) := [List.ofFn basis235]
theorem cover235 (w : X → ℝ) (hw : w ∈ space vertices basis235) (hv : good w) : Located chart out235 w :=
  terminal vertices rows basis235 (![4,13,22] : Fin 3 → H) (by decide +kernel) w hw hv

def basis236 : Fin 3 → U := ![8,56,73]
def out236 : List (List U) := [List.ofFn basis236]
theorem cover236 (w : X → ℝ) (hw : w ∈ space vertices basis236) (hv : good w) : Located chart out236 w :=
  terminal vertices rows basis236 (![18,21,22] : Fin 3 → H) (by decide +kernel) w hw hv

def basis237 : Fin 3 → U := ![44,45,56]
def fs237 : Fin 5 → H := ![20,22,19,4,6]
def ix237 : Fin 5 → Fin 3 := ![0,0,0,1,2]
def cb237 : Fin 3 → Fin 2 → U := ![basis048,basis094,basis095]
def children237 : Fin 3 → List (List U) := ![out048,out094,out095]
def dd237 : H → ℕ := ![20,1,20,1,1,20,1,20,20,2,1,1,1,1,1,1,1,1,1,1,1,2,1,2]
def du237 : H → Fin 5 → ℕ := ![![2,0,0,5,5],![0,0,0,0,0],![2,0,0,5,5],![0,0,0,1,1],![0,0,0,1,0],![2,0,0,5,5],![0,0,0,0,1],![2,0,0,5,5],![2,0,0,5,5],![0,0,0,1,1],![0,0,0,0,0],![0,0,0,0,5],![0,0,0,0,0],![0,0,0,0,5],![0,0,0,0,0],![0,0,0,0,0],![0,0,0,0,0],![0,0,0,5,0],![0,0,0,0,0],![0,0,1,0,0],![1,0,0,0,0],![0,0,0,5,5],![0,1,0,0,0],![0,0,0,5,5]]
def kd237 : Fin 3 → Fin 3 → ℕ := ![![1,1,2],![1,3,1],![1,9,3]]
def ka237 : Fin 3 → Fin 3 → ℤ := ![![1,0,3],![1,9,0],![1,3,3]]
def ku237 : Fin 3 → Fin 3 → Fin 2 → ℤ := ![![![0,0],![1,0],![-3,2]],![![0,0],![-8,2],![1,0]],![![0,0],![8,-2],![-1,1]]]
def out237 : List (List U) := output (44 : U) children237
theorem cover237 (w : X → ℝ) (hw : w ∈ space vertices basis237) (hv : good w) : Located chart out237 w := by
  apply W160IntegerNode.internal vertices rows basis237 (44 : U) fs237 ix237 cb237 children237 1 (![1,0,0] : Fin 3 → ℤ) (by decide +kernel) (vertices_ok _) (by decide +kernel)
    dd237 du237 (by decide +kernel) kd237 ka237 ku237 (by decide +kernel) (by decide +kernel) _ w hw hv
  intro j
  fin_cases j
  · exact cover048
  · exact cover094
  · exact cover095

def basis238 : Fin 3 → U := ![46,59,73]
def out238 : List (List U) := [List.ofFn basis238]
theorem cover238 (w : X → ℝ) (hw : w ∈ space vertices basis238) (hv : good w) : Located chart out238 w :=
  terminal vertices rows basis238 (![6,17,19] : Fin 3 → H) (by decide +kernel) w hw hv

def basis239 : Fin 3 → U := ![55,66,73]
def out239 : List (List U) := [List.ofFn basis239]
theorem cover239 (w : X → ℝ) (hw : w ∈ space vertices basis239) (hv : good w) : Located chart out239 w :=
  terminal vertices rows basis239 (![14,16,22] : Fin 3 → H) (by decide +kernel) w hw hv

def basis240 : Fin 3 → U := ![58,67,73]
def out240 : List (List U) := [List.ofFn basis240]
theorem cover240 (w : X → ℝ) (hw : w ∈ space vertices basis240) (hv : good w) : Located chart out240 w :=
  terminal vertices rows basis240 (![23,15,19] : Fin 3 → H) (by decide +kernel) w hw hv

def basis241 : Fin 3 → U := ![57,68,73]
def out241 : List (List U) := [List.ofFn basis241]
theorem cover241 (w : X → ℝ) (hw : w ∈ space vertices basis241) (hv : good w) : Located chart out241 w :=
  terminal vertices rows basis241 (![11,16,19] : Fin 3 → H) (by decide +kernel) w hw hv

def basis242 : Fin 3 → U := ![58,68,73]
def out242 : List (List U) := [List.ofFn basis242]
theorem cover242 (w : X → ℝ) (hw : w ∈ space vertices basis242) (hv : good w) : Located chart out242 w :=
  terminal vertices rows basis242 (![21,16,19] : Fin 3 → H) (by decide +kernel) w hw hv

def basis243 : Fin 3 → U := ![59,68,73]
def out243 : List (List U) := [List.ofFn basis243]
theorem cover243 (w : X → ℝ) (hw : w ∈ space vertices basis243) (hv : good w) : Located chart out243 w :=
  terminal vertices rows basis243 (![18,16,19] : Fin 3 → H) (by decide +kernel) w hw hv

def basis244 : Fin 3 → U := ![66,68,73]
def out244 : List (List U) := [List.ofFn basis244]
theorem cover244 (w : X → ℝ) (hw : w ∈ space vertices basis244) (hv : good w) : Located chart out244 w :=
  terminal vertices rows basis244 (![6,4,2] : Fin 3 → H) (by decide +kernel) w hw hv

def basis245 : Fin 3 → U := ![67,69,73]
def out245 : List (List U) := [List.ofFn basis245]
theorem cover245 (w : X → ℝ) (hw : w ∈ space vertices basis245) (hv : good w) : Located chart out245 w :=
  terminal vertices rows basis245 (![17,6,22] : Fin 3 → H) (by decide +kernel) w hw hv

def basis246 : Fin 3 → U := ![7,71,73]
def out246 : List (List U) := [List.ofFn basis246]
theorem cover246 (w : X → ℝ) (hw : w ∈ space vertices basis246) (hv : good w) : Located chart out246 w :=
  terminal vertices rows basis246 (![12,15,22] : Fin 3 → H) (by decide +kernel) w hw hv

def basis247 : Fin 3 → U := ![56,71,73]
def out247 : List (List U) := [List.ofFn basis247]
theorem cover247 (w : X → ℝ) (hw : w ∈ space vertices basis247) (hv : good w) : Located chart out247 w :=
  terminal vertices rows basis247 (![23,15,22] : Fin 3 → H) (by decide +kernel) w hw hv

def basis248 : Fin 3 → U := ![69,71,73]
def out248 : List (List U) := [List.ofFn basis248]
theorem cover248 (w : X → ℝ) (hw : w ∈ space vertices basis248) (hv : good w) : Located chart out248 w :=
  terminal vertices rows basis248 (![4,13,22] : Fin 3 → H) (by decide +kernel) w hw hv

def basis249 : Fin 3 → U := ![15,16,72]
def fs249 : Fin 4 → H := ![0,19,15,1]
def ix249 : Fin 4 → Fin 2 := ![0,0,0,1]
def cb249 : Fin 2 → Fin 2 → U := ![basis092,basis096]
def children249 : Fin 2 → List (List U) := ![out092,out096]
def dd249 : H → ℕ := ![1,1,1,1,1,1,1,5,1,5,1,1,1,1,1,1,1,1,1,1,1,1,1,1]
def du249 : H → Fin 4 → ℕ := ![![1,0,0,0],![0,0,0,1],![1,0,0,4],![0,0,0,1],![0,0,0,1],![1,0,0,1],![0,0,0,1],![0,1,0,5],![1,0,0,1],![0,0,1,10],![0,0,0,0],![0,0,0,0],![0,0,0,15],![0,0,0,15],![0,0,0,0],![0,0,1,0],![0,0,0,0],![0,0,0,0],![0,0,1,5],![0,1,0,0],![5,1,0,0],![0,0,0,0],![0,1,0,0],![0,0,0,0]]
def kd249 : Fin 2 → Fin 3 → ℕ := ![![1,1,2],![1,3,1]]
def ka249 : Fin 2 → Fin 3 → ℤ := ![![1,0,3],![1,3,0]]
def ku249 : Fin 2 → Fin 3 → Fin 2 → ℤ := ![![![0,0],![1,0],![-3,2]],![![0,0],![-2,2],![1,0]]]
def out249 : List (List U) := output (15 : U) children249
theorem cover249 (w : X → ℝ) (hw : w ∈ space vertices basis249) (hv : good w) : Located chart out249 w := by
  apply W160IntegerNode.internal vertices rows basis249 (15 : U) fs249 ix249 cb249 children249 1 (![1,0,0] : Fin 3 → ℤ) (by decide +kernel) (vertices_ok _) (by decide +kernel)
    dd249 du249 (by decide +kernel) kd249 ka249 ku249 (by decide +kernel) (by decide +kernel) _ w hw hv
  intro j
  fin_cases j
  · exact cover092
  · exact cover096

def basis250 : Fin 3 → U := ![39,72,73]
def out250 : List (List U) := [List.ofFn basis250]
theorem cover250 (w : X → ℝ) (hw : w ∈ space vertices basis250) (hv : good w) : Located chart out250 w :=
  terminal vertices rows basis250 (![1,15,19] : Fin 3 → H) (by decide +kernel) w hw hv

def basis251 : Fin 3 → U := ![68,72,73]
def out251 : List (List U) := [List.ofFn basis251]
theorem cover251 (w : X → ℝ) (hw : w ∈ space vertices basis251) (hv : good w) : Located chart out251 w :=
  terminal vertices rows basis251 (![3,15,19] : Fin 3 → H) (by decide +kernel) w hw hv

def basis252 : Fin 3 → U := ![11,18,61]
def fs252 : Fin 5 → H := ![0,3,16,21,10]
def ix252 : Fin 5 → Fin 3 := ![0,0,0,1,2]
def cb252 : Fin 3 → Fin 2 → U := ![basis054,basis099,basis100]
def children252 : Fin 3 → List (List U) := ![out054,out099,out100]
def dd252 : H → ℕ := ![1,15,15,1,15,15,15,15,15,15,1,1,1,1,1,3,1,1,1,1,1,1,1,1]
def du252 : H → Fin 5 → ℕ := ![![1,0,0,0,0],![0,0,1,0,1],![0,0,1,0,1],![0,1,0,0,0],![5,0,0,2,2],![0,0,1,0,1],![0,0,1,0,1],![0,0,1,0,1],![5,0,0,2,2],![15,0,1,0,1],![0,0,0,0,1],![0,0,0,0,0],![0,0,0,0,1],![0,0,0,0,0],![0,0,0,0,0],![10,0,0,1,1],![0,0,1,0,0],![5,0,0,0,0],![0,0,1,0,0],![0,0,0,0,0],![0,0,0,0,0],![0,0,0,1,0],![0,0,0,0,0],![0,0,0,0,0]]
def kd252 : Fin 3 → Fin 3 → ℕ := ![![1,1,1],![1,2,1],![1,2,2]]
def ka252 : Fin 3 → Fin 3 → ℤ := ![![1,0,0],![1,1,0],![1,2,1]]
def ku252 : Fin 3 → Fin 3 → Fin 2 → ℤ := ![![![0,0],![1,0],![0,1]],![![0,0],![2,-1],![1,0]],![![0,0],![-1,1],![-1,2]]]
def out252 : List (List U) := output (11 : U) children252
theorem cover252 (w : X → ℝ) (hw : w ∈ space vertices basis252) (hv : good w) : Located chart out252 w := by
  apply W160IntegerNode.internal vertices rows basis252 (11 : U) fs252 ix252 cb252 children252 1 (![1,0,0] : Fin 3 → ℤ) (by decide +kernel) (vertices_ok _) (by decide +kernel)
    dd252 du252 (by decide +kernel) kd252 ka252 ku252 (by decide +kernel) (by decide +kernel) _ w hw hv
  intro j
  fin_cases j
  · exact cover054
  · exact cover099
  · exact cover100

def basis253 : Fin 3 → U := ![9,15,68]
def fs253 : Fin 4 → H := ![0,1,22,12]
def ix253 : Fin 4 → Fin 2 := ![0,0,0,1]
def cb253 : Fin 2 → Fin 2 → U := ![basis097,basis101]
def children253 : Fin 2 → List (List U) := ![out097,out101]
def dd253 : H → ℕ := ![1,1,5,15,15,1,1,15,1,5,1,1,1,1,1,1,1,1,1,1,1,1,1,1]
def du253 : H → Fin 4 → ℕ := ![![1,0,0,0],![0,1,0,0],![0,5,0,1],![5,0,2,1],![5,0,2,1],![0,1,0,0],![0,1,0,0],![5,0,2,1],![0,1,0,0],![5,5,0,1],![0,0,0,0],![0,0,0,0],![0,0,0,1],![0,0,0,1],![0,0,0,0],![0,10,0,0],![5,0,0,0],![5,0,1,0],![0,15,0,0],![0,0,0,0],![0,0,0,0],![0,0,0,0],![0,0,1,0],![0,0,0,0]]
def kd253 : Fin 2 → Fin 3 → ℕ := ![![1,1,1],![1,1,1]]
def ka253 : Fin 2 → Fin 3 → ℤ := ![![1,0,1],![1,1,0]]
def ku253 : Fin 2 → Fin 3 → Fin 2 → ℤ := ![![![0,0],![1,0],![-1,1]],![![0,0],![-1,1],![1,0]]]
def out253 : List (List U) := output (9 : U) children253
theorem cover253 (w : X → ℝ) (hw : w ∈ space vertices basis253) (hv : good w) : Located chart out253 w := by
  apply W160IntegerNode.internal vertices rows basis253 (9 : U) fs253 ix253 cb253 children253 1 (![1,0,0] : Fin 3 → ℤ) (by decide +kernel) (vertices_ok _) (by decide +kernel)
    dd253 du253 (by decide +kernel) kd253 ka253 ku253 (by decide +kernel) (by decide +kernel) _ w hw hv
  intro j
  fin_cases j
  · exact cover097
  · exact cover101

def basis254 : Fin 3 → U := ![19,61,68]
def fs254 : Fin 4 → H := ![3,15,22,10]
def ix254 : Fin 4 → Fin 2 := ![0,0,0,1]
def cb254 : Fin 2 → Fin 2 → U := ![basis099,basis101]
def children254 : Fin 2 → List (List U) := ![out099,out101]
def dd254 : H → ℕ := ![5,10,10,1,5,10,10,5,10,10,1,1,1,1,1,1,1,2,2,1,1,1,1,1]
def du254 : H → Fin 4 → ℕ := ![![5,1,0,0],![0,1,0,1],![0,1,0,1],![1,0,0,0],![5,0,0,1],![0,1,0,1],![0,1,0,1],![5,0,0,1],![0,1,0,1],![10,3,0,1],![0,0,0,1],![0,0,0,0],![0,0,0,1],![0,0,0,0],![0,0,0,0],![0,1,0,0],![5,1,0,1],![20,1,0,1],![0,3,0,1],![0,0,0,0],![0,0,0,0],![0,0,0,0],![0,0,1,0],![0,0,0,0]]
def kd254 : Fin 2 → Fin 3 → ℕ := ![![1,1,1],![1,4,1]]
def ka254 : Fin 2 → Fin 3 → ℤ := ![![1,0,2],![1,2,0]]
def ku254 : Fin 2 → Fin 3 → Fin 2 → ℤ := ![![![0,0],![1,0],![-4,3]],![![0,0],![-1,3],![1,0]]]
def out254 : List (List U) := output (19 : U) children254
theorem cover254 (w : X → ℝ) (hw : w ∈ space vertices basis254) (hv : good w) : Located chart out254 w := by
  apply W160IntegerNode.internal vertices rows basis254 (19 : U) fs254 ix254 cb254 children254 1 (![1,0,0] : Fin 3 → ℤ) (by decide +kernel) (vertices_ok _) (by decide +kernel)
    dd254 du254 (by decide +kernel) kd254 ka254 ku254 (by decide +kernel) (by decide +kernel) _ w hw hv
  intro j
  fin_cases j
  · exact cover099
  · exact cover101

def basis255 : Fin 3 → U := ![67,68,74]
def out255 : List (List U) := [List.ofFn basis255]
theorem cover255 (w : X → ℝ) (hw : w ∈ space vertices basis255) (hv : good w) : Located chart out255 w :=
  terminal vertices rows basis255 (![21,22,1] : Fin 3 → H) (by decide +kernel) w hw hv

def basis256 : Fin 3 → U := ![15,47,70]
def fs256 : Fin 4 → H := ![16,1,11,12]
def ix256 : Fin 4 → Fin 2 := ![0,0,0,1]
def cb256 : Fin 2 → Fin 2 → U := ![basis075,basis102]
def children256 : Fin 2 → List (List U) := ![out075,out102]
def dd256 : H → ℕ := ![5,1,15,15,15,15,15,15,15,15,1,1,1,1,1,3,1,1,1,1,1,1,1,1]
def du256 : H → Fin 4 → ℕ := ![![1,0,1,0],![0,1,0,0],![1,0,1,4],![1,0,4,1],![1,0,1,1],![1,0,1,1],![1,0,1,1],![1,0,1,1],![1,0,1,1],![4,0,4,4],![0,0,0,0],![0,0,1,0],![0,0,0,1],![0,0,1,1],![0,0,0,0],![2,0,2,2],![1,0,0,0],![1,0,1,0],![1,0,0,1],![0,0,0,0],![0,0,0,0],![0,0,0,0],![0,0,0,0],![0,0,0,0]]
def kd256 : Fin 2 → Fin 3 → ℕ := ![![1,1,1],![1,3,1]]
def ka256 : Fin 2 → Fin 3 → ℤ := ![![1,0,0],![1,2,0]]
def ku256 : Fin 2 → Fin 3 → Fin 2 → ℤ := ![![![0,0],![1,0],![0,1]],![![0,0],![3,-2],![1,0]]]
def out256 : List (List U) := output (15 : U) children256
theorem cover256 (w : X → ℝ) (hw : w ∈ space vertices basis256) (hv : good w) : Located chart out256 w := by
  apply W160IntegerNode.internal vertices rows basis256 (15 : U) fs256 ix256 cb256 children256 1 (![1,0,0] : Fin 3 → ℤ) (by decide +kernel) (vertices_ok _) (by decide +kernel)
    dd256 du256 (by decide +kernel) kd256 ka256 ku256 (by decide +kernel) (by decide +kernel) _ w hw hv
  intro j
  fin_cases j
  · exact cover075
  · exact cover102

def basis257 : Fin 3 → U := ![43,48,70]
def fs257 : Fin 4 → H := ![15,1,11,14]
def ix257 : Fin 4 → Fin 2 := ![0,0,0,1]
def cb257 : Fin 2 → Fin 2 → U := ![basis098,basis102]
def children257 : Fin 2 → List (List U) := ![out098,out102]
def dd257 : H → ℕ := ![10,1,10,10,10,10,10,10,10,5,1,1,1,1,1,1,1,2,1,1,1,1,1,1]
def du257 : H → Fin 4 → ℕ := ![![3,0,0,1],![0,1,0,0],![1,0,0,1],![1,0,2,1],![1,0,0,1],![1,0,0,1],![1,0,0,1],![1,0,0,1],![1,0,0,1],![2,0,0,2],![0,0,0,0],![0,0,1,0],![0,0,0,0],![0,0,1,0],![0,0,0,1],![1,0,0,0],![1,5,0,0],![3,0,0,3],![1,5,0,0],![0,0,0,0],![0,0,0,0],![0,0,0,0],![0,0,0,0],![0,0,0,0]]
def kd257 : Fin 2 → Fin 3 → ℕ := ![![1,1,3],![1,1,1]]
def ka257 : Fin 2 → Fin 3 → ℤ := ![![1,0,1],![1,1,0]]
def ku257 : Fin 2 → Fin 3 → Fin 2 → ℤ := ![![![0,0],![1,0],![-1,3]],![![0,0],![-3,3],![1,0]]]
def out257 : List (List U) := output (43 : U) children257
theorem cover257 (w : X → ℝ) (hw : w ∈ space vertices basis257) (hv : good w) : Located chart out257 w := by
  apply W160IntegerNode.internal vertices rows basis257 (43 : U) fs257 ix257 cb257 children257 1 (![1,0,0] : Fin 3 → ℤ) (by decide +kernel) (vertices_ok _) (by decide +kernel)
    dd257 du257 (by decide +kernel) kd257 ka257 ku257 (by decide +kernel) (by decide +kernel) _ w hw hv
  intro j
  fin_cases j
  · exact cover098
  · exact cover102

def basis258 : Fin 3 → U := ![68,70,74]
def out258 : List (List U) := [List.ofFn basis258]
theorem cover258 (w : X → ℝ) (hw : w ∈ space vertices basis258) (hv : good w) : Located chart out258 w :=
  terminal vertices rows basis258 (![22,11,1] : Fin 3 → H) (by decide +kernel) w hw hv

def basis259 : Fin 3 → U := ![11,31,49]
def fs259 : Fin 4 → H := ![0,15,14,10]
def ix259 : Fin 4 → Fin 2 := ![0,0,0,1]
def cb259 : Fin 2 → Fin 2 → U := ![basis036,basis104]
def children259 : Fin 2 → List (List U) := ![out036,out104]
def dd259 : H → ℕ := ![1,15,15,15,15,15,15,15,15,15,1,1,1,1,1,1,1,1,1,1,1,1,1,1]
def du259 : H → Fin 4 → ℕ := ![![1,0,0,0],![5,0,4,1],![5,0,1,1],![5,0,1,1],![5,0,1,4],![5,0,1,1],![5,0,1,1],![5,0,1,1],![20,0,4,4],![5,0,1,1],![0,0,0,1],![0,0,0,0],![0,0,0,1],![0,0,0,0],![0,0,1,0],![0,1,0,0],![0,0,0,0],![0,0,0,0],![0,0,0,0],![5,0,1,0],![5,0,1,0],![5,0,1,1],![0,0,0,0],![0,0,0,0]]
def kd259 : Fin 2 → Fin 3 → ℕ := ![![1,1,1],![1,3,1]]
def ka259 : Fin 2 → Fin 3 → ℤ := ![![1,0,0],![1,1,0]]
def ku259 : Fin 2 → Fin 3 → Fin 2 → ℤ := ![![![0,0],![1,0],![0,1]],![![0,0],![3,-1],![1,0]]]
def out259 : List (List U) := output (11 : U) children259
theorem cover259 (w : X → ℝ) (hw : w ∈ space vertices basis259) (hv : good w) : Located chart out259 w := by
  apply W160IntegerNode.internal vertices rows basis259 (11 : U) fs259 ix259 cb259 children259 1 (![1,0,0] : Fin 3 → ℤ) (by decide +kernel) (vertices_ok _) (by decide +kernel)
    dd259 du259 (by decide +kernel) kd259 ka259 ku259 (by decide +kernel) (by decide +kernel) _ w hw hv
  intro j
  fin_cases j
  · exact cover036
  · exact cover104

def basis260 : Fin 3 → U := ![11,20,63]
def fs260 : Fin 4 → H := ![0,5,13,10]
def ix260 : Fin 4 → Fin 2 := ![0,0,0,1]
def cb260 : Fin 2 → Fin 2 → U := ![basis058,basis105]
def children260 : Fin 2 → List (List U) := ![out058,out105]
def dd260 : H → ℕ := ![1,15,15,15,15,1,15,15,15,15,1,1,1,1,1,3,1,1,1,1,1,1,1,1]
def du260 : H → Fin 4 → ℕ := ![![1,0,0,0],![5,0,2,1],![5,0,2,1],![5,0,2,1],![5,0,2,4],![0,1,0,0],![5,0,2,1],![5,0,2,1],![20,0,2,4],![5,0,2,1],![0,0,0,1],![0,0,0,0],![0,0,1,1],![0,0,1,0],![0,0,0,0],![10,0,1,2],![0,0,0,0],![0,0,0,0],![0,0,0,0],![5,0,1,0],![5,0,0,0],![5,0,1,1],![0,0,0,0],![0,0,0,0]]
def kd260 : Fin 2 → Fin 3 → ℕ := ![![1,1,1],![1,2,1]]
def ka260 : Fin 2 → Fin 3 → ℤ := ![![1,0,0],![1,1,0]]
def ku260 : Fin 2 → Fin 3 → Fin 2 → ℤ := ![![![0,0],![1,0],![0,1]],![![0,0],![2,-1],![1,0]]]
def out260 : List (List U) := output (11 : U) children260
theorem cover260 (w : X → ℝ) (hw : w ∈ space vertices basis260) (hv : good w) : Located chart out260 w := by
  apply W160IntegerNode.internal vertices rows basis260 (11 : U) fs260 ix260 cb260 children260 1 (![1,0,0] : Fin 3 → ℤ) (by decide +kernel) (vertices_ok _) (by decide +kernel)
    dd260 du260 (by decide +kernel) kd260 ka260 ku260 (by decide +kernel) (by decide +kernel) _ w hw hv
  intro j
  fin_cases j
  · exact cover058
  · exact cover105

def basis261 : Fin 3 → U := ![33,49,63]
def fs261 : Fin 4 → H := ![15,5,12,14]
def ix261 : Fin 4 → Fin 2 := ![0,0,0,1]
def cb261 : Fin 2 → Fin 2 → U := ![basis104,basis105]
def children261 : Fin 2 → List (List U) := ![out104,out105]
def dd261 : H → ℕ := ![5,10,10,10,10,1,10,10,5,10,1,1,1,1,1,1,1,1,1,2,1,2,1,1]
def du261 : H → Fin 4 → ℕ := ![![1,5,0,0],![1,0,1,3],![1,0,1,1],![1,0,1,1],![1,0,1,1],![0,1,0,0],![1,0,1,1],![1,0,1,1],![2,0,0,2],![1,0,1,1],![0,0,0,0],![0,0,0,0],![0,0,1,0],![0,0,1,0],![0,0,0,1],![1,0,0,0],![0,0,0,0],![0,0,0,0],![0,0,0,0],![3,0,1,3],![1,5,0,1],![3,0,1,3],![0,0,0,0],![0,0,0,0]]
def kd261 : Fin 2 → Fin 3 → ℕ := ![![1,1,4],![1,3,1]]
def ka261 : Fin 2 → Fin 3 → ℤ := ![![1,0,4],![1,4,0]]
def ku261 : Fin 2 → Fin 3 → Fin 2 → ℤ := ![![![0,0],![1,0],![-3,3]],![![0,0],![-4,3],![1,0]]]
def out261 : List (List U) := output (33 : U) children261
theorem cover261 (w : X → ℝ) (hw : w ∈ space vertices basis261) (hv : good w) : Located chart out261 w := by
  apply W160IntegerNode.internal vertices rows basis261 (33 : U) fs261 ix261 cb261 children261 1 (![1,0,0] : Fin 3 → ℤ) (by decide +kernel) (vertices_ok _) (by decide +kernel)
    dd261 du261 (by decide +kernel) kd261 ka261 ku261 (by decide +kernel) (by decide +kernel) _ w hw hv
  intro j
  fin_cases j
  · exact cover104
  · exact cover105

def basis262 : Fin 3 → U := ![11,42,69]
def fs262 : Fin 4 → H := ![19,1,11,12]
def ix262 : Fin 4 → Fin 2 := ![0,0,0,1]
def cb262 : Fin 2 → Fin 2 → U := ![basis074,basis106]
def children262 : Fin 2 → List (List U) := ![out074,out106]
def dd262 : H → ℕ := ![5,1,15,15,15,15,15,15,15,15,1,1,1,1,1,3,1,1,1,1,1,1,1,1]
def du262 : H → Fin 4 → ℕ := ![![1,0,1,0],![0,1,0,0],![1,0,1,1],![1,0,1,1],![1,0,1,4],![1,0,4,1],![1,0,1,1],![1,0,1,1],![4,0,4,4],![1,0,1,1],![0,0,1,1],![0,0,1,0],![0,0,0,1],![0,0,0,0],![0,0,0,0],![2,0,2,2],![0,0,0,0],![0,0,0,0],![0,0,0,0],![1,0,0,0],![1,0,1,0],![1,0,0,1],![0,0,0,0],![0,0,0,0]]
def kd262 : Fin 2 → Fin 3 → ℕ := ![![1,1,1],![1,3,1]]
def ka262 : Fin 2 → Fin 3 → ℤ := ![![1,0,0],![1,2,0]]
def ku262 : Fin 2 → Fin 3 → Fin 2 → ℤ := ![![![0,0],![1,0],![0,1]],![![0,0],![3,-2],![1,0]]]
def out262 : List (List U) := output (11 : U) children262
theorem cover262 (w : X → ℝ) (hw : w ∈ space vertices basis262) (hv : good w) : Located chart out262 w := by
  apply W160IntegerNode.internal vertices rows basis262 (11 : U) fs262 ix262 cb262 children262 1 (![1,0,0] : Fin 3 → ℤ) (by decide +kernel) (vertices_ok _) (by decide +kernel)
    dd262 du262 (by decide +kernel) kd262 ka262 ku262 (by decide +kernel) (by decide +kernel) _ w hw hv
  intro j
  fin_cases j
  · exact cover074
  · exact cover106

def basis263 : Fin 3 → U := ![40,49,69]
def fs263 : Fin 4 → H := ![15,1,10,14]
def ix263 : Fin 4 → Fin 2 := ![0,0,0,1]
def cb263 : Fin 2 → Fin 2 → U := ![basis104,basis106]
def children263 : Fin 2 → List (List U) := ![out104,out106]
def dd263 : H → ℕ := ![10,1,10,10,10,10,10,10,5,10,1,1,1,1,1,1,1,1,1,1,2,1,1,1]
def du263 : H → Fin 4 → ℕ := ![![3,0,0,1],![0,1,0,0],![1,0,0,1],![1,0,0,1],![1,0,0,1],![1,0,2,1],![1,0,0,1],![1,0,0,1],![2,0,0,2],![1,0,0,1],![0,0,1,0],![0,0,1,0],![0,0,0,0],![0,0,0,0],![0,0,0,1],![1,0,0,0],![0,0,0,0],![0,0,0,0],![0,0,0,0],![1,5,0,0],![3,0,0,3],![1,5,0,0],![0,0,0,0],![0,0,0,0]]
def kd263 : Fin 2 → Fin 3 → ℕ := ![![1,1,3],![1,1,1]]
def ka263 : Fin 2 → Fin 3 → ℤ := ![![1,0,1],![1,1,0]]
def ku263 : Fin 2 → Fin 3 → Fin 2 → ℤ := ![![![0,0],![1,0],![-1,3]],![![0,0],![-3,3],![1,0]]]
def out263 : List (List U) := output (40 : U) children263
theorem cover263 (w : X → ℝ) (hw : w ∈ space vertices basis263) (hv : good w) : Located chart out263 w := by
  apply W160IntegerNode.internal vertices rows basis263 (40 : U) fs263 ix263 cb263 children263 1 (![1,0,0] : Fin 3 → ℤ) (by decide +kernel) (vertices_ok _) (by decide +kernel)
    dd263 du263 (by decide +kernel) kd263 ka263 ku263 (by decide +kernel) (by decide +kernel) _ w hw hv
  intro j
  fin_cases j
  · exact cover104
  · exact cover106

def basis264 : Fin 3 → U := ![49,62,71]
def fs264 : Fin 4 → H := ![15,4,11,14]
def ix264 : Fin 4 → Fin 2 := ![0,0,0,1]
def cb264 : Fin 2 → Fin 2 → U := ![basis081,basis107]
def children264 : Fin 2 → List (List U) := ![out081,out107]
def dd264 : H → ℕ := ![10,5,10,10,1,10,10,10,5,10,1,1,1,1,1,1,1,1,1,2,2,1,1,1]
def du264 : H → Fin 4 → ℕ := ![![3,0,1,1],![0,5,0,1],![1,0,1,1],![1,0,1,1],![0,1,0,0],![1,0,1,1],![1,0,1,1],![1,0,1,1],![2,0,0,2],![1,0,1,1],![0,0,0,0],![0,0,1,0],![0,0,0,0],![0,0,1,0],![0,0,0,1],![1,0,0,0],![0,0,0,0],![0,0,0,0],![0,0,0,0],![3,0,1,3],![3,0,1,3],![1,5,0,1],![0,0,0,0],![0,0,0,0]]
def kd264 : Fin 2 → Fin 3 → ℕ := ![![1,1,1],![1,4,1]]
def ka264 : Fin 2 → Fin 3 → ℤ := ![![1,0,0],![1,3,0]]
def ku264 : Fin 2 → Fin 3 → Fin 2 → ℤ := ![![![0,0],![1,0],![0,1]],![![0,0],![4,-3],![1,0]]]
def out264 : List (List U) := output (49 : U) children264
theorem cover264 (w : X → ℝ) (hw : w ∈ space vertices basis264) (hv : good w) : Located chart out264 w := by
  apply W160IntegerNode.internal vertices rows basis264 (49 : U) fs264 ix264 cb264 children264 1 (![1,0,0] : Fin 3 → ℤ) (by decide +kernel) (vertices_ok _) (by decide +kernel)
    dd264 du264 (by decide +kernel) kd264 ka264 ku264 (by decide +kernel) (by decide +kernel) _ w hw hv
  intro j
  fin_cases j
  · exact cover081
  · exact cover107

def basis265 : Fin 3 → U := ![15,24,63]
def fs265 : Fin 5 → H := ![0,5,19,18,12]
def ix265 : Fin 5 → Fin 3 := ![0,0,0,1,2]
def cb265 : Fin 3 → Fin 2 → U := ![basis059,basis105,basis108]
def children265 : Fin 3 → List (List U) := ![out059,out105,out108]
def dd265 : H → ℕ := ![1,15,15,15,15,1,15,15,15,15,1,1,1,1,1,3,1,1,1,1,1,1,1,1]
def du265 : H → Fin 5 → ℕ := ![![1,0,0,0,0],![0,0,1,0,1],![5,0,0,2,2],![0,0,1,0,1],![0,0,1,0,1],![0,1,0,0,0],![0,0,1,0,1],![0,0,1,0,1],![15,0,1,0,1],![5,0,0,2,2],![0,0,0,0,0],![0,0,0,0,0],![0,0,0,0,1],![0,0,0,0,1],![0,0,0,0,0],![10,0,0,1,1],![0,0,0,0,0],![0,0,0,0,0],![0,0,0,1,0],![0,0,1,0,0],![5,0,0,0,0],![0,0,1,0,0],![0,0,0,0,0],![0,0,0,0,0]]
def kd265 : Fin 3 → Fin 3 → ℕ := ![![1,1,1],![1,2,1],![1,2,2]]
def ka265 : Fin 3 → Fin 3 → ℤ := ![![1,0,0],![1,1,0],![1,2,1]]
def ku265 : Fin 3 → Fin 3 → Fin 2 → ℤ := ![![![0,0],![1,0],![0,1]],![![0,0],![2,-1],![1,0]],![![0,0],![-1,1],![-1,2]]]
def out265 : List (List U) := output (15 : U) children265
theorem cover265 (w : X → ℝ) (hw : w ∈ space vertices basis265) (hv : good w) : Located chart out265 w := by
  apply W160IntegerNode.internal vertices rows basis265 (15 : U) fs265 ix265 cb265 children265 1 (![1,0,0] : Fin 3 → ℤ) (by decide +kernel) (vertices_ok _) (by decide +kernel)
    dd265 du265 (by decide +kernel) kd265 ka265 ku265 (by decide +kernel) (by decide +kernel) _ w hw hv
  intro j
  fin_cases j
  · exact cover059
  · exact cover105
  · exact cover108

def basis266 : Fin 3 → U := ![5,11,73]
def fs266 : Fin 4 → H := ![0,1,22,10]
def ix266 : Fin 4 → Fin 2 := ![0,0,0,1]
def cb266 : Fin 2 → Fin 2 → U := ![basis103,basis109]
def children266 : Fin 2 → List (List U) := ![out103,out109]
def dd266 : H → ℕ := ![1,1,15,1,5,15,1,15,5,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]
def du266 : H → Fin 4 → ℕ := ![![1,0,0,0],![0,1,0,0],![5,0,2,1],![0,1,0,0],![0,5,0,1],![5,0,2,1],![0,1,0,0],![5,0,2,1],![5,5,0,1],![0,1,0,0],![0,0,0,1],![0,0,0,0],![0,0,0,1],![0,0,0,0],![0,0,0,0],![0,10,0,0],![0,0,0,0],![0,0,0,0],![0,0,0,0],![5,0,0,0],![5,0,1,0],![0,15,0,0],![0,0,1,0],![0,0,0,0]]
def kd266 : Fin 2 → Fin 3 → ℕ := ![![1,1,1],![1,1,1]]
def ka266 : Fin 2 → Fin 3 → ℤ := ![![1,0,1],![1,1,0]]
def ku266 : Fin 2 → Fin 3 → Fin 2 → ℤ := ![![![0,0],![1,0],![-1,1]],![![0,0],![-1,1],![1,0]]]
def out266 : List (List U) := output (5 : U) children266
theorem cover266 (w : X → ℝ) (hw : w ∈ space vertices basis266) (hv : good w) : Located chart out266 w := by
  apply W160IntegerNode.internal vertices rows basis266 (5 : U) fs266 ix266 cb266 children266 1 (![1,0,0] : Fin 3 → ℤ) (by decide +kernel) (vertices_ok _) (by decide +kernel)
    dd266 du266 (by decide +kernel) kd266 ka266 ku266 (by decide +kernel) (by decide +kernel) _ w hw hv
  intro j
  fin_cases j
  · exact cover103
  · exact cover109

def basis267 : Fin 3 → U := ![25,63,73]
def fs267 : Fin 4 → H := ![5,15,22,12]
def ix267 : Fin 4 → Fin 2 := ![0,0,0,1]
def cb267 : Fin 2 → Fin 2 → U := ![basis105,basis109]
def children267 : Fin 2 → List (List U) := ![out105,out109]
def dd267 : H → ℕ := ![5,10,5,10,10,1,10,5,10,10,1,1,1,1,1,1,1,1,1,1,2,2,1,1]
def du267 : H → Fin 4 → ℕ := ![![5,1,0,0],![0,1,0,1],![5,0,0,1],![0,1,0,1],![0,1,0,1],![1,0,0,0],![0,1,0,1],![5,0,0,1],![10,3,0,1],![0,1,0,1],![0,0,0,0],![0,0,0,0],![0,0,0,1],![0,0,0,1],![0,0,0,0],![0,1,0,0],![0,0,0,0],![0,0,0,0],![0,0,0,0],![5,1,0,1],![20,1,0,1],![0,3,0,1],![0,0,1,0],![0,0,0,0]]
def kd267 : Fin 2 → Fin 3 → ℕ := ![![1,1,1],![1,4,1]]
def ka267 : Fin 2 → Fin 3 → ℤ := ![![1,0,2],![1,2,0]]
def ku267 : Fin 2 → Fin 3 → Fin 2 → ℤ := ![![![0,0],![1,0],![-4,3]],![![0,0],![-1,3],![1,0]]]
def out267 : List (List U) := output (25 : U) children267
theorem cover267 (w : X → ℝ) (hw : w ∈ space vertices basis267) (hv : good w) : Located chart out267 w := by
  apply W160IntegerNode.internal vertices rows basis267 (25 : U) fs267 ix267 cb267 children267 1 (![1,0,0] : Fin 3 → ℤ) (by decide +kernel) (vertices_ok _) (by decide +kernel)
    dd267 du267 (by decide +kernel) kd267 ka267 ku267 (by decide +kernel) (by decide +kernel) _ w hw hv
  intro j
  fin_cases j
  · exact cover105
  · exact cover109

def basis268 : Fin 3 → U := ![69,73,75]
def out268 : List (List U) := [List.ofFn basis268]
theorem cover268 (w : X → ℝ) (hw : w ∈ space vertices basis268) (hv : good w) : Located chart out268 w :=
  terminal vertices rows basis268 (![10,22,1] : Fin 3 → H) (by decide +kernel) w hw hv

def basis269 : Fin 3 → U := ![72,73,75]
def out269 : List (List U) := [List.ofFn basis269]
theorem cover269 (w : X → ℝ) (hw : w ∈ space vertices basis269) (hv : good w) : Located chart out269 w :=
  terminal vertices rows basis269 (![18,22,1] : Fin 3 → H) (by decide +kernel) w hw hv

def basis270 : Fin 3 → U := ![28,35,76]
def out270 : List (List U) := [List.ofFn basis270]
theorem cover270 (w : X → ℝ) (hw : w ∈ space vertices basis270) (hv : good w) : Located chart out270 w :=
  terminal vertices rows basis270 (![4,2,0] : Fin 3 → H) (by decide +kernel) w hw hv

def basis271 : Fin 3 → U := ![34,35,48]
def fs271 : Fin 4 → H := ![0,19,3,12]
def ix271 : Fin 4 → Fin 2 := ![0,0,0,1]
def cb271 : Fin 2 → Fin 2 → U := ![basis111,basis112]
def children271 : Fin 2 → List (List U) := ![out111,out112]
def dd271 : H → ℕ := ![1,5,5,1,1,1,5,5,1,5,1,1,1,1,1,1,1,1,1,1,1,1,1,1]
def du271 : H → Fin 4 → ℕ := ![![1,0,0,0],![5,0,10,1],![0,0,5,1],![0,0,1,0],![0,0,1,0],![0,0,1,0],![5,0,0,1],![5,0,0,1],![0,0,1,0],![5,0,15,1],![0,0,0,0],![0,0,0,0],![0,0,0,1],![0,0,0,1],![0,0,10,0],![0,0,0,0],![10,0,5,1],![5,0,10,0],![5,0,10,1],![0,1,0,0],![0,0,0,0],![0,0,0,0],![0,0,0,0],![0,0,0,0]]
def kd271 : Fin 2 → Fin 3 → ℕ := ![![1,1,3],![1,1,1]]
def ka271 : Fin 2 → Fin 3 → ℤ := ![![1,0,3],![1,3,0]]
def ku271 : Fin 2 → Fin 3 → Fin 2 → ℤ := ![![![0,0],![1,0],![-1,1]],![![0,0],![-3,1],![1,0]]]
def out271 : List (List U) := output (34 : U) children271
theorem cover271 (w : X → ℝ) (hw : w ∈ space vertices basis271) (hv : good w) : Located chart out271 w := by
  apply W160IntegerNode.internal vertices rows basis271 (34 : U) fs271 ix271 cb271 children271 1 (![1,0,0] : Fin 3 → ℤ) (by decide +kernel) (vertices_ok _) (by decide +kernel)
    dd271 du271 (by decide +kernel) kd271 ka271 ku271 (by decide +kernel) (by decide +kernel) _ w hw hv
  intro j
  fin_cases j
  · exact cover111
  · exact cover112

def basis272 : Fin 3 → U := ![48,60,76]
def out272 : List (List U) := [List.ofFn basis272]
theorem cover272 (w : X → ℝ) (hw : w ∈ space vertices basis272) (hv : good w) : Located chart out272 w :=
  terminal vertices rows basis272 (![2,10,19] : Fin 3 → H) (by decide +kernel) w hw hv

def basis273 : Fin 3 → U := ![18,28,61]
def fs273 : Fin 4 → H := ![0,19,2,21]
def ix273 : Fin 4 → Fin 2 := ![0,0,0,1]
def cb273 : Fin 2 → Fin 2 → U := ![basis110,basis114]
def children273 : Fin 2 → List (List U) := ![out110,out114]
def dd273 : H → ℕ := ![1,5,1,1,5,1,5,5,5,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]
def du273 : H → Fin 4 → ℕ := ![![1,0,0,0],![5,0,0,1],![0,0,1,0],![0,0,0,0],![0,0,5,1],![0,0,1,0],![5,0,0,1],![5,0,0,1],![0,0,5,1],![1,0,1,0],![0,0,5,1],![0,0,0,0],![0,0,5,1],![0,0,0,0],![0,0,0,0],![0,0,5,0],![10,0,0,1],![5,0,0,0],![5,0,5,0],![0,1,0,0],![0,0,0,0],![0,0,0,1],![0,0,0,0],![0,0,0,0]]
def kd273 : Fin 2 → Fin 3 → ℕ := ![![1,1,2],![1,1,1]]
def ka273 : Fin 2 → Fin 3 → ℤ := ![![1,0,2],![1,2,0]]
def ku273 : Fin 2 → Fin 3 → Fin 2 → ℤ := ![![![0,0],![1,0],![-1,1]],![![0,0],![-2,1],![1,0]]]
def out273 : List (List U) := output (18 : U) children273
theorem cover273 (w : X → ℝ) (hw : w ∈ space vertices basis273) (hv : good w) : Located chart out273 w := by
  apply W160IntegerNode.internal vertices rows basis273 (18 : U) fs273 ix273 cb273 children273 1 (![1,0,0] : Fin 3 → ℤ) (by decide +kernel) (vertices_ok _) (by decide +kernel)
    dd273 du273 (by decide +kernel) kd273 ka273 ku273 (by decide +kernel) (by decide +kernel) _ w hw hv
  intro j
  fin_cases j
  · exact cover110
  · exact cover114

def basis274 : Fin 3 → U := ![23,35,61]
def fs274 : Fin 4 → H := ![0,19,4,13]
def ix274 : Fin 4 → Fin 2 := ![0,0,0,1]
def cb274 : Fin 2 → Fin 2 → U := ![basis111,basis114]
def children274 : Fin 2 → List (List U) := ![out111,out114]
def dd274 : H → ℕ := ![1,5,5,1,1,1,5,5,1,5,1,1,1,1,1,1,1,1,1,1,1,1,1,1]
def du274 : H → Fin 4 → ℕ := ![![1,0,0,0],![5,0,0,1],![0,0,5,1],![0,0,0,0],![0,0,1,0],![0,0,1,0],![5,0,0,1],![5,0,0,1],![0,0,1,0],![5,0,5,1],![0,0,5,0],![0,0,0,0],![0,0,5,1],![0,0,0,1],![0,0,0,0],![0,0,5,0],![10,0,0,1],![5,0,0,0],![5,0,5,1],![0,1,0,0],![0,0,0,0],![0,0,0,0],![0,0,0,0],![0,0,0,0]]
def kd274 : Fin 2 → Fin 3 → ℕ := ![![1,1,2],![1,1,1]]
def ka274 : Fin 2 → Fin 3 → ℤ := ![![1,0,2],![1,2,0]]
def ku274 : Fin 2 → Fin 3 → Fin 2 → ℤ := ![![![0,0],![1,0],![-1,1]],![![0,0],![-2,1],![1,0]]]
def out274 : List (List U) := output (23 : U) children274
theorem cover274 (w : X → ℝ) (hw : w ∈ space vertices basis274) (hv : good w) : Located chart out274 w := by
  apply W160IntegerNode.internal vertices rows basis274 (23 : U) fs274 ix274 cb274 children274 1 (![1,0,0] : Fin 3 → ℤ) (by decide +kernel) (vertices_ok _) (by decide +kernel)
    dd274 du274 (by decide +kernel) kd274 ka274 ku274 (by decide +kernel) (by decide +kernel) _ w hw hv
  intro j
  fin_cases j
  · exact cover111
  · exact cover114

def basis275 : Fin 3 → U := ![7,35,66]
def fs275 : Fin 4 → H := ![0,1,3,2]
def ix275 : Fin 4 → Fin 2 := ![0,0,0,1]
def cb275 : Fin 2 → Fin 2 → U := ![basis111,basis115]
def children275 : Fin 2 → List (List U) := ![out111,out115]
def dd275 : H → ℕ := ![1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]
def du275 : H → Fin 4 → ℕ := ![![1,0,0,0],![0,1,0,0],![0,0,0,1],![0,0,1,0],![0,0,0,0],![0,0,0,0],![1,0,0,1],![1,0,0,1],![0,0,0,0],![1,0,0,1],![0,0,0,0],![0,0,5,0],![0,0,0,5],![0,0,5,5],![0,0,0,0],![0,0,0,0],![5,5,0,0],![5,0,0,0],![0,5,0,0],![5,0,0,5],![0,0,0,0],![0,0,0,0],![0,0,0,0],![0,0,0,0]]
def kd275 : Fin 2 → Fin 3 → ℕ := ![![1,1,1],![1,1,1]]
def ka275 : Fin 2 → Fin 3 → ℤ := ![![1,0,1],![1,1,0]]
def ku275 : Fin 2 → Fin 3 → Fin 2 → ℤ := ![![![0,0],![1,0],![-1,1]],![![0,0],![-1,1],![1,0]]]
def out275 : List (List U) := output (7 : U) children275
theorem cover275 (w : X → ℝ) (hw : w ∈ space vertices basis275) (hv : good w) : Located chart out275 w := by
  apply W160IntegerNode.internal vertices rows basis275 (7 : U) fs275 ix275 cb275 children275 1 (![1,0,0] : Fin 3 → ℤ) (by decide +kernel) (vertices_ok _) (by decide +kernel)
    dd275 du275 (by decide +kernel) kd275 ka275 ku275 (by decide +kernel) (by decide +kernel) _ w hw hv
  intro j
  fin_cases j
  · exact cover111
  · exact cover115

def basis276 : Fin 3 → U := ![52,60,66]
def fs276 : Fin 4 → H := ![19,1,13,4]
def ix276 : Fin 4 → Fin 2 := ![0,0,0,1]
def cb276 : Fin 2 → Fin 2 → U := ![basis113,basis115]
def children276 : Fin 2 → List (List U) := ![out113,out115]
def dd276 : H → ℕ := ![5,1,1,5,1,1,5,5,1,5,1,1,1,1,1,1,1,1,1,1,1,1,1,1]
def du276 : H → Fin 4 → ℕ := ![![1,0,0,5],![0,1,0,0],![0,0,0,0],![0,0,1,5],![0,0,0,1],![0,0,0,1],![1,0,0,5],![1,0,0,5],![0,0,0,1],![1,0,0,10],![0,0,0,5],![0,0,1,5],![0,0,0,0],![0,0,1,0],![0,0,0,5],![0,0,0,0],![1,5,0,5],![1,0,0,10],![0,5,0,0],![1,0,0,0],![0,0,0,0],![0,0,0,0],![0,0,0,0],![0,0,0,0]]
def kd276 : Fin 2 → Fin 3 → ℕ := ![![1,1,1],![1,2,1]]
def ka276 : Fin 2 → Fin 3 → ℤ := ![![1,0,2],![1,2,0]]
def ku276 : Fin 2 → Fin 3 → Fin 2 → ℤ := ![![![0,0],![1,0],![-2,1]],![![0,0],![-1,1],![1,0]]]
def out276 : List (List U) := output (52 : U) children276
theorem cover276 (w : X → ℝ) (hw : w ∈ space vertices basis276) (hv : good w) : Located chart out276 w := by
  apply W160IntegerNode.internal vertices rows basis276 (52 : U) fs276 ix276 cb276 children276 1 (![1,0,0] : Fin 3 → ℤ) (by decide +kernel) (vertices_ok _) (by decide +kernel)
    dd276 du276 (by decide +kernel) kd276 ka276 ku276 (by decide +kernel) (by decide +kernel) _ w hw hv
  intro j
  fin_cases j
  · exact cover113
  · exact cover115

def basis277 : Fin 3 → U := ![64,66,76]
def out277 : List (List U) := [List.ofFn basis277]
theorem cover277 (w : X → ℝ) (hw : w ∈ space vertices basis277) (hv : good w) : Located chart out277 w :=
  terminal vertices rows basis277 (![5,3,1] : Fin 3 → H) (by decide +kernel) w hw hv

def basis278 : Fin 3 → U := ![9,35,68]
def fs278 : Fin 4 → H := ![0,1,3,2]
def ix278 : Fin 4 → Fin 2 := ![0,0,0,1]
def cb278 : Fin 2 → Fin 2 → U := ![basis111,basis116]
def children278 : Fin 2 → List (List U) := ![out111,out116]
def dd278 : H → ℕ := ![1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]
def du278 : H → Fin 4 → ℕ := ![![1,0,0,0],![0,1,0,0],![0,0,0,1],![0,0,1,0],![0,0,1,0],![0,0,0,0],![0,1,0,0],![1,0,0,1],![0,0,0,0],![1,0,0,1],![0,0,0,0],![0,0,0,0],![0,0,0,5],![0,0,0,5],![0,0,0,0],![0,0,0,0],![5,5,0,0],![5,0,5,0],![0,5,0,0],![0,5,0,0],![0,0,0,0],![0,0,0,0],![0,0,5,0],![0,0,0,0]]
def kd278 : Fin 2 → Fin 3 → ℕ := ![![1,1,1],![1,1,1]]
def ka278 : Fin 2 → Fin 3 → ℤ := ![![1,0,1],![1,1,0]]
def ku278 : Fin 2 → Fin 3 → Fin 2 → ℤ := ![![![0,0],![1,0],![-1,1]],![![0,0],![-1,1],![1,0]]]
def out278 : List (List U) := output (9 : U) children278
theorem cover278 (w : X → ℝ) (hw : w ∈ space vertices basis278) (hv : good w) : Located chart out278 w := by
  apply W160IntegerNode.internal vertices rows basis278 (9 : U) fs278 ix278 cb278 children278 1 (![1,0,0] : Fin 3 → ℤ) (by decide +kernel) (vertices_ok _) (by decide +kernel)
    dd278 du278 (by decide +kernel) kd278 ka278 ku278 (by decide +kernel) (by decide +kernel) _ w hw hv
  intro j
  fin_cases j
  · exact cover111
  · exact cover116

def basis279 : Fin 3 → U := ![72,73,76]
def out279 : List (List U) := [List.ofFn basis279]
theorem cover279 (w : X → ℝ) (hw : w ∈ space vertices basis279) (hv : good w) : Located chart out279 w :=
  terminal vertices rows basis279 (![15,22,1] : Fin 3 → H) (by decide +kernel) w hw hv

def basis280 : Fin 3 → U := ![15,35,74]
def fs280 : Fin 4 → H := ![0,19,3,12]
def ix280 : Fin 4 → Fin 2 := ![0,0,0,1]
def cb280 : Fin 2 → Fin 2 → U := ![basis111,basis117]
def children280 : Fin 2 → List (List U) := ![out111,out117]
def dd280 : H → ℕ := ![1,15,5,1,1,1,15,15,1,5,1,1,1,1,1,1,1,1,1,1,1,1,1,1]
def du280 : H → Fin 4 → ℕ := ![![1,0,0,0],![5,2,0,1],![0,0,5,1],![0,0,1,0],![0,0,1,0],![0,0,1,0],![5,2,0,1],![5,2,0,1],![0,0,1,0],![5,0,5,1],![0,0,0,0],![0,0,0,0],![0,0,0,1],![0,0,0,1],![0,0,0,0],![0,0,10,0],![5,1,0,0],![5,0,0,0],![5,0,0,1],![0,1,0,0],![0,0,0,0],![0,0,0,0],![0,0,0,0],![0,0,0,0]]
def kd280 : Fin 2 → Fin 3 → ℕ := ![![1,1,1],![1,1,1]]
def ka280 : Fin 2 → Fin 3 → ℤ := ![![1,0,1],![1,1,0]]
def ku280 : Fin 2 → Fin 3 → Fin 2 → ℤ := ![![![0,0],![1,0],![-1,1]],![![0,0],![-1,1],![1,0]]]
def out280 : List (List U) := output (15 : U) children280
theorem cover280 (w : X → ℝ) (hw : w ∈ space vertices basis280) (hv : good w) : Located chart out280 w := by
  apply W160IntegerNode.internal vertices rows basis280 (15 : U) fs280 ix280 cb280 children280 1 (![1,0,0] : Fin 3 → ℤ) (by decide +kernel) (vertices_ok _) (by decide +kernel)
    dd280 du280 (by decide +kernel) kd280 ka280 ku280 (by decide +kernel) (by decide +kernel) _ w hw hv
  intro j
  fin_cases j
  · exact cover111
  · exact cover117

def basis281 : Fin 3 → U := ![48,74,76]
def out281 : List (List U) := [List.ofFn basis281]
theorem cover281 (w : X → ℝ) (hw : w ∈ space vertices basis281) (hv : good w) : Located chart out281 w :=
  terminal vertices rows basis281 (![14,15,19] : Fin 3 → H) (by decide +kernel) w hw hv

def basis282 : Fin 3 → U := ![61,74,76]
def out282 : List (List U) := [List.ofFn basis282]
theorem cover282 (w : X → ℝ) (hw : w ∈ space vertices basis282) (hv : good w) : Located chart out282 w :=
  terminal vertices rows basis282 (![10,3,19] : Fin 3 → H) (by decide +kernel) w hw hv

def basis283 : Fin 3 → U := ![68,74,76]
def out283 : List (List U) := [List.ofFn basis283]
theorem cover283 (w : X → ℝ) (hw : w ∈ space vertices basis283) (hv : good w) : Located chart out283 w :=
  terminal vertices rows basis283 (![22,2,19] : Fin 3 → H) (by decide +kernel) w hw hv

end W160ConcreteFan
