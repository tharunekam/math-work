import FaceLayer1
set_option maxRecDepth 100000
set_option maxHeartbeats 12000000

namespace W160ConcreteFan
open scoped BigOperators
open W160ClosedMesh W160FaceFan W160MeshNodes W160SpanBasis W160SpanIntegers W160IntegerNode
def basis176 : Fin 3 → U := ![22,27,38]
def fs176 : Fin 6 → H := ![0,20,17,18,21,1]
def ix176 : Fin 6 → Fin 4 := ![0,0,0,1,2,3]
def cb176 : Fin 4 → Fin 2 → U := ![basis023,basis047,basis050,basis053]
def children176 : Fin 4 → List (List U) := ![out023,out047,out050,out053]
def dd176 : H → ℕ := ![1,1,5,5,5,5,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]
def du176 : H → Fin 6 → ℕ := ![![1,0,0,0,0,0],![0,0,0,0,0,1],![5,0,0,1,0,0],![5,0,0,0,1,0],![5,0,0,0,1,0],![5,0,0,1,0,0],![0,0,0,0,0,1],![1,0,0,0,0,0],![1,0,0,0,0,1],![1,0,0,0,0,1],![0,0,0,0,0,0],![0,0,0,0,0,0],![0,0,0,0,0,0],![0,0,0,0,0,0],![0,0,0,0,0,0],![0,0,0,0,0,0],![0,0,0,0,0,0],![0,0,1,0,0,0],![0,0,0,1,0,0],![0,0,0,0,0,0],![0,1,0,0,0,0],![0,0,0,0,1,0],![10,0,0,0,0,5],![5,0,0,0,0,10]]
def kd176 : Fin 4 → Fin 3 → ℕ := ![![1,1,1],![1,1,1],![1,2,1],![1,1,2]]
def ka176 : Fin 4 → Fin 3 → ℤ := ![![1,0,2],![1,2,0],![1,1,1],![1,1,1]]
def ku176 : Fin 4 → Fin 3 → Fin 2 → ℤ := ![![![0,0],![1,0],![-2,1]],![![0,0],![-2,1],![1,0]],![![0,0],![2,-1],![-1,1]],![![0,0],![-1,1],![2,-1]]]
def out176 : List (List U) := output (22 : U) children176
theorem cover176 (w : X → ℝ) (hw : w ∈ space vertices basis176) (hv : good w) : Located chart out176 w := by
  apply W160IntegerNode.internal vertices rows basis176 (22 : U) fs176 ix176 cb176 children176 1 (![1,0,0] : Fin 3 → ℤ) (by decide +kernel) (vertices_ok _) (by decide +kernel)
    dd176 du176 (by decide +kernel) kd176 ka176 ku176 (by decide +kernel) (by decide +kernel) _ w hw hv
  intro j
  fin_cases j
  · exact cover023
  · exact cover047
  · exact cover050
  · exact cover053

def basis177 : Fin 3 → U := ![8,45,58]
def fs177 : Fin 4 → H := ![20,18,21,6]
def ix177 : Fin 4 → Fin 2 := ![0,0,0,1]
def cb177 : Fin 2 → Fin 2 → U := ![basis048,basis053]
def children177 : Fin 2 → List (List U) := ![out048,out053]
def dd177 : H → ℕ := ![10,1,5,10,10,5,1,10,10,10,1,1,1,1,1,1,1,2,1,1,1,1,1,2]
def du177 : H → Fin 4 → ℕ := ![![1,0,1,0],![0,0,0,0],![1,0,0,5],![1,0,3,10],![1,0,3,0],![1,0,0,5],![0,0,0,1],![1,0,1,0],![1,0,1,0],![1,0,1,10],![0,0,0,0],![0,0,0,5],![0,0,0,0],![0,0,0,5],![0,0,0,0],![0,0,0,0],![0,0,0,0],![1,0,3,0],![0,1,0,0],![0,0,0,0],![1,0,0,0],![0,0,1,0],![1,0,1,0],![1,0,1,10]]
def kd177 : Fin 2 → Fin 3 → ℕ := ![![1,1,1],![1,3,1]]
def ka177 : Fin 2 → Fin 3 → ℤ := ![![1,0,0],![1,1,0]]
def ku177 : Fin 2 → Fin 3 → Fin 2 → ℤ := ![![![0,0],![1,0],![0,1]],![![0,0],![4,-2],![1,0]]]
def out177 : List (List U) := output (8 : U) children177
theorem cover177 (w : X → ℝ) (hw : w ∈ space vertices basis177) (hv : good w) : Located chart out177 w := by
  apply W160IntegerNode.internal vertices rows basis177 (8 : U) fs177 ix177 cb177 children177 1 (![1,0,0] : Fin 3 → ℤ) (by decide +kernel) (vertices_ok _) (by decide +kernel)
    dd177 du177 (by decide +kernel) kd177 ka177 ku177 (by decide +kernel) (by decide +kernel) _ w hw hv
  intro j
  fin_cases j
  · exact cover048
  · exact cover053

def basis178 : Fin 3 → U := ![1,46,58]
def fs178 : Fin 4 → H := ![17,18,21,6]
def ix178 : Fin 4 → Fin 2 := ![0,0,0,1]
def cb178 : Fin 2 → Fin 2 → U := ![basis051,basis053]
def children178 : Fin 2 → List (List U) := ![out051,out053]
def dd178 : H → ℕ := ![10,1,10,5,5,10,1,10,10,10,1,1,1,1,1,1,1,1,1,1,2,1,1,2]
def du178 : H → Fin 4 → ℕ := ![![1,1,0,0],![0,0,0,0],![1,3,0,0],![1,0,0,5],![1,0,0,5],![1,3,0,10],![0,0,0,1],![1,1,0,0],![1,1,0,10],![1,1,0,0],![0,0,0,5],![0,0,0,5],![0,0,0,0],![0,0,0,0],![0,0,0,0],![0,0,0,0],![0,0,0,0],![1,0,0,0],![0,1,0,0],![0,0,0,0],![1,3,0,0],![0,0,1,0],![1,1,0,0],![1,1,0,10]]
def kd178 : Fin 2 → Fin 3 → ℕ := ![![1,1,2],![1,3,1]]
def ka178 : Fin 2 → Fin 3 → ℤ := ![![1,0,1],![1,1,0]]
def ku178 : Fin 2 → Fin 3 → Fin 2 → ℤ := ![![![0,0],![1,0],![-3,4]],![![0,0],![-2,4],![1,0]]]
def out178 : List (List U) := output (1 : U) children178
theorem cover178 (w : X → ℝ) (hw : w ∈ space vertices basis178) (hv : good w) : Located chart out178 w := by
  apply W160IntegerNode.internal vertices rows basis178 (1 : U) fs178 ix178 cb178 children178 1 (![1,0,0] : Fin 3 → ℤ) (by decide +kernel) (vertices_ok _) (by decide +kernel)
    dd178 du178 (by decide +kernel) kd178 ka178 ku178 (by decide +kernel) (by decide +kernel) _ w hw hv
  intro j
  fin_cases j
  · exact cover051
  · exact cover053

def basis179 : Fin 3 → U := ![54,58,59]
def out179 : List (List U) := [List.ofFn basis179]
theorem cover179 (w : X → ℝ) (hw : w ∈ space vertices basis179) (hv : good w) : Located chart out179 w :=
  terminal vertices rows basis179 (![10,21,18] : Fin 3 → H) (by decide +kernel) w hw hv

def basis180 : Fin 3 → U := ![18,23,61]
def out180 : List (List U) := [List.ofFn basis180]
theorem cover180 (w : X → ℝ) (hw : w ∈ space vertices basis180) (hv : good w) : Located chart out180 w :=
  terminal vertices rows basis180 (![21,13,0] : Fin 3 → H) (by decide +kernel) w hw hv

def basis181 : Fin 3 → U := ![19,32,61]
def out181 : List (List U) := [List.ofFn basis181]
theorem cover181 (w : X → ℝ) (hw : w ∈ space vertices basis181) (hv : good w) : Located chart out181 w :=
  terminal vertices rows basis181 (![22,14,0] : Fin 3 → H) (by decide +kernel) w hw hv

def basis182 : Fin 3 → U := ![40,49,53]
def fs182 : Fin 4 → H := ![13,1,10,4]
def ix182 : Fin 4 → Fin 2 := ![0,0,0,1]
def cb182 : Fin 2 → Fin 2 → U := ![basis056,basis057]
def children182 : Fin 2 → List (List U) := ![out056,out057]
def dd182 : H → ℕ := ![5,1,5,5,1,5,5,5,5,5,1,1,1,1,1,1,1,1,1,1,1,1,1,1]
def du182 : H → Fin 4 → ℕ := ![![1,0,0,5],![0,1,0,0],![1,0,0,5],![1,0,0,5],![0,0,0,1],![1,0,1,5],![1,0,0,5],![1,0,0,5],![2,0,0,20],![1,0,0,5],![0,0,1,0],![1,0,1,0],![0,0,0,0],![1,0,0,0],![1,0,0,10],![0,0,0,0],![0,0,0,0],![0,0,0,0],![0,0,0,0],![1,5,0,0],![2,0,0,15],![0,5,0,0],![0,0,0,0],![0,0,0,0]]
def kd182 : Fin 2 → Fin 3 → ℕ := ![![1,1,2],![1,1,1]]
def ka182 : Fin 2 → Fin 3 → ℤ := ![![1,0,1],![1,1,0]]
def ku182 : Fin 2 → Fin 3 → Fin 2 → ℤ := ![![![0,0],![1,0],![-1,2]],![![0,0],![-2,2],![1,0]]]
def out182 : List (List U) := output (40 : U) children182
theorem cover182 (w : X → ℝ) (hw : w ∈ space vertices basis182) (hv : good w) : Located chart out182 w := by
  apply W160IntegerNode.internal vertices rows basis182 (40 : U) fs182 ix182 cb182 children182 1 (![1,0,0] : Fin 3 → ℤ) (by decide +kernel) (vertices_ok _) (by decide +kernel)
    dd182 du182 (by decide +kernel) kd182 ka182 ku182 (by decide +kernel) (by decide +kernel) _ w hw hv
  intro j
  fin_cases j
  · exact cover056
  · exact cover057

def basis183 : Fin 3 → U := ![20,24,63]
def out183 : List (List U) := [List.ofFn basis183]
theorem cover183 (w : X → ℝ) (hw : w ∈ space vertices basis183) (hv : good w) : Located chart out183 w :=
  terminal vertices rows basis183 (![10,18,0] : Fin 3 → H) (by decide +kernel) w hw hv

def basis184 : Fin 3 → U := ![1,41,64]
def out184 : List (List U) := [List.ofFn basis184]
theorem cover184 (w : X → ℝ) (hw : w ∈ space vertices basis184) (hv : good w) : Located chart out184 w :=
  terminal vertices rows basis184 (![21,2,19] : Fin 3 → H) (by decide +kernel) w hw hv

def basis185 : Fin 3 → U := ![51,52,65]
def out185 : List (List U) := [List.ofFn basis185]
theorem cover185 (w : X → ℝ) (hw : w ∈ space vertices basis185) (hv : good w) : Located chart out185 w :=
  terminal vertices rows basis185 (![23,13,15] : Fin 3 → H) (by decide +kernel) w hw hv

def basis186 : Fin 3 → U := ![43,52,66]
def out186 : List (List U) := [List.ofFn basis186]
theorem cover186 (w : X → ℝ) (hw : w ∈ space vertices basis186) (hv : good w) : Located chart out186 w :=
  terminal vertices rows basis186 (![2,10,19] : Fin 3 → H) (by decide +kernel) w hw hv

def basis187 : Fin 3 → U := ![43,55,66]
def out187 : List (List U) := [List.ofFn basis187]
theorem cover187 (w : X → ℝ) (hw : w ∈ space vertices basis187) (hv : good w) : Located chart out187 w :=
  terminal vertices rows basis187 (![4,20,16] : Fin 3 → H) (by decide +kernel) w hw hv

def basis188 : Fin 3 → U := ![50,52,64]
def fs188 : Fin 4 → H := ![19,13,20,4]
def ix188 : Fin 4 → Fin 2 := ![0,0,0,1]
def cb188 : Fin 2 → Fin 2 → U := ![basis062,basis064]
def children188 : Fin 2 → List (List U) := ![out062,out064]
def dd188 : H → ℕ := ![5,1,1,5,1,5,5,5,5,5,1,1,1,1,1,1,1,1,1,1,1,1,1,1]
def du188 : H → Fin 4 → ℕ := ![![1,0,0,5],![0,0,0,0],![0,0,0,0],![0,1,0,5],![0,0,0,1],![0,0,1,5],![1,0,0,5],![1,0,0,5],![0,0,1,5],![0,1,0,5],![0,0,1,5],![1,0,0,10],![0,0,0,0],![0,1,0,0],![0,0,0,5],![0,0,0,0],![1,0,0,5],![0,1,0,5],![0,0,0,0],![1,0,0,0],![0,0,1,0],![0,0,0,0],![0,0,0,0],![0,0,0,0]]
def kd188 : Fin 2 → Fin 3 → ℕ := ![![1,1,1],![1,2,1]]
def ka188 : Fin 2 → Fin 3 → ℤ := ![![1,0,2],![1,2,0]]
def ku188 : Fin 2 → Fin 3 → Fin 2 → ℤ := ![![![0,0],![1,0],![-2,1]],![![0,0],![-1,1],![1,0]]]
def out188 : List (List U) := output (50 : U) children188
theorem cover188 (w : X → ℝ) (hw : w ∈ space vertices basis188) (hv : good w) : Located chart out188 w := by
  apply W160IntegerNode.internal vertices rows basis188 (50 : U) fs188 ix188 cb188 children188 1 (![1,0,0] : Fin 3 → ℤ) (by decide +kernel) (vertices_ok _) (by decide +kernel)
    dd188 du188 (by decide +kernel) kd188 ka188 ku188 (by decide +kernel) (by decide +kernel) _ w hw hv
  intro j
  fin_cases j
  · exact cover062
  · exact cover064

def basis189 : Fin 3 → U := ![53,55,64]
def fs189 : Fin 4 → H := ![16,17,10,2]
def ix189 : Fin 4 → Fin 2 := ![0,0,0,1]
def cb189 : Fin 2 → Fin 2 → U := ![basis063,basis064]
def children189 : Fin 2 → List (List U) := ![out063,out064]
def dd189 : H → ℕ := ![5,1,1,5,1,5,5,5,5,5,1,1,1,1,1,1,1,1,1,1,1,1,1,1]
def du189 : H → Fin 4 → ℕ := ![![1,0,0,5],![0,0,0,0],![0,0,0,1],![0,1,0,5],![0,0,0,0],![0,0,1,5],![1,0,0,5],![1,0,0,5],![0,0,1,5],![0,1,0,5],![0,0,1,0],![1,0,0,10],![0,0,0,0],![0,1,0,5],![0,0,0,5],![0,0,0,0],![1,0,0,0],![0,1,0,0],![0,0,0,0],![1,0,0,5],![0,0,1,5],![0,0,0,0],![0,0,0,0],![0,0,0,0]]
def kd189 : Fin 2 → Fin 3 → ℕ := ![![1,1,1],![1,2,1]]
def ka189 : Fin 2 → Fin 3 → ℤ := ![![1,0,2],![1,2,0]]
def ku189 : Fin 2 → Fin 3 → Fin 2 → ℤ := ![![![0,0],![1,0],![-2,1]],![![0,0],![-1,1],![1,0]]]
def out189 : List (List U) := output (53 : U) children189
theorem cover189 (w : X → ℝ) (hw : w ∈ space vertices basis189) (hv : good w) : Located chart out189 w := by
  apply W160IntegerNode.internal vertices rows basis189 (53 : U) fs189 ix189 cb189 children189 1 (![1,0,0] : Fin 3 → ℤ) (by decide +kernel) (vertices_ok _) (by decide +kernel)
    dd189 du189 (by decide +kernel) kd189 ka189 ku189 (by decide +kernel) (by decide +kernel) _ w hw hv
  intro j
  fin_cases j
  · exact cover063
  · exact cover064

def basis190 : Fin 3 → U := ![5,9,67]
def out190 : List (List U) := [List.ofFn basis190]
theorem cover190 (w : X → ℝ) (hw : w ∈ space vertices basis190) (hv : good w) : Located chart out190 w :=
  terminal vertices rows basis190 (![5,13,0] : Fin 3 → H) (by decide +kernel) w hw hv

def basis191 : Fin 3 → U := ![3,11,67]
def out191 : List (List U) := [List.ofFn basis191]
theorem cover191 (w : X → ℝ) (hw : w ∈ space vertices basis191) (hv : good w) : Located chart out191 w :=
  terminal vertices rows basis191 (![11,1,0] : Fin 3 → H) (by decide +kernel) w hw hv

def basis192 : Fin 3 → U := ![5,42,67]
def out192 : List (List U) := [List.ofFn basis192]
theorem cover192 (w : X → ℝ) (hw : w ∈ space vertices basis192) (hv : good w) : Located chart out192 w :=
  terminal vertices rows basis192 (![22,6,17] : Fin 3 → H) (by decide +kernel) w hw hv

def basis193 : Fin 3 → U := ![3,6,47]
def fs193 : Fin 4 → H := ![0,21,18,10]
def ix193 : Fin 4 → Fin 2 := ![0,0,0,1]
def cb193 : Fin 2 → Fin 2 → U := ![basis031,basis065]
def children193 : Fin 2 → List (List U) := ![out031,out065]
def dd193 : H → ℕ := ![1,1,10,10,5,10,10,10,5,10,1,2,1,2,1,2,1,1,1,1,1,1,1,1]
def du193 : H → Fin 4 → ℕ := ![![1,0,0,0],![0,0,0,0],![0,0,3,1],![10,0,1,1],![5,0,0,1],![0,0,1,1],![0,0,1,1],![0,0,1,1],![5,0,0,1],![10,0,3,1],![0,0,0,1],![0,0,1,1],![0,0,1,1],![0,0,3,1],![0,0,0,0],![10,0,1,1],![0,0,0,0],![5,0,0,0],![0,0,1,0],![0,0,0,0],![0,0,0,0],![0,1,0,0],![0,0,0,0],![0,0,0,0]]
def kd193 : Fin 2 → Fin 3 → ℕ := ![![1,1,1],![1,4,1]]
def ka193 : Fin 2 → Fin 3 → ℤ := ![![1,0,0],![1,2,0]]
def ku193 : Fin 2 → Fin 3 → Fin 2 → ℤ := ![![![0,0],![1,0],![0,1]],![![0,0],![3,-1],![1,0]]]
def out193 : List (List U) := output (3 : U) children193
theorem cover193 (w : X → ℝ) (hw : w ∈ space vertices basis193) (hv : good w) : Located chart out193 w := by
  apply W160IntegerNode.internal vertices rows basis193 (3 : U) fs193 ix193 cb193 children193 1 (![1,0,0] : Fin 3 → ℤ) (by decide +kernel) (vertices_ok _) (by decide +kernel)
    dd193 du193 (by decide +kernel) kd193 ka193 ku193 (by decide +kernel) (by decide +kernel) _ w hw hv
  intro j
  fin_cases j
  · exact cover031
  · exact cover065

def basis194 : Fin 3 → U := ![45,58,67]
def out194 : List (List U) := [List.ofFn basis194]
theorem cover194 (w : X → ℝ) (hw : w ∈ space vertices basis194) (hv : good w) : Located chart out194 w :=
  terminal vertices rows basis194 (![6,20,15] : Fin 3 → H) (by decide +kernel) w hw hv

def basis195 : Fin 3 → U := ![9,25,63]
def fs195 : Fin 4 → H := ![0,17,1,22]
def ix195 : Fin 4 → Fin 2 := ![0,0,0,1]
def cb195 : Fin 2 → Fin 2 → U := ![basis060,basis066]
def children195 : Fin 2 → List (List U) := ![out060,out066]
def dd195 : H → ℕ := ![1,1,5,5,5,1,1,5,1,5,1,1,1,1,1,1,1,1,1,1,1,1,1,1]
def du195 : H → Fin 4 → ℕ := ![![1,0,0,0],![0,0,1,0],![0,0,5,1],![5,0,0,1],![5,0,0,1],![0,0,0,0],![0,0,1,0],![0,0,5,1],![1,0,1,0],![5,0,0,1],![0,0,0,0],![0,0,0,0],![0,0,5,1],![0,0,5,1],![0,0,0,0],![5,0,0,0],![0,0,0,0],![0,1,0,0],![0,0,0,0],![0,0,10,0],![0,0,5,0],![5,0,5,0],![0,0,0,1],![0,0,0,0]]
def kd195 : Fin 2 → Fin 3 → ℕ := ![![1,1,1],![1,2,1]]
def ka195 : Fin 2 → Fin 3 → ℤ := ![![1,0,0],![1,1,0]]
def ku195 : Fin 2 → Fin 3 → Fin 2 → ℤ := ![![![0,0],![1,0],![0,1]],![![0,0],![2,-1],![1,0]]]
def out195 : List (List U) := output (9 : U) children195
theorem cover195 (w : X → ℝ) (hw : w ∈ space vertices basis195) (hv : good w) : Located chart out195 w := by
  apply W160IntegerNode.internal vertices rows basis195 (9 : U) fs195 ix195 cb195 children195 1 (![1,0,0] : Fin 3 → ℤ) (by decide +kernel) (vertices_ok _) (by decide +kernel)
    dd195 du195 (by decide +kernel) kd195 ka195 ku195 (by decide +kernel) (by decide +kernel) _ w hw hv
  intro j
  fin_cases j
  · exact cover060
  · exact cover066

def basis196 : Fin 3 → U := ![12,13,38]
def fs196 : Fin 4 → H := ![0,16,23,10]
def ix196 : Fin 4 → Fin 2 := ![0,0,0,1]
def cb196 : Fin 2 → Fin 2 → U := ![basis021,basis069]
def children196 : Fin 2 → List (List U) := ![out021,out069]
def dd196 : H → ℕ := ![1,15,15,15,15,15,15,5,15,15,1,1,1,1,1,1,1,3,1,1,1,3,3,1]
def du196 : H → Fin 4 → ℕ := ![![1,0,0,0],![0,0,1,1],![0,0,1,1],![15,0,4,1],![15,0,4,4],![0,0,1,1],![0,0,1,1],![5,0,0,1],![0,0,2,2],![15,0,1,1],![0,0,0,1],![0,0,0,0],![0,0,0,1],![0,0,0,0],![0,0,0,0],![0,0,0,0],![0,1,0,0],![30,0,2,2],![0,0,0,0],![0,0,0,0],![0,0,0,0],![0,0,4,1],![15,0,2,2],![0,0,1,0]]
def kd196 : Fin 2 → Fin 3 → ℕ := ![![1,1,1],![1,9,1]]
def ka196 : Fin 2 → Fin 3 → ℤ := ![![1,0,0],![1,3,0]]
def ku196 : Fin 2 → Fin 3 → Fin 2 → ℤ := ![![![0,0],![1,0],![0,1]],![![0,0],![8,-2],![1,0]]]
def out196 : List (List U) := output (12 : U) children196
theorem cover196 (w : X → ℝ) (hw : w ∈ space vertices basis196) (hv : good w) : Located chart out196 w := by
  apply W160IntegerNode.internal vertices rows basis196 (12 : U) fs196 ix196 cb196 children196 1 (![1,0,0] : Fin 3 → ℤ) (by decide +kernel) (vertices_ok _) (by decide +kernel)
    dd196 du196 (by decide +kernel) kd196 ka196 ku196 (by decide +kernel) (by decide +kernel) _ w hw hv
  intro j
  fin_cases j
  · exact cover021
  · exact cover069

def basis197 : Fin 3 → U := ![45,58,68]
def out197 : List (List U) := [List.ofFn basis197]
theorem cover197 (w : X → ℝ) (hw : w ∈ space vertices basis197) (hv : good w) : Located chart out197 w :=
  terminal vertices rows basis197 (![6,20,16] : Fin 3 → H) (by decide +kernel) w hw hv

def basis198 : Fin 3 → U := ![41,46,51]
def fs198 : Fin 5 → H := ![17,22,16,2,6]
def ix198 : Fin 5 → Fin 3 := ![0,0,0,1,2]
def cb198 : Fin 3 → Fin 2 → U := ![basis051,basis070,basis071]
def children198 : Fin 3 → List (List U) := ![out051,out070,out071]
def dd198 : H → ℕ := ![20,1,1,20,20,1,1,20,2,20,1,1,1,1,1,1,1,1,2,1,1,1,1,2]
def du198 : H → Fin 5 → ℕ := ![![2,0,0,5,5],![0,0,0,0,0],![0,0,0,1,0],![2,0,0,5,5],![2,0,0,5,5],![0,0,0,1,1],![0,0,0,0,1],![2,0,0,5,5],![0,0,0,1,1],![2,0,0,5,5],![0,0,0,0,5],![0,0,0,0,5],![0,0,0,0,0],![0,0,0,0,0],![0,0,0,0,0],![0,0,0,0,0],![0,0,1,0,0],![1,0,0,0,0],![0,0,0,5,5],![0,0,0,0,0],![0,0,0,5,0],![0,0,0,0,0],![0,1,0,0,0],![0,0,0,5,5]]
def kd198 : Fin 3 → Fin 3 → ℕ := ![![1,1,2],![1,3,1],![1,9,3]]
def ka198 : Fin 3 → Fin 3 → ℤ := ![![1,0,3],![1,9,0],![1,3,3]]
def ku198 : Fin 3 → Fin 3 → Fin 2 → ℤ := ![![![0,0],![1,0],![-3,2]],![![0,0],![-8,2],![1,0]],![![0,0],![8,-2],![-1,1]]]
def out198 : List (List U) := output (41 : U) children198
theorem cover198 (w : X → ℝ) (hw : w ∈ space vertices basis198) (hv : good w) : Located chart out198 w := by
  apply W160IntegerNode.internal vertices rows basis198 (41 : U) fs198 ix198 cb198 children198 1 (![1,0,0] : Fin 3 → ℤ) (by decide +kernel) (vertices_ok _) (by decide +kernel)
    dd198 du198 (by decide +kernel) kd198 ka198 ku198 (by decide +kernel) (by decide +kernel) _ w hw hv
  intro j
  fin_cases j
  · exact cover051
  · exact cover070
  · exact cover071

def basis199 : Fin 3 → U := ![51,65,68]
def out199 : List (List U) := [List.ofFn basis199]
theorem cover199 (w : X → ℝ) (hw : w ∈ space vertices basis199) (hv : good w) : Located chart out199 w :=
  terminal vertices rows basis199 (![23,15,22] : Fin 3 → H) (by decide +kernel) w hw hv

def basis200 : Fin 3 → U := ![7,9,66]
def fs200 : Fin 4 → H := ![0,4,6,2]
def ix200 : Fin 4 → Fin 2 := ![0,0,0,1]
def cb200 : Fin 2 → Fin 2 → U := ![basis067,basis072]
def children200 : Fin 2 → List (List U) := ![out067,out072]
def dd200 : H → ℕ := ![1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]
def du200 : H → Fin 4 → ℕ := ![![1,0,0,0],![0,0,0,0],![0,0,0,1],![1,0,0,1],![0,1,0,0],![0,0,0,0],![0,0,1,0],![1,0,0,1],![0,0,0,0],![1,0,0,1],![0,0,0,0],![0,0,5,0],![0,0,0,5],![0,0,5,5],![0,0,0,0],![0,0,0,0],![5,0,0,0],![5,5,0,0],![0,0,0,0],![0,0,5,0],![0,0,0,0],![0,0,0,0],![0,5,0,0],![0,0,0,0]]
def kd200 : Fin 2 → Fin 3 → ℕ := ![![1,1,1],![1,1,1]]
def ka200 : Fin 2 → Fin 3 → ℤ := ![![1,0,1],![1,1,0]]
def ku200 : Fin 2 → Fin 3 → Fin 2 → ℤ := ![![![0,0],![1,0],![-1,1]],![![0,0],![-1,1],![1,0]]]
def out200 : List (List U) := output (7 : U) children200
theorem cover200 (w : X → ℝ) (hw : w ∈ space vertices basis200) (hv : good w) : Located chart out200 w := by
  apply W160IntegerNode.internal vertices rows basis200 (7 : U) fs200 ix200 cb200 children200 1 (![1,0,0] : Fin 3 → ℤ) (by decide +kernel) (vertices_ok _) (by decide +kernel)
    dd200 du200 (by decide +kernel) kd200 ka200 ku200 (by decide +kernel) (by decide +kernel) _ w hw hv
  intro j
  fin_cases j
  · exact cover067
  · exact cover072

def basis201 : Fin 3 → U := ![11,12,67]
def fs201 : Fin 4 → H := ![0,16,15,1]
def ix201 : Fin 4 → Fin 2 := ![0,0,0,1]
def cb201 : Fin 2 → Fin 2 → U := ![basis068,basis073]
def children201 : Fin 2 → List (List U) := ![out068,out073]
def dd201 : H → ℕ := ![1,1,1,1,1,1,1,5,5,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]
def du201 : H → Fin 4 → ℕ := ![![1,0,0,0],![0,0,0,1],![0,0,0,1],![1,0,0,1],![1,0,0,4],![0,0,0,1],![0,0,0,1],![0,1,0,5],![0,0,1,10],![1,0,0,1],![0,0,0,15],![0,0,0,0],![0,0,0,15],![0,0,0,0],![0,0,0,0],![0,0,1,0],![0,1,0,0],![5,1,0,0],![0,0,0,0],![0,0,0,0],![0,0,0,0],![0,0,1,5],![0,1,0,0],![0,0,0,0]]
def kd201 : Fin 2 → Fin 3 → ℕ := ![![1,1,2],![1,3,1]]
def ka201 : Fin 2 → Fin 3 → ℤ := ![![1,0,3],![1,3,0]]
def ku201 : Fin 2 → Fin 3 → Fin 2 → ℤ := ![![![0,0],![1,0],![-3,2]],![![0,0],![-2,2],![1,0]]]
def out201 : List (List U) := output (11 : U) children201
theorem cover201 (w : X → ℝ) (hw : w ∈ space vertices basis201) (hv : good w) : Located chart out201 w := by
  apply W160IntegerNode.internal vertices rows basis201 (11 : U) fs201 ix201 cb201 children201 1 (![1,0,0] : Fin 3 → ℤ) (by decide +kernel) (vertices_ok _) (by decide +kernel)
    dd201 du201 (by decide +kernel) kd201 ka201 ku201 (by decide +kernel) (by decide +kernel) _ w hw hv
  intro j
  fin_cases j
  · exact cover068
  · exact cover073

def basis202 : Fin 3 → U := ![38,67,68]
def out202 : List (List U) := [List.ofFn basis202]
theorem cover202 (w : X → ℝ) (hw : w ∈ space vertices basis202) (hv : good w) : Located chart out202 w :=
  terminal vertices rows basis202 (![1,15,16] : Fin 3 → H) (by decide +kernel) w hw hv

def basis203 : Fin 3 → U := ![40,42,69]
def out203 : List (List U) := [List.ofFn basis203]
theorem cover203 (w : X → ℝ) (hw : w ∈ space vertices basis203) (hv : good w) : Located chart out203 w :=
  terminal vertices rows basis203 (![14,12,19] : Fin 3 → H) (by decide +kernel) w hw hv

def basis204 : Fin 3 → U := ![43,47,70]
def out204 : List (List U) := [List.ofFn basis204]
theorem cover204 (w : X → ℝ) (hw : w ∈ space vertices basis204) (hv : good w) : Located chart out204 w :=
  terminal vertices rows basis204 (![14,12,16] : Fin 3 → H) (by decide +kernel) w hw hv

def basis205 : Fin 3 → U := ![43,52,65]
def fs205 : Fin 4 → H := ![15,2,10,14]
def ix205 : Fin 4 → Fin 2 := ![0,0,0,1]
def cb205 : Fin 2 → Fin 2 → U := ![basis061,basis076]
def children205 : Fin 2 → List (List U) := ![out061,out076]
def dd205 : H → ℕ := ![10,1,1,5,10,10,10,10,10,5,1,2,1,1,1,1,1,2,1,1,1,1,1,1]
def du205 : H → Fin 4 → ℕ := ![![3,0,1,1],![0,0,0,0],![0,1,0,0],![1,0,0,2],![1,0,1,1],![1,0,1,1],![1,0,1,1],![1,0,1,1],![1,0,1,1],![2,0,0,2],![0,0,1,0],![1,0,1,3],![0,0,0,0],![0,5,0,1],![0,0,0,1],![1,0,0,0],![1,0,1,0],![3,0,1,3],![1,0,0,0],![0,0,0,0],![0,0,0,0],![0,0,0,0],![0,0,0,0],![0,0,0,0]]
def kd205 : Fin 2 → Fin 3 → ℕ := ![![1,1,1],![1,4,1]]
def ka205 : Fin 2 → Fin 3 → ℤ := ![![1,0,0],![1,3,0]]
def ku205 : Fin 2 → Fin 3 → Fin 2 → ℤ := ![![![0,0],![1,0],![0,1]],![![0,0],![4,-3],![1,0]]]
def out205 : List (List U) := output (43 : U) children205
theorem cover205 (w : X → ℝ) (hw : w ∈ space vertices basis205) (hv : good w) : Located chart out205 w := by
  apply W160IntegerNode.internal vertices rows basis205 (43 : U) fs205 ix205 cb205 children205 1 (![1,0,0] : Fin 3 → ℤ) (by decide +kernel) (vertices_ok _) (by decide +kernel)
    dd205 du205 (by decide +kernel) kd205 ka205 ku205 (by decide +kernel) (by decide +kernel) _ w hw hv
  intro j
  fin_cases j
  · exact cover061
  · exact cover076

def basis206 : Fin 3 → U := ![9,47,68]
def fs206 : Fin 4 → H := ![16,5,22,12]
def ix206 : Fin 4 → Fin 2 := ![0,0,0,1]
def cb206 : Fin 2 → Fin 2 → U := ![basis075,basis077]
def children206 : Fin 2 → List (List U) := ![out075,out077]
def dd206 : H → ℕ := ![5,1,5,5,10,1,1,10,1,5,1,1,1,1,1,1,1,2,1,1,1,1,1,1]
def du206 : H → Fin 4 → ℕ := ![![1,5,0,0],![0,0,0,0],![0,5,0,1],![1,0,0,1],![1,0,1,1],![0,1,0,0],![0,1,0,0],![1,0,1,1],![0,1,0,0],![1,10,0,1],![0,0,0,0],![0,5,0,0],![0,0,0,1],![0,5,0,1],![0,0,0,0],![0,10,0,0],![1,0,0,0],![3,0,1,1],![0,10,0,0],![0,0,0,0],![0,0,0,0],![0,0,0,0],![0,0,1,0],![0,0,0,0]]
def kd206 : Fin 2 → Fin 3 → ℕ := ![![1,1,2],![1,3,1]]
def ka206 : Fin 2 → Fin 3 → ℤ := ![![1,0,2],![1,2,0]]
def ku206 : Fin 2 → Fin 3 → Fin 2 → ℤ := ![![![0,0],![1,0],![-3,3]],![![0,0],![-2,3],![1,0]]]
def out206 : List (List U) := output (9 : U) children206
theorem cover206 (w : X → ℝ) (hw : w ∈ space vertices basis206) (hv : good w) : Located chart out206 w := by
  apply W160IntegerNode.internal vertices rows basis206 (9 : U) fs206 ix206 cb206 children206 1 (![1,0,0] : Fin 3 → ℤ) (by decide +kernel) (vertices_ok _) (by decide +kernel)
    dd206 du206 (by decide +kernel) kd206 ka206 ku206 (by decide +kernel) (by decide +kernel) _ w hw hv
  intro j
  fin_cases j
  · exact cover075
  · exact cover077

def basis207 : Fin 3 → U := ![66,68,70]
def out207 : List (List U) := [List.ofFn basis207]
theorem cover207 (w : X → ℝ) (hw : w ∈ space vertices basis207) (hv : good w) : Located chart out207 w :=
  terminal vertices rows basis207 (![19,22,2] : Fin 3 → H) (by decide +kernel) w hw hv

def basis208 : Fin 3 → U := ![53,56,71]
def out208 : List (List U) := [List.ofFn basis208]
theorem cover208 (w : X → ℝ) (hw : w ∈ space vertices basis208) (hv : good w) : Located chart out208 w :=
  terminal vertices rows basis208 (![10,23,15] : Fin 3 → H) (by decide +kernel) w hw hv

def basis209 : Fin 3 → U := ![56,62,71]
def out209 : List (List U) := [List.ofFn basis209]
theorem cover209 (w : X → ℝ) (hw : w ∈ space vertices basis209) (hv : good w) : Located chart out209 w :=
  terminal vertices rows basis209 (![23,1,15] : Fin 3 → H) (by decide +kernel) w hw hv

def basis210 : Fin 3 → U := ![3,7,42]
def fs210 : Fin 5 → H := ![0,19,13,4,12]
def ix210 : Fin 5 → Fin 3 := ![0,0,0,1,2]
def cb210 : Fin 3 → Fin 2 → U := ![basis074,basis078,basis082]
def children210 : Fin 3 → List (List U) := ![out074,out078,out082]
def dd210 : H → ℕ := ![1,1,15,15,1,2,15,15,1,15,1,3,1,1,1,2,1,1,1,1,1,2,1,1]
def du210 : H → Fin 5 → ℕ := ![![1,0,0,0,0],![0,0,0,0,0],![5,0,1,0,1],![5,0,1,0,1],![0,0,0,1,0],![1,0,0,1,0],![5,0,1,0,1],![5,0,1,0,1],![1,0,0,1,0],![5,0,1,0,1],![0,0,0,5,0],![5,0,1,0,1],![0,0,0,0,1],![0,0,1,0,0],![0,0,0,0,0],![5,0,0,5,0],![0,0,0,0,0],![0,0,0,0,0],![0,0,0,0,0],![0,1,0,0,0],![5,0,0,0,0],![5,0,0,5,0],![0,0,0,0,0],![0,0,0,0,0]]
def kd210 : Fin 3 → Fin 3 → ℕ := ![![1,2,1],![1,1,3],![1,1,3]]
def ka210 : Fin 3 → Fin 3 → ℤ := ![![1,8,0],![1,0,3],![1,1,2]]
def ku210 : Fin 3 → Fin 3 → Fin 2 → ℤ := ![![![0,0],![-9,3],![1,0]],![![0,0],![1,0],![-1,1]],![![0,0],![-3,3],![3,-2]]]
def out210 : List (List U) := output (3 : U) children210
theorem cover210 (w : X → ℝ) (hw : w ∈ space vertices basis210) (hv : good w) : Located chart out210 w := by
  apply W160IntegerNode.internal vertices rows basis210 (3 : U) fs210 ix210 cb210 children210 1 (![1,0,0] : Fin 3 → ℤ) (by decide +kernel) (vertices_ok _) (by decide +kernel)
    dd210 du210 (by decide +kernel) kd210 ka210 ku210 (by decide +kernel) (by decide +kernel) _ w hw hv
  intro j
  fin_cases j
  · exact cover074
  · exact cover078
  · exact cover082

def basis211 : Fin 3 → U := ![40,53,69]
def fs211 : Fin 4 → H := ![15,13,4,14]
def ix211 : Fin 4 → Fin 2 := ![0,0,0,1]
def cb211 : Fin 2 → Fin 2 → U := ![basis079,basis082]
def children211 : Fin 2 → List (List U) := ![out079,out082]
def dd211 : H → ℕ := ![10,1,10,10,1,5,10,10,5,10,1,2,1,1,1,1,1,1,1,1,2,1,1,1]
def du211 : H → Fin 4 → ℕ := ![![3,1,0,1],![0,0,0,0],![1,1,0,1],![1,1,0,1],![0,0,1,0],![1,0,0,2],![1,1,0,1],![1,1,0,1],![2,0,0,2],![1,1,0,1],![0,0,5,1],![1,1,0,3],![0,0,0,0],![0,1,0,0],![0,0,0,1],![1,0,0,0],![0,0,0,0],![0,0,0,0],![0,0,0,0],![1,1,0,0],![3,1,0,3],![1,0,0,0],![0,0,0,0],![0,0,0,0]]
def kd211 : Fin 2 → Fin 3 → ℕ := ![![1,1,3],![1,4,1]]
def ka211 : Fin 2 → Fin 3 → ℤ := ![![1,0,3],![1,3,0]]
def ku211 : Fin 2 → Fin 3 → Fin 2 → ℤ := ![![![0,0],![1,0],![-4,4]],![![0,0],![-3,4],![1,0]]]
def out211 : List (List U) := output (40 : U) children211
theorem cover211 (w : X → ℝ) (hw : w ∈ space vertices basis211) (hv : good w) : Located chart out211 w := by
  apply W160IntegerNode.internal vertices rows basis211 (40 : U) fs211 ix211 cb211 children211 1 (![1,0,0] : Fin 3 → ℤ) (by decide +kernel) (vertices_ok _) (by decide +kernel)
    dd211 du211 (by decide +kernel) kd211 ka211 ku211 (by decide +kernel) (by decide +kernel) _ w hw hv
  intro j
  fin_cases j
  · exact cover079
  · exact cover082

def basis212 : Fin 3 → U := ![1,56,69]
def fs212 : Fin 4 → H := ![15,13,4,23]
def ix212 : Fin 4 → Fin 2 := ![0,0,0,1]
def cb212 : Fin 2 → Fin 2 → U := ![basis080,basis082]
def children212 : Fin 2 → List (List U) := ![out080,out082]
def dd212 : H → ℕ := ![10,1,10,10,1,5,10,10,5,10,1,2,1,1,1,1,1,1,1,1,2,1,1,1]
def du212 : H → Fin 4 → ℕ := ![![3,1,0,0],![0,0,0,0],![1,1,0,0],![1,1,0,2],![0,0,1,0],![1,0,0,1],![1,1,0,2],![1,1,0,0],![2,0,0,1],![1,1,0,0],![0,0,5,0],![1,1,0,2],![0,0,0,0],![0,1,0,0],![0,0,0,0],![1,0,0,0],![0,0,0,0],![0,0,0,0],![0,0,0,0],![1,1,0,0],![3,1,0,0],![1,0,0,1],![0,0,0,0],![0,0,0,1]]
def kd212 : Fin 2 → Fin 3 → ℕ := ![![1,1,3],![1,2,1]]
def ka212 : Fin 2 → Fin 3 → ℤ := ![![1,0,1],![1,1,0]]
def ku212 : Fin 2 → Fin 3 → Fin 2 → ℤ := ![![![0,0],![1,0],![-2,4]],![![0,0],![-3,4],![1,0]]]
def out212 : List (List U) := output (1 : U) children212
theorem cover212 (w : X → ℝ) (hw : w ∈ space vertices basis212) (hv : good w) : Located chart out212 w := by
  apply W160IntegerNode.internal vertices rows basis212 (1 : U) fs212 ix212 cb212 children212 1 (![1,0,0] : Fin 3 → ℤ) (by decide +kernel) (vertices_ok _) (by decide +kernel)
    dd212 du212 (by decide +kernel) kd212 ka212 ku212 (by decide +kernel) (by decide +kernel) _ w hw hv
  intro j
  fin_cases j
  · exact cover080
  · exact cover082

def basis213 : Fin 3 → U := ![5,9,72]
def out213 : List (List U) := [List.ofFn basis213]
theorem cover213 (w : X → ℝ) (hw : w ∈ space vertices basis213) (hv : good w) : Located chart out213 w :=
  terminal vertices rows basis213 (![10,3,0] : Fin 3 → H) (by decide +kernel) w hw hv

def basis214 : Fin 3 → U := ![6,15,72]
def out214 : List (List U) := [List.ofFn basis214]
theorem cover214 (w : X → ℝ) (hw : w ∈ space vertices basis214) (hv : good w) : Located chart out214 w :=
  terminal vertices rows basis214 (![10,1,0] : Fin 3 → H) (by decide +kernel) w hw hv

def basis215 : Fin 3 → U := ![15,26,72]
def out215 : List (List U) := [List.ofFn basis215]
theorem cover215 (w : X → ℝ) (hw : w ∈ space vertices basis215) (hv : good w) : Located chart out215 w :=
  terminal vertices rows basis215 (![7,21,0] : Fin 3 → H) (by decide +kernel) w hw hv

def basis216 : Fin 3 → U := ![15,17,39]
def fs216 : Fin 4 → H := ![0,15,22,12]
def ix216 : Fin 4 → Fin 2 := ![0,0,0,1]
def cb216 : Fin 2 → Fin 2 → U := ![basis022,basis086]
def children216 : Fin 2 → List (List U) := ![out022,out086]
def dd216 : H → ℕ := ![1,15,15,15,15,15,15,15,15,15,1,1,1,1,1,1,1,1,1,1,1,1,1,1]
def du216 : H → Fin 4 → ℕ := ![![1,0,0,0],![0,0,1,1],![15,0,4,4],![0,0,1,1],![0,0,1,1],![15,0,4,1],![0,0,1,1],![0,0,1,1],![15,0,1,1],![15,0,1,4],![0,0,0,0],![0,0,0,0],![0,0,0,1],![0,0,0,1],![0,0,0,0],![0,1,0,0],![0,0,0,0],![0,0,0,0],![5,0,1,1],![0,0,0,0],![5,0,1,0],![0,0,0,0],![0,0,1,0],![0,0,1,0]]
def kd216 : Fin 2 → Fin 3 → ℕ := ![![1,1,1],![1,9,1]]
def ka216 : Fin 2 → Fin 3 → ℤ := ![![1,0,0],![1,3,0]]
def ku216 : Fin 2 → Fin 3 → Fin 2 → ℤ := ![![![0,0],![1,0],![0,1]],![![0,0],![8,-2],![1,0]]]
def out216 : List (List U) := output (15 : U) children216
theorem cover216 (w : X → ℝ) (hw : w ∈ space vertices basis216) (hv : good w) : Located chart out216 w := by
  apply W160IntegerNode.internal vertices rows basis216 (15 : U) fs216 ix216 cb216 children216 1 (![1,0,0] : Fin 3 → ℤ) (by decide +kernel) (vertices_ok _) (by decide +kernel)
    dd216 du216 (by decide +kernel) kd216 ka216 ku216 (by decide +kernel) (by decide +kernel) _ w hw hv
  intro j
  fin_cases j
  · exact cover022
  · exact cover086

def basis217 : Fin 3 → U := ![27,39,72]
def out217 : List (List U) := [List.ofFn basis217]
theorem cover217 (w : X → ℝ) (hw : w ∈ space vertices basis217) (hv : good w) : Located chart out217 w :=
  terminal vertices rows basis217 (![21,7,15] : Fin 3 → H) (by decide +kernel) w hw hv

def basis218 : Fin 3 → U := ![3,6,42]
def fs218 : Fin 4 → H := ![0,18,21,13]
def ix218 : Fin 4 → Fin 2 := ![0,0,0,1]
def cb218 : Fin 2 → Fin 2 → U := ![basis083,basis087]
def children218 : Fin 2 → List (List U) := ![out083,out087]
def dd218 : H → ℕ := ![1,1,5,10,10,10,10,10,10,5,2,2,1,1,1,2,1,1,1,1,1,1,1,1]
def du218 : H → Fin 4 → ℕ := ![![1,0,0,0],![0,0,0,0],![5,0,0,1],![0,0,1,1],![0,0,3,1],![10,0,1,1],![0,0,1,1],![0,0,1,1],![10,0,3,1],![5,0,0,1],![0,0,3,1],![0,0,1,1],![0,0,1,1],![0,0,0,1],![0,0,0,0],![10,0,1,1],![0,0,0,0],![0,0,0,0],![0,1,0,0],![0,0,0,0],![5,0,0,0],![0,0,1,0],![0,0,0,0],![0,0,0,0]]
def kd218 : Fin 2 → Fin 3 → ℕ := ![![1,1,3],![1,2,1]]
def ka218 : Fin 2 → Fin 3 → ℤ := ![![1,0,4],![1,4,0]]
def ku218 : Fin 2 → Fin 3 → Fin 2 → ℤ := ![![![0,0],![1,0],![-2,1]],![![0,0],![-3,1],![1,0]]]
def out218 : List (List U) := output (3 : U) children218
theorem cover218 (w : X → ℝ) (hw : w ∈ space vertices basis218) (hv : good w) : Located chart out218 w := by
  apply W160IntegerNode.internal vertices rows basis218 (3 : U) fs218 ix218 cb218 children218 1 (![1,0,0] : Fin 3 → ℤ) (by decide +kernel) (vertices_ok _) (by decide +kernel)
    dd218 du218 (by decide +kernel) kd218 ka218 ku218 (by decide +kernel) (by decide +kernel) _ w hw hv
  intro j
  fin_cases j
  · exact cover083
  · exact cover087

def basis219 : Fin 3 → U := ![40,42,72]
def out219 : List (List U) := [List.ofFn basis219]
theorem cover219 (w : X → ℝ) (hw : w ∈ space vertices basis219) (hv : good w) : Located chart out219 w :=
  terminal vertices rows basis219 (![14,12,18] : Fin 3 → H) (by decide +kernel) w hw hv

def basis220 : Fin 3 → U := ![6,47,72]
def out220 : List (List U) := [List.ofFn basis220]
theorem cover220 (w : X → ℝ) (hw : w ∈ space vertices basis220) (hv : good w) : Located chart out220 w :=
  terminal vertices rows basis220 (![10,17,20] : Fin 3 → H) (by decide +kernel) w hw hv

def basis221 : Fin 3 → U := ![9,47,72]
def out221 : List (List U) := [List.ofFn basis221]
theorem cover221 (w : X → ℝ) (hw : w ∈ space vertices basis221) (hv : good w) : Located chart out221 w :=
  terminal vertices rows basis221 (![22,6,20] : Fin 3 → H) (by decide +kernel) w hw hv

def basis222 : Fin 3 → U := ![39,59,72]
def out222 : List (List U) := [List.ofFn basis222]
theorem cover222 (w : X → ℝ) (hw : w ∈ space vertices basis222) (hv : good w) : Located chart out222 w :=
  terminal vertices rows basis222 (![1,17,15] : Fin 3 → H) (by decide +kernel) w hw hv

def basis223 : Fin 3 → U := ![5,19,61]
def fs223 : Fin 4 → H := ![0,20,1,22]
def ix223 : Fin 4 → Fin 2 := ![0,0,0,1]
def cb223 : Fin 2 → Fin 2 → U := ![basis055,basis089]
def children223 : Fin 2 → List (List U) := ![out055,out089]
def dd223 : H → ℕ := ![1,1,5,1,5,5,1,5,5,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]
def du223 : H → Fin 4 → ℕ := ![![1,0,0,0],![0,0,1,0],![5,0,0,1],![0,0,0,0],![0,0,5,1],![5,0,0,1],![0,0,1,0],![0,0,5,1],![5,0,0,1],![1,0,1,0],![0,0,5,1],![0,0,0,0],![0,0,5,1],![0,0,0,0],![0,0,0,0],![5,0,0,0],![0,0,10,0],![0,0,5,0],![5,0,5,0],![0,0,0,0],![0,1,0,0],![0,0,0,0],![0,0,0,1],![0,0,0,0]]
def kd223 : Fin 2 → Fin 3 → ℕ := ![![1,1,1],![1,2,1]]
def ka223 : Fin 2 → Fin 3 → ℤ := ![![1,0,0],![1,1,0]]
def ku223 : Fin 2 → Fin 3 → Fin 2 → ℤ := ![![![0,0],![1,0],![0,1]],![![0,0],![2,-1],![1,0]]]
def out223 : List (List U) := output (5 : U) children223
theorem cover223 (w : X → ℝ) (hw : w ∈ space vertices basis223) (hv : good w) : Located chart out223 w := by
  apply W160IntegerNode.internal vertices rows basis223 (5 : U) fs223 ix223 cb223 children223 1 (![1,0,0] : Fin 3 → ℤ) (by decide +kernel) (vertices_ok _) (by decide +kernel)
    dd223 du223 (by decide +kernel) kd223 ka223 ku223 (by decide +kernel) (by decide +kernel) _ w hw hv
  intro j
  fin_cases j
  · exact cover055
  · exact cover089

def basis224 : Fin 3 → U := ![32,36,61]
def fs224 : Fin 4 → H := ![0,20,4,14]
def ix224 : Fin 4 → Fin 2 := ![0,0,0,1]
def cb224 : Fin 2 → Fin 2 → U := ![basis085,basis089]
def children224 : Fin 2 → List (List U) := ![out085,out089]
def dd224 : H → ℕ := ![1,5,5,1,1,5,1,1,5,5,1,1,1,1,1,1,1,1,1,1,1,1,1,1]
def du224 : H → Fin 4 → ℕ := ![![1,0,0,0],![0,0,5,1],![5,0,0,1],![0,0,0,0],![0,0,1,0],![5,0,0,1],![0,0,1,0],![0,0,1,0],![5,0,0,1],![5,0,5,1],![0,0,5,0],![0,0,0,0],![0,0,5,0],![0,0,0,0],![0,0,0,1],![5,0,0,0],![0,0,10,0],![0,0,5,0],![5,0,5,1],![0,0,0,0],![0,1,0,0],![0,0,0,0],![0,0,0,0],![0,0,0,0]]
def kd224 : Fin 2 → Fin 3 → ℕ := ![![1,1,2],![1,1,1]]
def ka224 : Fin 2 → Fin 3 → ℤ := ![![1,0,2],![1,2,0]]
def ku224 : Fin 2 → Fin 3 → Fin 2 → ℤ := ![![![0,0],![1,0],![-1,1]],![![0,0],![-2,1],![1,0]]]
def out224 : List (List U) := output (32 : U) children224
theorem cover224 (w : X → ℝ) (hw : w ∈ space vertices basis224) (hv : good w) : Located chart out224 w := by
  apply W160IntegerNode.internal vertices rows basis224 (32 : U) fs224 ix224 cb224 children224 1 (![1,0,0] : Fin 3 → ℤ) (by decide +kernel) (vertices_ok _) (by decide +kernel)
    dd224 du224 (by decide +kernel) kd224 ka224 ku224 (by decide +kernel) (by decide +kernel) _ w hw hv
  intro j
  fin_cases j
  · exact cover085
  · exact cover089

def basis225 : Fin 3 → U := ![22,27,67]
def fs225 : Fin 4 → H := ![0,20,17,1]
def ix225 : Fin 4 → Fin 2 := ![0,0,0,1]
def cb225 : Fin 2 → Fin 2 → U := ![basis084,basis090]
def children225 : Fin 2 → List (List U) := ![out084,out090]
def dd225 : H → ℕ := ![1,1,5,5,5,5,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]
def du225 : H → Fin 4 → ℕ := ![![1,0,0,0],![0,0,0,1],![0,1,0,5],![0,0,1,5],![0,0,1,5],![0,1,0,5],![0,0,0,1],![0,0,0,0],![1,0,0,1],![1,0,0,1],![0,0,0,0],![0,0,0,0],![0,0,0,0],![0,0,0,0],![0,0,0,0],![5,0,0,0],![0,0,0,0],![0,0,1,0],![0,1,0,5],![0,0,0,0],![0,1,0,0],![0,0,1,5],![0,0,0,5],![0,0,0,10]]
def kd225 : Fin 2 → Fin 3 → ℕ := ![![1,1,1],![1,2,1]]
def ka225 : Fin 2 → Fin 3 → ℤ := ![![1,0,2],![1,2,0]]
def ku225 : Fin 2 → Fin 3 → Fin 2 → ℤ := ![![![0,0],![1,0],![-2,1]],![![0,0],![-1,1],![1,0]]]
def out225 : List (List U) := output (22 : U) children225
theorem cover225 (w : X → ℝ) (hw : w ∈ space vertices basis225) (hv : good w) : Located chart out225 w := by
  apply W160IntegerNode.internal vertices rows basis225 (22 : U) fs225 ix225 cb225 children225 1 (![1,0,0] : Fin 3 → ℤ) (by decide +kernel) (vertices_ok _) (by decide +kernel)
    dd225 du225 (by decide +kernel) kd225 ka225 ku225 (by decide +kernel) (by decide +kernel) _ w hw hv
  intro j
  fin_cases j
  · exact cover084
  · exact cover090

def basis226 : Fin 3 → U := ![58,59,67]
def fs226 : Fin 4 → H := ![15,18,21,7]
def ix226 : Fin 4 → Fin 2 := ![0,0,0,1]
def cb226 : Fin 2 → Fin 2 → U := ![basis088,basis090]
def children226 : Fin 2 → List (List U) := ![out088,out090]
def dd226 : H → ℕ := ![5,1,5,5,5,5,1,1,5,5,1,1,1,1,1,1,1,1,1,1,1,1,1,1]
def du226 : H → Fin 4 → ℕ := ![![1,0,0,5],![0,0,0,0],![0,1,0,5],![0,0,1,5],![0,0,1,5],![0,1,0,5],![0,0,0,0],![0,0,0,1],![1,0,0,5],![1,0,0,5],![0,0,0,0],![0,0,0,0],![0,0,0,0],![0,0,0,0],![0,0,0,0],![1,0,0,0],![0,0,0,0],![0,0,1,5],![0,1,0,0],![0,0,0,0],![0,1,0,5],![0,0,1,0],![0,0,0,10],![0,0,0,5]]
def kd226 : Fin 2 → Fin 3 → ℕ := ![![1,1,1],![1,2,1]]
def ka226 : Fin 2 → Fin 3 → ℤ := ![![1,0,2],![1,2,0]]
def ku226 : Fin 2 → Fin 3 → Fin 2 → ℤ := ![![![0,0],![1,0],![-2,1]],![![0,0],![-1,1],![1,0]]]
def out226 : List (List U) := output (58 : U) children226
theorem cover226 (w : X → ℝ) (hw : w ∈ space vertices basis226) (hv : good w) : Located chart out226 w := by
  apply W160IntegerNode.internal vertices rows basis226 (58 : U) fs226 ix226 cb226 children226 1 (![1,0,0] : Fin 3 → ℤ) (by decide +kernel) (vertices_ok _) (by decide +kernel)
    dd226 du226 (by decide +kernel) kd226 ka226 ku226 (by decide +kernel) (by decide +kernel) _ w hw hv
  intro j
  fin_cases j
  · exact cover088
  · exact cover090

def basis227 : Fin 3 → U := ![59,68,72]
def out227 : List (List U) := [List.ofFn basis227]
theorem cover227 (w : X → ℝ) (hw : w ∈ space vertices basis227) (hv : good w) : Located chart out227 w :=
  terminal vertices rows basis227 (![23,16,15] : Fin 3 → H) (by decide +kernel) w hw hv

def basis228 : Fin 3 → U := ![65,68,72]
def out228 : List (List U) := [List.ofFn basis228]
theorem cover228 (w : X → ℝ) (hw : w ∈ space vertices basis228) (hv : good w) : Located chart out228 w :=
  terminal vertices rows basis228 (![6,22,2] : Fin 3 → H) (by decide +kernel) w hw hv

def basis229 : Fin 3 → U := ![68,70,72]
def out229 : List (List U) := [List.ofFn basis229]
theorem cover229 (w : X → ℝ) (hw : w ∈ space vertices basis229) (hv : good w) : Located chart out229 w :=
  terminal vertices rows basis229 (![22,6,20] : Fin 3 → H) (by decide +kernel) w hw hv

def basis230 : Fin 3 → U := ![8,56,71]
def fs230 : Fin 4 → H := ![15,18,7,23]
def ix230 : Fin 4 → Fin 2 := ![0,0,0,1]
def cb230 : Fin 2 → Fin 2 → U := ![basis080,basis091]
def children230 : Fin 2 → List (List U) := ![out080,out091]
def dd230 : H → ℕ := ![5,1,5,5,1,5,5,1,5,5,1,1,1,1,1,1,1,1,1,1,1,1,1,1]
def du230 : H → Fin 4 → ℕ := ![![1,0,5,0],![0,0,0,0],![1,0,0,1],![0,0,5,1],![0,0,0,0],![1,0,0,1],![0,0,5,1],![0,0,1,0],![1,0,5,0],![1,0,0,1],![0,0,0,0],![0,0,5,1],![0,0,0,0],![0,0,5,1],![0,0,0,0],![1,0,0,0],![0,0,0,0],![0,0,0,0],![0,1,0,0],![0,0,10,0],![1,0,5,0],![0,0,5,0],![0,0,0,0],![0,0,0,1]]
def kd230 : Fin 2 → Fin 3 → ℕ := ![![1,1,1],![1,2,1]]
def ka230 : Fin 2 → Fin 3 → ℤ := ![![1,0,0],![1,1,0]]
def ku230 : Fin 2 → Fin 3 → Fin 2 → ℤ := ![![![0,0],![1,0],![0,1]],![![0,0],![2,-1],![1,0]]]
def out230 : List (List U) := output (8 : U) children230
theorem cover230 (w : X → ℝ) (hw : w ∈ space vertices basis230) (hv : good w) : Located chart out230 w := by
  apply W160IntegerNode.internal vertices rows basis230 (8 : U) fs230 ix230 cb230 children230 1 (![1,0,0] : Fin 3 → ℤ) (by decide +kernel) (vertices_ok _) (by decide +kernel)
    dd230 du230 (by decide +kernel) kd230 ka230 ku230 (by decide +kernel) (by decide +kernel) _ w hw hv
  intro j
  fin_cases j
  · exact cover080
  · exact cover091

end W160ConcreteFan
