import ArchivedMesh
set_option maxRecDepth 100000
set_option maxHeartbeats 12000000

namespace W160ConcreteFan
open scoped BigOperators
open W160ClosedMesh W160FaceFan W160MeshNodes W160SpanBasis W160SpanIntegers W160IntegerNode
def basis000 : Fin 2 → U := ![4,9]
def out000 : List (List U) := [List.ofFn basis000]
theorem cover000 (w : X → ℝ) (hw : w ∈ space vertices basis000) (hv : good w) : Located chart out000 w :=
  terminal vertices rows basis000 (![5,22] : Fin 2 → H) (by decide +kernel) w hw hv

def basis001 : Fin 2 → U := ![5,9]
def out001 : List (List U) := [List.ofFn basis001]
theorem cover001 (w : X → ℝ) (hw : w ∈ space vertices basis001) (hv : good w) : Located chart out001 w :=
  terminal vertices rows basis001 (![5,3] : Fin 2 → H) (by decide +kernel) w hw hv

def basis002 : Fin 2 → U := ![6,15]
def out002 : List (List U) := [List.ofFn basis002]
theorem cover002 (w : X → ℝ) (hw : w ∈ space vertices basis002) (hv : good w) : Located chart out002 w :=
  terminal vertices rows basis002 (![10,1] : Fin 2 → H) (by decide +kernel) w hw hv

def basis003 : Fin 2 → U := ![11,15]
def out003 : List (List U) := [List.ofFn basis003]
theorem cover003 (w : X → ℝ) (hw : w ∈ space vertices basis003) (hv : good w) : Located chart out003 w :=
  terminal vertices rows basis003 (![10,13] : Fin 2 → H) (by decide +kernel) w hw hv

def basis004 : Fin 2 → U := ![13,22]
def out004 : List (List U) := [List.ofFn basis004]
theorem cover004 (w : X → ℝ) (hw : w ∈ space vertices basis004) (hv : good w) : Located chart out004 w :=
  terminal vertices rows basis004 (![7,18] : Fin 2 → H) (by decide +kernel) w hw hv

def basis005 : Fin 2 → U := ![21,22]
def out005 : List (List U) := [List.ofFn basis005]
theorem cover005 (w : X → ℝ) (hw : w ∈ space vertices basis005) (hv : good w) : Located chart out005 w :=
  terminal vertices rows basis005 (![10,17] : Fin 2 → H) (by decide +kernel) w hw hv

def basis006 : Fin 2 → U := ![15,23]
def out006 : List (List U) := [List.ofFn basis006]
theorem cover006 (w : X → ℝ) (hw : w ∈ space vertices basis006) (hv : good w) : Located chart out006 w :=
  terminal vertices rows basis006 (![3,10] : Fin 2 → H) (by decide +kernel) w hw hv

def basis007 : Fin 2 → U := ![18,23]
def out007 : List (List U) := [List.ofFn basis007]
theorem cover007 (w : X → ℝ) (hw : w ∈ space vertices basis007) (hv : good w) : Located chart out007 w :=
  terminal vertices rows basis007 (![21,13] : Fin 2 → H) (by decide +kernel) w hw hv

def basis008 : Fin 2 → U := ![15,24]
def out008 : List (List U) := [List.ofFn basis008]
theorem cover008 (w : X → ℝ) (hw : w ∈ space vertices basis008) (hv : good w) : Located chart out008 w :=
  terminal vertices rows basis008 (![5,19] : Fin 2 → H) (by decide +kernel) w hw hv

def basis009 : Fin 2 → U := ![20,24]
def out009 : List (List U) := [List.ofFn basis009]
theorem cover009 (w : X → ℝ) (hw : w ∈ space vertices basis009) (hv : good w) : Located chart out009 w :=
  terminal vertices rows basis009 (![10,18] : Fin 2 → H) (by decide +kernel) w hw hv

def basis010 : Fin 2 → U := ![8,26]
def out010 : List (List U) := [List.ofFn basis010]
theorem cover010 (w : X → ℝ) (hw : w ∈ space vertices basis010) (hv : good w) : Located chart out010 w :=
  terminal vertices rows basis010 (![11,1] : Fin 2 → H) (by decide +kernel) w hw hv

def basis011 : Fin 2 → U := ![15,26]
def out011 : List (List U) := [List.ofFn basis011]
theorem cover011 (w : X → ℝ) (hw : w ∈ space vertices basis011) (hv : good w) : Located chart out011 w :=
  terminal vertices rows basis011 (![7,21] : Fin 2 → H) (by decide +kernel) w hw hv

def basis012 : Fin 2 → U := ![21,26]
def out012 : List (List U) := [List.ofFn basis012]
theorem cover012 (w : X → ℝ) (hw : w ∈ space vertices basis012) (hv : good w) : Located chart out012 w :=
  terminal vertices rows basis012 (![10,13] : Fin 2 → H) (by decide +kernel) w hw hv

def basis013 : Fin 2 → U := ![17,27]
def out013 : List (List U) := [List.ofFn basis013]
theorem cover013 (w : X → ℝ) (hw : w ∈ space vertices basis013) (hv : good w) : Located chart out013 w :=
  terminal vertices rows basis013 (![7,21] : Fin 2 → H) (by decide +kernel) w hw hv

def basis014 : Fin 2 → U := ![26,27]
def out014 : List (List U) := [List.ofFn basis014]
theorem cover014 (w : X → ℝ) (hw : w ∈ space vertices basis014) (hv : good w) : Located chart out014 w :=
  terminal vertices rows basis014 (![12,20] : Fin 2 → H) (by decide +kernel) w hw hv

def basis015 : Fin 2 → U := ![23,35]
def out015 : List (List U) := [List.ofFn basis015]
theorem cover015 (w : X → ℝ) (hw : w ∈ space vertices basis015) (hv : good w) : Located chart out015 w :=
  terminal vertices rows basis015 (![4,19] : Fin 2 → H) (by decide +kernel) w hw hv

def basis016 : Fin 2 → U := ![24,35]
def out016 : List (List U) := [List.ofFn basis016]
theorem cover016 (w : X → ℝ) (hw : w ∈ space vertices basis016) (hv : good w) : Located chart out016 w :=
  terminal vertices rows basis016 (![3,16] : Fin 2 → H) (by decide +kernel) w hw hv

def basis017 : Fin 2 → U := ![28,35]
def out017 : List (List U) := [List.ofFn basis017]
theorem cover017 (w : X → ℝ) (hw : w ∈ space vertices basis017) (hv : good w) : Located chart out017 w :=
  terminal vertices rows basis017 (![4,2] : Fin 2 → H) (by decide +kernel) w hw hv

def basis018 : Fin 2 → U := ![8,37]
def out018 : List (List U) := [List.ofFn basis018]
theorem cover018 (w : X → ℝ) (hw : w ∈ space vertices basis018) (hv : good w) : Located chart out018 w :=
  terminal vertices rows basis018 (![3,1] : Fin 2 → H) (by decide +kernel) w hw hv

def basis019 : Fin 2 → U := ![17,37]
def out019 : List (List U) := [List.ofFn basis019]
theorem cover019 (w : X → ℝ) (hw : w ∈ space vertices basis019) (hv : good w) : Located chart out019 w :=
  terminal vertices rows basis019 (![3,16] : Fin 2 → H) (by decide +kernel) w hw hv

def basis020 : Fin 2 → U := ![35,37]
def out020 : List (List U) := [List.ofFn basis020]
theorem cover020 (w : X → ℝ) (hw : w ∈ space vertices basis020) (hv : good w) : Located chart out020 w :=
  terminal vertices rows basis020 (![7,5] : Fin 2 → H) (by decide +kernel) w hw hv

def basis021 : Fin 2 → U := ![13,38]
def out021 : List (List U) := [List.ofFn basis021]
theorem cover021 (w : X → ℝ) (hw : w ∈ space vertices basis021) (hv : good w) : Located chart out021 w :=
  terminal vertices rows basis021 (![10,0] : Fin 2 → H) (by decide +kernel) w hw hv

def basis022 : Fin 2 → U := ![17,39]
def out022 : List (List U) := [List.ofFn basis022]
theorem cover022 (w : X → ℝ) (hw : w ∈ space vertices basis022) (hv : good w) : Located chart out022 w :=
  terminal vertices rows basis022 (![12,0] : Fin 2 → H) (by decide +kernel) w hw hv

def basis023 : Fin 2 → U := ![27,39]
def out023 : List (List U) := [List.ofFn basis023]
theorem cover023 (w : X → ℝ) (hw : w ∈ space vertices basis023) (hv : good w) : Located chart out023 w :=
  terminal vertices rows basis023 (![21,0] : Fin 2 → H) (by decide +kernel) w hw hv

def basis024 : Fin 2 → U := ![3,42]
def out024 : List (List U) := [List.ofFn basis024]
theorem cover024 (w : X → ℝ) (hw : w ∈ space vertices basis024) (hv : good w) : Located chart out024 w :=
  terminal vertices rows basis024 (![13,0] : Fin 2 → H) (by decide +kernel) w hw hv

def basis025 : Fin 2 → U := ![11,42]
def out025 : List (List U) := [List.ofFn basis025]
theorem cover025 (w : X → ℝ) (hw : w ∈ space vertices basis025) (hv : good w) : Located chart out025 w :=
  terminal vertices rows basis025 (![1,0] : Fin 2 → H) (by decide +kernel) w hw hv

def basis026 : Fin 2 → U := ![40,42]
def out026 : List (List U) := [List.ofFn basis026]
theorem cover026 (w : X → ℝ) (hw : w ∈ space vertices basis026) (hv : good w) : Located chart out026 w :=
  terminal vertices rows basis026 (![14,12] : Fin 2 → H) (by decide +kernel) w hw hv

def basis027 : Fin 2 → U := ![4,43]
def out027 : List (List U) := [List.ofFn basis027]
theorem cover027 (w : X → ℝ) (hw : w ∈ space vertices basis027) (hv : good w) : Located chart out027 w :=
  terminal vertices rows basis027 (![10,0] : Fin 2 → H) (by decide +kernel) w hw hv

def basis028 : Fin 2 → U := ![40,43]
def out028 : List (List U) := [List.ofFn basis028]
theorem cover028 (w : X → ℝ) (hw : w ∈ space vertices basis028) (hv : good w) : Located chart out028 w :=
  terminal vertices rows basis028 (![10,13] : Fin 2 → H) (by decide +kernel) w hw hv

def basis029 : Fin 2 → U := ![39,46]
def out029 : List (List U) := [List.ofFn basis029]
theorem cover029 (w : X → ℝ) (hw : w ∈ space vertices basis029) (hv : good w) : Located chart out029 w :=
  terminal vertices rows basis029 (![1,10] : Fin 2 → H) (by decide +kernel) w hw hv

def basis030 : Fin 2 → U := ![41,46]
def out030 : List (List U) := [List.ofFn basis030]
theorem cover030 (w : X → ℝ) (hw : w ∈ space vertices basis030) (hv : good w) : Located chart out030 w :=
  terminal vertices rows basis030 (![16,22] : Fin 2 → H) (by decide +kernel) w hw hv

def basis031 : Fin 2 → U := ![6,47]
def out031 : List (List U) := [List.ofFn basis031]
theorem cover031 (w : X → ℝ) (hw : w ∈ space vertices basis031) (hv : good w) : Located chart out031 w :=
  terminal vertices rows basis031 (![10,0] : Fin 2 → H) (by decide +kernel) w hw hv

def basis032 : Fin 2 → U := ![15,47]
def out032 : List (List U) := [List.ofFn basis032]
theorem cover032 (w : X → ℝ) (hw : w ∈ space vertices basis032) (hv : good w) : Located chart out032 w :=
  terminal vertices rows basis032 (![1,0] : Fin 2 → H) (by decide +kernel) w hw hv

def basis033 : Fin 2 → U := ![43,47]
def out033 : List (List U) := [List.ofFn basis033]
theorem cover033 (w : X → ℝ) (hw : w ∈ space vertices basis033) (hv : good w) : Located chart out033 w :=
  terminal vertices rows basis033 (![14,12] : Fin 2 → H) (by decide +kernel) w hw hv

def basis034 : Fin 2 → U := ![34,48]
def out034 : List (List U) := [List.ofFn basis034]
theorem cover034 (w : X → ℝ) (hw : w ∈ space vertices basis034) (hv : good w) : Located chart out034 w :=
  terminal vertices rows basis034 (![12,0] : Fin 2 → H) (by decide +kernel) w hw hv

def basis035 : Fin 2 → U := ![43,48]
def out035 : List (List U) := [List.ofFn basis035]
theorem cover035 (w : X → ℝ) (hw : w ∈ space vertices basis035) (hv : good w) : Located chart out035 w :=
  terminal vertices rows basis035 (![11,1] : Fin 2 → H) (by decide +kernel) w hw hv

def basis036 : Fin 2 → U := ![31,49]
def out036 : List (List U) := [List.ofFn basis036]
theorem cover036 (w : X → ℝ) (hw : w ∈ space vertices basis036) (hv : good w) : Located chart out036 w :=
  terminal vertices rows basis036 (![10,0] : Fin 2 → H) (by decide +kernel) w hw hv

def basis037 : Fin 2 → U := ![40,49]
def out037 : List (List U) := [List.ofFn basis037]
theorem cover037 (w : X → ℝ) (hw : w ∈ space vertices basis037) (hv : good w) : Located chart out037 w :=
  terminal vertices rows basis037 (![10,1] : Fin 2 → H) (by decide +kernel) w hw hv

def basis038 : Fin 2 → U := ![7,53]
def out038 : List (List U) := [List.ofFn basis038]
theorem cover038 (w : X → ℝ) (hw : w ∈ space vertices basis038) (hv : good w) : Located chart out038 w :=
  terminal vertices rows basis038 (![12,0] : Fin 2 → H) (by decide +kernel) w hw hv

def basis039 : Fin 2 → U := ![40,53]
def out039 : List (List U) := [List.ofFn basis039]
theorem cover039 (w : X → ℝ) (hw : w ∈ space vertices basis039) (hv : good w) : Located chart out039 w :=
  terminal vertices rows basis039 (![4,13] : Fin 2 → H) (by decide +kernel) w hw hv

def basis040 : Fin 2 → U := ![43,55]
def out040 : List (List U) := [List.ofFn basis040]
theorem cover040 (w : X → ℝ) (hw : w ∈ space vertices basis040) (hv : good w) : Located chart out040 w :=
  terminal vertices rows basis040 (![4,19] : Fin 2 → H) (by decide +kernel) w hw hv

def basis041 : Fin 2 → U := ![53,55]
def out041 : List (List U) := [List.ofFn basis041]
theorem cover041 (w : X → ℝ) (hw : w ∈ space vertices basis041) (hv : good w) : Located chart out041 w :=
  terminal vertices rows basis041 (![10,17] : Fin 2 → H) (by decide +kernel) w hw hv

def basis042 : Fin 2 → U := ![44,56]
def out042 : List (List U) := [List.ofFn basis042]
theorem cover042 (w : X → ℝ) (hw : w ∈ space vertices basis042) (hv : good w) : Located chart out042 w :=
  terminal vertices rows basis042 (![4,20] : Fin 2 → H) (by decide +kernel) w hw hv

def basis043 : Fin 2 → U := ![55,56]
def out043 : List (List U) := [List.ofFn basis043]
theorem cover043 (w : X → ℝ) (hw : w ∈ space vertices basis043) (hv : good w) : Located chart out043 w :=
  terminal vertices rows basis043 (![14,21] : Fin 2 → H) (by decide +kernel) w hw hv

def basis044 : Fin 2 → U := ![9,57]
def out044 : List (List U) := [List.ofFn basis044]
theorem cover044 (w : X → ℝ) (hw : w ∈ space vertices basis044) (hv : good w) : Located chart out044 w :=
  terminal vertices rows basis044 (![12,0] : Fin 2 → H) (by decide +kernel) w hw hv

def basis045 : Fin 2 → U := ![43,57]
def out045 : List (List U) := [List.ofFn basis045]
theorem cover045 (w : X → ℝ) (hw : w ∈ space vertices basis045) (hv : good w) : Located chart out045 w :=
  terminal vertices rows basis045 (![6,20] : Fin 2 → H) (by decide +kernel) w hw hv

def basis046 : Fin 2 → U := ![54,57]
def out046 : List (List U) := [List.ofFn basis046]
theorem cover046 (w : X → ℝ) (hw : w ∈ space vertices basis046) (hv : good w) : Located chart out046 w :=
  terminal vertices rows basis046 (![10,13] : Fin 2 → H) (by decide +kernel) w hw hv

def basis047 : Fin 2 → U := ![38,58]
def out047 : List (List U) := [List.ofFn basis047]
theorem cover047 (w : X → ℝ) (hw : w ∈ space vertices basis047) (hv : good w) : Located chart out047 w :=
  terminal vertices rows basis047 (![1,20] : Fin 2 → H) (by decide +kernel) w hw hv

def basis048 : Fin 2 → U := ![45,58]
def out048 : List (List U) := [List.ofFn basis048]
theorem cover048 (w : X → ℝ) (hw : w ∈ space vertices basis048) (hv : good w) : Located chart out048 w :=
  terminal vertices rows basis048 (![6,20] : Fin 2 → H) (by decide +kernel) w hw hv

def basis049 : Fin 2 → U := ![57,58]
def out049 : List (List U) := [List.ofFn basis049]
theorem cover049 (w : X → ℝ) (hw : w ∈ space vertices basis049) (hv : good w) : Located chart out049 w :=
  terminal vertices rows basis049 (![11,21] : Fin 2 → H) (by decide +kernel) w hw hv

def basis050 : Fin 2 → U := ![39,59]
def out050 : List (List U) := [List.ofFn basis050]
theorem cover050 (w : X → ℝ) (hw : w ∈ space vertices basis050) (hv : good w) : Located chart out050 w :=
  terminal vertices rows basis050 (![1,17] : Fin 2 → H) (by decide +kernel) w hw hv

def basis051 : Fin 2 → U := ![46,59]
def out051 : List (List U) := [List.ofFn basis051]
theorem cover051 (w : X → ℝ) (hw : w ∈ space vertices basis051) (hv : good w) : Located chart out051 w :=
  terminal vertices rows basis051 (![6,17] : Fin 2 → H) (by decide +kernel) w hw hv

def basis052 : Fin 2 → U := ![54,59]
def out052 : List (List U) := [List.ofFn basis052]
theorem cover052 (w : X → ℝ) (hw : w ∈ space vertices basis052) (hv : good w) : Located chart out052 w :=
  terminal vertices rows basis052 (![10,18] : Fin 2 → H) (by decide +kernel) w hw hv

def basis053 : Fin 2 → U := ![58,59]
def out053 : List (List U) := [List.ofFn basis053]
theorem cover053 (w : X → ℝ) (hw : w ∈ space vertices basis053) (hv : good w) : Located chart out053 w :=
  terminal vertices rows basis053 (![21,18] : Fin 2 → H) (by decide +kernel) w hw hv

def basis054 : Fin 2 → U := ![18,61]
def out054 : List (List U) := [List.ofFn basis054]
theorem cover054 (w : X → ℝ) (hw : w ∈ space vertices basis054) (hv : good w) : Located chart out054 w :=
  terminal vertices rows basis054 (![21,0] : Fin 2 → H) (by decide +kernel) w hw hv

def basis055 : Fin 2 → U := ![19,61]
def out055 : List (List U) := [List.ofFn basis055]
theorem cover055 (w : X → ℝ) (hw : w ∈ space vertices basis055) (hv : good w) : Located chart out055 w :=
  terminal vertices rows basis055 (![22,0] : Fin 2 → H) (by decide +kernel) w hw hv

def basis056 : Fin 2 → U := ![49,62]
def out056 : List (List U) := [List.ofFn basis056]
theorem cover056 (w : X → ℝ) (hw : w ∈ space vertices basis056) (hv : good w) : Located chart out056 w :=
  terminal vertices rows basis056 (![4,11] : Fin 2 → H) (by decide +kernel) w hw hv

def basis057 : Fin 2 → U := ![53,62]
def out057 : List (List U) := [List.ofFn basis057]
theorem cover057 (w : X → ℝ) (hw : w ∈ space vertices basis057) (hv : good w) : Located chart out057 w :=
  terminal vertices rows basis057 (![10,1] : Fin 2 → H) (by decide +kernel) w hw hv

def basis058 : Fin 2 → U := ![20,63]
def out058 : List (List U) := [List.ofFn basis058]
theorem cover058 (w : X → ℝ) (hw : w ∈ space vertices basis058) (hv : good w) : Located chart out058 w :=
  terminal vertices rows basis058 (![10,0] : Fin 2 → H) (by decide +kernel) w hw hv

def basis059 : Fin 2 → U := ![24,63]
def out059 : List (List U) := [List.ofFn basis059]
theorem cover059 (w : X → ℝ) (hw : w ∈ space vertices basis059) (hv : good w) : Located chart out059 w :=
  terminal vertices rows basis059 (![18,0] : Fin 2 → H) (by decide +kernel) w hw hv

def basis060 : Fin 2 → U := ![25,63]
def out060 : List (List U) := [List.ofFn basis060]
theorem cover060 (w : X → ℝ) (hw : w ∈ space vertices basis060) (hv : good w) : Located chart out060 w :=
  terminal vertices rows basis060 (![22,0] : Fin 2 → H) (by decide +kernel) w hw hv

def basis061 : Fin 2 → U := ![52,65]
def out061 : List (List U) := [List.ofFn basis061]
theorem cover061 (w : X → ℝ) (hw : w ∈ space vertices basis061) (hv : good w) : Located chart out061 w :=
  terminal vertices rows basis061 (![13,15] : Fin 2 → H) (by decide +kernel) w hw hv

def basis062 : Fin 2 → U := ![52,66]
def out062 : List (List U) := [List.ofFn basis062]
theorem cover062 (w : X → ℝ) (hw : w ∈ space vertices basis062) (hv : good w) : Located chart out062 w :=
  terminal vertices rows basis062 (![4,19] : Fin 2 → H) (by decide +kernel) w hw hv

def basis063 : Fin 2 → U := ![55,66]
def out063 : List (List U) := [List.ofFn basis063]
theorem cover063 (w : X → ℝ) (hw : w ∈ space vertices basis063) (hv : good w) : Located chart out063 w :=
  terminal vertices rows basis063 (![2,16] : Fin 2 → H) (by decide +kernel) w hw hv

def basis064 : Fin 2 → U := ![64,66]
def out064 : List (List U) := [List.ofFn basis064]
theorem cover064 (w : X → ℝ) (hw : w ∈ space vertices basis064) (hv : good w) : Located chart out064 w :=
  terminal vertices rows basis064 (![5,3] : Fin 2 → H) (by decide +kernel) w hw hv

def basis065 : Fin 2 → U := ![47,67]
def out065 : List (List U) := [List.ofFn basis065]
theorem cover065 (w : X → ℝ) (hw : w ∈ space vertices basis065) (hv : good w) : Located chart out065 w :=
  terminal vertices rows basis065 (![2,21] : Fin 2 → H) (by decide +kernel) w hw hv

def basis066 : Fin 2 → U := ![63,67]
def out066 : List (List U) := [List.ofFn basis066]
theorem cover066 (w : X → ℝ) (hw : w ∈ space vertices basis066) (hv : good w) : Located chart out066 w :=
  terminal vertices rows basis066 (![1,17] : Fin 2 → H) (by decide +kernel) w hw hv

def basis067 : Fin 2 → U := ![9,68]
def out067 : List (List U) := [List.ofFn basis067]
theorem cover067 (w : X → ℝ) (hw : w ∈ space vertices basis067) (hv : good w) : Located chart out067 w :=
  terminal vertices rows basis067 (![2,0] : Fin 2 → H) (by decide +kernel) w hw hv

def basis068 : Fin 2 → U := ![12,68]
def out068 : List (List U) := [List.ofFn basis068]
theorem cover068 (w : X → ℝ) (hw : w ∈ space vertices basis068) (hv : good w) : Located chart out068 w :=
  terminal vertices rows basis068 (![1,0] : Fin 2 → H) (by decide +kernel) w hw hv

def basis069 : Fin 2 → U := ![38,68]
def out069 : List (List U) := [List.ofFn basis069]
theorem cover069 (w : X → ℝ) (hw : w ∈ space vertices basis069) (hv : good w) : Located chart out069 w :=
  terminal vertices rows basis069 (![1,16] : Fin 2 → H) (by decide +kernel) w hw hv

def basis070 : Fin 2 → U := ![51,68]
def out070 : List (List U) := [List.ofFn basis070]
theorem cover070 (w : X → ℝ) (hw : w ∈ space vertices basis070) (hv : good w) : Located chart out070 w :=
  terminal vertices rows basis070 (![5,22] : Fin 2 → H) (by decide +kernel) w hw hv

def basis071 : Fin 2 → U := ![59,68]
def out071 : List (List U) := [List.ofFn basis071]
theorem cover071 (w : X → ℝ) (hw : w ∈ space vertices basis071) (hv : good w) : Located chart out071 w :=
  terminal vertices rows basis071 (![2,16] : Fin 2 → H) (by decide +kernel) w hw hv

def basis072 : Fin 2 → U := ![66,68]
def out072 : List (List U) := [List.ofFn basis072]
theorem cover072 (w : X → ℝ) (hw : w ∈ space vertices basis072) (hv : good w) : Located chart out072 w :=
  terminal vertices rows basis072 (![6,4] : Fin 2 → H) (by decide +kernel) w hw hv

def basis073 : Fin 2 → U := ![67,68]
def out073 : List (List U) := [List.ofFn basis073]
theorem cover073 (w : X → ℝ) (hw : w ∈ space vertices basis073) (hv : good w) : Located chart out073 w :=
  terminal vertices rows basis073 (![8,7] : Fin 2 → H) (by decide +kernel) w hw hv

def basis074 : Fin 2 → U := ![42,69]
def out074 : List (List U) := [List.ofFn basis074]
theorem cover074 (w : X → ℝ) (hw : w ∈ space vertices basis074) (hv : good w) : Located chart out074 w :=
  terminal vertices rows basis074 (![12,19] : Fin 2 → H) (by decide +kernel) w hw hv

def basis075 : Fin 2 → U := ![47,70]
def out075 : List (List U) := [List.ofFn basis075]
theorem cover075 (w : X → ℝ) (hw : w ∈ space vertices basis075) (hv : good w) : Located chart out075 w :=
  terminal vertices rows basis075 (![12,16] : Fin 2 → H) (by decide +kernel) w hw hv

def basis076 : Fin 2 → U := ![65,70]
def out076 : List (List U) := [List.ofFn basis076]
theorem cover076 (w : X → ℝ) (hw : w ∈ space vertices basis076) (hv : good w) : Located chart out076 w :=
  terminal vertices rows basis076 (![10,2] : Fin 2 → H) (by decide +kernel) w hw hv

def basis077 : Fin 2 → U := ![68,70]
def out077 : List (List U) := [List.ofFn basis077]
theorem cover077 (w : X → ℝ) (hw : w ∈ space vertices basis077) (hv : good w) : Located chart out077 w :=
  terminal vertices rows basis077 (![22,2] : Fin 2 → H) (by decide +kernel) w hw hv

def basis078 : Fin 2 → U := ![7,71]
def out078 : List (List U) := [List.ofFn basis078]
theorem cover078 (w : X → ℝ) (hw : w ∈ space vertices basis078) (hv : good w) : Located chart out078 w :=
  terminal vertices rows basis078 (![12,0] : Fin 2 → H) (by decide +kernel) w hw hv

def basis079 : Fin 2 → U := ![53,71]
def out079 : List (List U) := [List.ofFn basis079]
theorem cover079 (w : X → ℝ) (hw : w ∈ space vertices basis079) (hv : good w) : Located chart out079 w :=
  terminal vertices rows basis079 (![10,15] : Fin 2 → H) (by decide +kernel) w hw hv

def basis080 : Fin 2 → U := ![56,71]
def out080 : List (List U) := [List.ofFn basis080]
theorem cover080 (w : X → ℝ) (hw : w ∈ space vertices basis080) (hv : good w) : Located chart out080 w :=
  terminal vertices rows basis080 (![23,15] : Fin 2 → H) (by decide +kernel) w hw hv

def basis081 : Fin 2 → U := ![62,71]
def out081 : List (List U) := [List.ofFn basis081]
theorem cover081 (w : X → ℝ) (hw : w ∈ space vertices basis081) (hv : good w) : Located chart out081 w :=
  terminal vertices rows basis081 (![1,15] : Fin 2 → H) (by decide +kernel) w hw hv

def basis082 : Fin 2 → U := ![69,71]
def out082 : List (List U) := [List.ofFn basis082]
theorem cover082 (w : X → ℝ) (hw : w ∈ space vertices basis082) (hv : good w) : Located chart out082 w :=
  terminal vertices rows basis082 (![4,13] : Fin 2 → H) (by decide +kernel) w hw hv

def basis083 : Fin 2 → U := ![6,72]
def out083 : List (List U) := [List.ofFn basis083]
theorem cover083 (w : X → ℝ) (hw : w ∈ space vertices basis083) (hv : good w) : Located chart out083 w :=
  terminal vertices rows basis083 (![3,0] : Fin 2 → H) (by decide +kernel) w hw hv

def basis084 : Fin 2 → U := ![27,72]
def out084 : List (List U) := [List.ofFn basis084]
theorem cover084 (w : X → ℝ) (hw : w ∈ space vertices basis084) (hv : good w) : Located chart out084 w :=
  terminal vertices rows basis084 (![1,0] : Fin 2 → H) (by decide +kernel) w hw hv

def basis085 : Fin 2 → U := ![36,72]
def out085 : List (List U) := [List.ofFn basis085]
theorem cover085 (w : X → ℝ) (hw : w ∈ space vertices basis085) (hv : good w) : Located chart out085 w :=
  terminal vertices rows basis085 (![1,0] : Fin 2 → H) (by decide +kernel) w hw hv

def basis086 : Fin 2 → U := ![39,72]
def out086 : List (List U) := [List.ofFn basis086]
theorem cover086 (w : X → ℝ) (hw : w ∈ space vertices basis086) (hv : good w) : Located chart out086 w :=
  terminal vertices rows basis086 (![1,15] : Fin 2 → H) (by decide +kernel) w hw hv

def basis087 : Fin 2 → U := ![42,72]
def out087 : List (List U) := [List.ofFn basis087]
theorem cover087 (w : X → ℝ) (hw : w ∈ space vertices basis087) (hv : good w) : Located chart out087 w :=
  terminal vertices rows basis087 (![3,18] : Fin 2 → H) (by decide +kernel) w hw hv

def basis088 : Fin 2 → U := ![59,72]
def out088 : List (List U) := [List.ofFn basis088]
theorem cover088 (w : X → ℝ) (hw : w ∈ space vertices basis088) (hv : good w) : Located chart out088 w :=
  terminal vertices rows basis088 (![3,15] : Fin 2 → H) (by decide +kernel) w hw hv

def basis089 : Fin 2 → U := ![61,72]
def out089 : List (List U) := [List.ofFn basis089]
theorem cover089 (w : X → ℝ) (hw : w ∈ space vertices basis089) (hv : good w) : Located chart out089 w :=
  terminal vertices rows basis089 (![1,20] : Fin 2 → H) (by decide +kernel) w hw hv

def basis090 : Fin 2 → U := ![67,72]
def out090 : List (List U) := [List.ofFn basis090]
theorem cover090 (w : X → ℝ) (hw : w ∈ space vertices basis090) (hv : good w) : Located chart out090 w :=
  terminal vertices rows basis090 (![3,2] : Fin 2 → H) (by decide +kernel) w hw hv

def basis091 : Fin 2 → U := ![71,72]
def out091 : List (List U) := [List.ofFn basis091]
theorem cover091 (w : X → ℝ) (hw : w ∈ space vertices basis091) (hv : good w) : Located chart out091 w :=
  terminal vertices rows basis091 (![3,18] : Fin 2 → H) (by decide +kernel) w hw hv

def basis092 : Fin 2 → U := ![16,73]
def out092 : List (List U) := [List.ofFn basis092]
theorem cover092 (w : X → ℝ) (hw : w ∈ space vertices basis092) (hv : good w) : Located chart out092 w :=
  terminal vertices rows basis092 (![1,0] : Fin 2 → H) (by decide +kernel) w hw hv

def basis093 : Fin 2 → U := ![39,73]
def out093 : List (List U) := [List.ofFn basis093]
theorem cover093 (w : X → ℝ) (hw : w ∈ space vertices basis093) (hv : good w) : Located chart out093 w :=
  terminal vertices rows basis093 (![1,19] : Fin 2 → H) (by decide +kernel) w hw hv

def basis094 : Fin 2 → U := ![56,73]
def out094 : List (List U) := [List.ofFn basis094]
theorem cover094 (w : X → ℝ) (hw : w ∈ space vertices basis094) (hv : good w) : Located chart out094 w :=
  terminal vertices rows basis094 (![3,22] : Fin 2 → H) (by decide +kernel) w hw hv

def basis095 : Fin 2 → U := ![58,73]
def out095 : List (List U) := [List.ofFn basis095]
theorem cover095 (w : X → ℝ) (hw : w ∈ space vertices basis095) (hv : good w) : Located chart out095 w :=
  terminal vertices rows basis095 (![3,19] : Fin 2 → H) (by decide +kernel) w hw hv

def basis096 : Fin 2 → U := ![72,73]
def out096 : List (List U) := [List.ofFn basis096]
theorem cover096 (w : X → ℝ) (hw : w ∈ space vertices basis096) (hv : good w) : Located chart out096 w :=
  terminal vertices rows basis096 (![9,7] : Fin 2 → H) (by decide +kernel) w hw hv

def basis097 : Fin 2 → U := ![15,74]
def out097 : List (List U) := [List.ofFn basis097]
theorem cover097 (w : X → ℝ) (hw : w ∈ space vertices basis097) (hv : good w) : Located chart out097 w :=
  terminal vertices rows basis097 (![12,0] : Fin 2 → H) (by decide +kernel) w hw hv

def basis098 : Fin 2 → U := ![48,74]
def out098 : List (List U) := [List.ofFn basis098]
theorem cover098 (w : X → ℝ) (hw : w ∈ space vertices basis098) (hv : good w) : Located chart out098 w :=
  terminal vertices rows basis098 (![14,15] : Fin 2 → H) (by decide +kernel) w hw hv

def basis099 : Fin 2 → U := ![61,74]
def out099 : List (List U) := [List.ofFn basis099]
theorem cover099 (w : X → ℝ) (hw : w ∈ space vertices basis099) (hv : good w) : Located chart out099 w :=
  terminal vertices rows basis099 (![10,3] : Fin 2 → H) (by decide +kernel) w hw hv

def basis100 : Fin 2 → U := ![67,74]
def out100 : List (List U) := [List.ofFn basis100]
theorem cover100 (w : X → ℝ) (hw : w ∈ space vertices basis100) (hv : good w) : Located chart out100 w :=
  terminal vertices rows basis100 (![21,1] : Fin 2 → H) (by decide +kernel) w hw hv

def basis101 : Fin 2 → U := ![68,74]
def out101 : List (List U) := [List.ofFn basis101]
theorem cover101 (w : X → ℝ) (hw : w ∈ space vertices basis101) (hv : good w) : Located chart out101 w :=
  terminal vertices rows basis101 (![22,1] : Fin 2 → H) (by decide +kernel) w hw hv

def basis102 : Fin 2 → U := ![70,74]
def out102 : List (List U) := [List.ofFn basis102]
theorem cover102 (w : X → ℝ) (hw : w ∈ space vertices basis102) (hv : good w) : Located chart out102 w :=
  terminal vertices rows basis102 (![11,1] : Fin 2 → H) (by decide +kernel) w hw hv

def basis103 : Fin 2 → U := ![11,75]
def out103 : List (List U) := [List.ofFn basis103]
theorem cover103 (w : X → ℝ) (hw : w ∈ space vertices basis103) (hv : good w) : Located chart out103 w :=
  terminal vertices rows basis103 (![10,0] : Fin 2 → H) (by decide +kernel) w hw hv

def basis104 : Fin 2 → U := ![49,75]
def out104 : List (List U) := [List.ofFn basis104]
theorem cover104 (w : X → ℝ) (hw : w ∈ space vertices basis104) (hv : good w) : Located chart out104 w :=
  terminal vertices rows basis104 (![14,15] : Fin 2 → H) (by decide +kernel) w hw hv

def basis105 : Fin 2 → U := ![63,75]
def out105 : List (List U) := [List.ofFn basis105]
theorem cover105 (w : X → ℝ) (hw : w ∈ space vertices basis105) (hv : good w) : Located chart out105 w :=
  terminal vertices rows basis105 (![12,5] : Fin 2 → H) (by decide +kernel) w hw hv

def basis106 : Fin 2 → U := ![69,75]
def out106 : List (List U) := [List.ofFn basis106]
theorem cover106 (w : X → ℝ) (hw : w ∈ space vertices basis106) (hv : good w) : Located chart out106 w :=
  terminal vertices rows basis106 (![10,1] : Fin 2 → H) (by decide +kernel) w hw hv

def basis107 : Fin 2 → U := ![71,75]
def out107 : List (List U) := [List.ofFn basis107]
theorem cover107 (w : X → ℝ) (hw : w ∈ space vertices basis107) (hv : good w) : Located chart out107 w :=
  terminal vertices rows basis107 (![11,1] : Fin 2 → H) (by decide +kernel) w hw hv

def basis108 : Fin 2 → U := ![72,75]
def out108 : List (List U) := [List.ofFn basis108]
theorem cover108 (w : X → ℝ) (hw : w ∈ space vertices basis108) (hv : good w) : Located chart out108 w :=
  terminal vertices rows basis108 (![18,1] : Fin 2 → H) (by decide +kernel) w hw hv

def basis109 : Fin 2 → U := ![73,75]
def out109 : List (List U) := [List.ofFn basis109]
theorem cover109 (w : X → ℝ) (hw : w ∈ space vertices basis109) (hv : good w) : Located chart out109 w :=
  terminal vertices rows basis109 (![22,1] : Fin 2 → H) (by decide +kernel) w hw hv

def basis110 : Fin 2 → U := ![28,76]
def out110 : List (List U) := [List.ofFn basis110]
theorem cover110 (w : X → ℝ) (hw : w ∈ space vertices basis110) (hv : good w) : Located chart out110 w :=
  terminal vertices rows basis110 (![4,0] : Fin 2 → H) (by decide +kernel) w hw hv

def basis111 : Fin 2 → U := ![35,76]
def out111 : List (List U) := [List.ofFn basis111]
theorem cover111 (w : X → ℝ) (hw : w ∈ space vertices basis111) (hv : good w) : Located chart out111 w :=
  terminal vertices rows basis111 (![2,0] : Fin 2 → H) (by decide +kernel) w hw hv

def basis112 : Fin 2 → U := ![48,76]
def out112 : List (List U) := [List.ofFn basis112]
theorem cover112 (w : X → ℝ) (hw : w ∈ space vertices basis112) (hv : good w) : Located chart out112 w :=
  terminal vertices rows basis112 (![2,19] : Fin 2 → H) (by decide +kernel) w hw hv

def basis113 : Fin 2 → U := ![60,76]
def out113 : List (List U) := [List.ofFn basis113]
theorem cover113 (w : X → ℝ) (hw : w ∈ space vertices basis113) (hv : good w) : Located chart out113 w :=
  terminal vertices rows basis113 (![3,19] : Fin 2 → H) (by decide +kernel) w hw hv

def basis114 : Fin 2 → U := ![61,76]
def out114 : List (List U) := [List.ofFn basis114]
theorem cover114 (w : X → ℝ) (hw : w ∈ space vertices basis114) (hv : good w) : Located chart out114 w :=
  terminal vertices rows basis114 (![2,19] : Fin 2 → H) (by decide +kernel) w hw hv

def basis115 : Fin 2 → U := ![66,76]
def out115 : List (List U) := [List.ofFn basis115]
theorem cover115 (w : X → ℝ) (hw : w ∈ space vertices basis115) (hv : good w) : Located chart out115 w :=
  terminal vertices rows basis115 (![3,1] : Fin 2 → H) (by decide +kernel) w hw hv

def basis116 : Fin 2 → U := ![68,76]
def out116 : List (List U) := [List.ofFn basis116]
theorem cover116 (w : X → ℝ) (hw : w ∈ space vertices basis116) (hv : good w) : Located chart out116 w :=
  terminal vertices rows basis116 (![3,1] : Fin 2 → H) (by decide +kernel) w hw hv

def basis117 : Fin 2 → U := ![74,76]
def out117 : List (List U) := [List.ofFn basis117]
theorem cover117 (w : X → ℝ) (hw : w ∈ space vertices basis117) (hv : good w) : Located chart out117 w :=
  terminal vertices rows basis117 (![2,19] : Fin 2 → H) (by decide +kernel) w hw hv

def basis118 : Fin 2 → U := ![28,77]
def out118 : List (List U) := [List.ofFn basis118]
theorem cover118 (w : X → ℝ) (hw : w ∈ space vertices basis118) (hv : good w) : Located chart out118 w :=
  terminal vertices rows basis118 (![4,0] : Fin 2 → H) (by decide +kernel) w hw hv

def basis119 : Fin 2 → U := ![30,77]
def out119 : List (List U) := [List.ofFn basis119]
theorem cover119 (w : X → ℝ) (hw : w ∈ space vertices basis119) (hv : good w) : Located chart out119 w :=
  terminal vertices rows basis119 (![3,0] : Fin 2 → H) (by decide +kernel) w hw hv

def basis120 : Fin 2 → U := ![35,77]
def out120 : List (List U) := [List.ofFn basis120]
theorem cover120 (w : X → ℝ) (hw : w ∈ space vertices basis120) (hv : good w) : Located chart out120 w :=
  terminal vertices rows basis120 (![2,0] : Fin 2 → H) (by decide +kernel) w hw hv

def basis121 : Fin 2 → U := ![37,77]
def out121 : List (List U) := [List.ofFn basis121]
theorem cover121 (w : X → ℝ) (hw : w ∈ space vertices basis121) (hv : good w) : Located chart out121 w :=
  terminal vertices rows basis121 (![2,0] : Fin 2 → H) (by decide +kernel) w hw hv

def basis122 : Fin 2 → U := ![49,77]
def out122 : List (List U) := [List.ofFn basis122]
theorem cover122 (w : X → ℝ) (hw : w ∈ space vertices basis122) (hv : good w) : Located chart out122 w :=
  terminal vertices rows basis122 (![2,16] : Fin 2 → H) (by decide +kernel) w hw hv

def basis123 : Fin 2 → U := ![56,77]
def out123 : List (List U) := [List.ofFn basis123]
theorem cover123 (w : X → ℝ) (hw : w ∈ space vertices basis123) (hv : good w) : Located chart out123 w :=
  terminal vertices rows basis123 (![2,1] : Fin 2 → H) (by decide +kernel) w hw hv

def basis124 : Fin 2 → U := ![62,77]
def out124 : List (List U) := [List.ofFn basis124]
theorem cover124 (w : X → ℝ) (hw : w ∈ space vertices basis124) (hv : good w) : Located chart out124 w :=
  terminal vertices rows basis124 (![2,16] : Fin 2 → H) (by decide +kernel) w hw hv

def basis125 : Fin 2 → U := ![63,77]
def out125 : List (List U) := [List.ofFn basis125]
theorem cover125 (w : X → ℝ) (hw : w ∈ space vertices basis125) (hv : good w) : Located chart out125 w :=
  terminal vertices rows basis125 (![2,16] : Fin 2 → H) (by decide +kernel) w hw hv

def basis126 : Fin 2 → U := ![64,77]
def out126 : List (List U) := [List.ofFn basis126]
theorem cover126 (w : X → ℝ) (hw : w ∈ space vertices basis126) (hv : good w) : Located chart out126 w :=
  terminal vertices rows basis126 (![5,1] : Fin 2 → H) (by decide +kernel) w hw hv

def basis127 : Fin 2 → U := ![66,77]
def out127 : List (List U) := [List.ofFn basis127]
theorem cover127 (w : X → ℝ) (hw : w ∈ space vertices basis127) (hv : good w) : Located chart out127 w :=
  terminal vertices rows basis127 (![3,1] : Fin 2 → H) (by decide +kernel) w hw hv

def basis128 : Fin 2 → U := ![75,77]
def out128 : List (List U) := [List.ofFn basis128]
theorem cover128 (w : X → ℝ) (hw : w ∈ space vertices basis128) (hv : good w) : Located chart out128 w :=
  terminal vertices rows basis128 (![2,16] : Fin 2 → H) (by decide +kernel) w hw hv

end W160ConcreteFan
