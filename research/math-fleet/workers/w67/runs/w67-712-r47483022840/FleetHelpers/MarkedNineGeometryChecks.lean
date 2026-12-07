prelude
import FleetHelpers.RebuiltNine
namespace FleetHelpers.MarkedNineGeometryChecks
open FleetHelpers.MarkedCore
open FleetHelpers.RebuiltNine
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000000

private theorem verifyCons {α : Type} {check : α → Bool} {x : α} {xs : List α}
    (h : check x=true) (tail : every check xs=true) : every check (x::xs)=true := by
  simp [every,h,tail]

private theorem verifyJoin {α : Type} {check : α → Bool} {a b : List α}
    (h : every check a=true) (j : every check b=true) : every check (a++b)=true := by
  induction a with
  | nil => exact j
  | cons x xs ih =>
    have e : check x=true ∧ every check xs=true := by simpa [every] using h
    exact verifyCons e.1 (ih e.2)

private theorem map000 : testWitness ⟨78078, 76, 0, 181896⟩=true := by decide +kernel
private theorem map001 : testWitness ⟨81102, 1036, 0, 153224⟩=true := by decide +kernel
private theorem map002 : testWitness ⟨81144, 1092, 0, 120968⟩=true := by decide +kernel
private theorem map003 : testWitness ⟨81150, 1100, 1, 181896⟩=true := by decide +kernel
private theorem map004 : testWitness ⟨84413, 82, 0, 181448⟩=true := by decide +kernel
private theorem map005 : testWitness ⟨86507, 84, 0, 177409⟩=true := by decide +kernel
private theorem map006 : testWitness ⟨93485, 1042, 0, 152776⟩=true := by decide +kernel
private def group000 : List Witness := [⟨78078, 76, 0, 181896⟩, ⟨81102, 1036, 0, 153224⟩, ⟨81144, 1092, 0, 120968⟩, ⟨81150, 1100, 1, 181896⟩, ⟨84413, 82, 0, 181448⟩, ⟨86507, 84, 0, 177409⟩, ⟨93485, 1042, 0, 152776⟩]
private theorem group000OK : every testWitness group000=true :=
  verifyCons map000 (verifyCons map001 (verifyCons map002 (verifyCons map003 (verifyCons map004 (verifyCons map005 (verifyCons map006 (rfl)))))))

private theorem map007 : testWitness ⟨93624, 1104, 0, 88264⟩=true := by decide +kernel
private theorem map008 : testWitness ⟨93629, 1106, 1, 181448⟩=true := by decide +kernel
private theorem map009 : testWitness ⟨96587, 1044, 0, 144705⟩=true := by decide +kernel
private theorem map010 : testWitness ⟨96747, 1108, 2, 181896⟩=true := by decide +kernel
private theorem map011 : testWitness ⟨97784, 1108, 2, 109313⟩=true := by decide +kernel
private theorem map012 : testWitness ⟨100027, 97, 0, 180944⟩=true := by decide +kernel
private theorem map013 : testWitness ⟨103133, 100, 0, 176898⟩=true := by decide +kernel
private def group007 : List Witness := [⟨93624, 1104, 0, 88264⟩, ⟨93629, 1106, 1, 181448⟩, ⟨96587, 1044, 0, 144705⟩, ⟨96747, 1108, 2, 181896⟩, ⟨97784, 1108, 2, 109313⟩, ⟨100027, 97, 0, 180944⟩, ⟨103133, 100, 0, 176898⟩]
private theorem group007OK : every testWitness group007=true :=
  verifyCons map007 (verifyCons map008 (verifyCons map009 (verifyCons map010 (verifyCons map011 (verifyCons map012 (verifyCons map013 (rfl)))))))

private theorem map014 : testWitness ⟨110107, 1057, 0, 152272⟩=true := by decide +kernel
private theorem map015 : testWitness ⟨110264, 1120, 0, 55504⟩=true := by decide +kernel
private theorem map016 : testWitness ⟨110267, 1121, 1, 180944⟩=true := by decide +kernel
private theorem map017 : testWitness ⟨112205, 1060, 0, 144194⟩=true := by decide +kernel
private theorem map018 : testWitness ⟨112349, 1124, 2, 181840⟩=true := by decide +kernel
private theorem map019 : testWitness ⟨114424, 1124, 2, 105218⟩=true := by decide +kernel
private theorem map020 : testWitness ⟨115518, 112, 0, 172803⟩=true := by decide +kernel
private def group014 : List Witness := [⟨110107, 1057, 0, 152272⟩, ⟨110264, 1120, 0, 55504⟩, ⟨110267, 1121, 1, 180944⟩, ⟨112205, 1060, 0, 144194⟩, ⟨112349, 1124, 2, 181840⟩, ⟨114424, 1124, 2, 105218⟩, ⟨115518, 112, 0, 172803⟩]
private theorem group014OK : every testWitness group014=true :=
  verifyCons map014 (verifyCons map015 (verifyCons map016 (verifyCons map017 (verifyCons map018 (verifyCons map019 (verifyCons map020 (rfl)))))))

private theorem map021 : testWitness ⟨118542, 1072, 0, 140099⟩=true := by decide +kernel
private theorem map022 : testWitness ⟨118590, 1136, 2, 181336⟩=true := by decide +kernel
private theorem map023 : testWitness ⟨126904, 1136, 2, 72451⟩=true := by decide +kernel
private theorem map024 : testWitness ⟨141799, 138, 0, 177416⟩=true := by decide +kernel
private theorem map025 : testWitness ⟨143837, 140, 0, 181441⟩=true := by decide +kernel
private theorem map026 : testWitness ⟨149886, 146, 0, 181889⟩=true := by decide +kernel
private theorem map027 : testWitness ⟨154926, 2066, 0, 153217⟩=true := by decide +kernel
private def group021 : List Witness := [⟨118542, 1072, 0, 140099⟩, ⟨118590, 1136, 2, 181336⟩, ⟨126904, 1136, 2, 72451⟩, ⟨141799, 138, 0, 177416⟩, ⟨143837, 140, 0, 181441⟩, ⟨149886, 146, 0, 181889⟩, ⟨154926, 2066, 0, 153217⟩]
private theorem group021OK : every testWitness group021=true :=
  verifyCons map021 (verifyCons map022 (verifyCons map023 (verifyCons map024 (verifyCons map025 (verifyCons map026 (verifyCons map027 (rfl)))))))

private theorem map028 : testWitness ⟨154996, 2178, 0, 120961⟩=true := by decide +kernel
private theorem map029 : testWitness ⟨155006, 2194, 1, 181889⟩=true := by decide +kernel
private theorem map030 : testWitness ⟨160973, 2060, 0, 152769⟩=true := by decide +kernel
private theorem map031 : testWitness ⟨161236, 2184, 0, 88257⟩=true := by decide +kernel
private theorem map032 : testWitness ⟨161245, 2188, 1, 181441⟩=true := by decide +kernel
private theorem map033 : testWitness ⟨161959, 2058, 0, 144712⟩=true := by decide +kernel
private theorem map034 : testWitness ⟨162279, 2186, 2, 181889⟩=true := by decide +kernel
private def group028 : List Witness := [⟨154996, 2178, 0, 120961⟩, ⟨155006, 2194, 1, 181889⟩, ⟨160973, 2060, 0, 152769⟩, ⟨161236, 2184, 0, 88257⟩, ⟨161245, 2188, 1, 181441⟩, ⟨161959, 2058, 0, 144712⟩, ⟨162279, 2186, 2, 181889⟩]
private theorem group028OK : every testWitness group028=true :=
  verifyCons map028 (verifyCons map029 (verifyCons map030 (verifyCons map031 (verifyCons map032 (verifyCons map033 (verifyCons map034 (rfl)))))))

private theorem map035 : testWitness ⟨163316, 2186, 2, 109320⟩=true := by decide +kernel
private theorem map036 : testWitness ⟨165719, 161, 0, 180433⟩=true := by decide +kernel
private theorem map037 : testWitness ⟨166717, 162, 0, 176394⟩=true := by decide +kernel
private theorem map038 : testWitness ⟨172766, 168, 0, 172299⟩=true := by decide +kernel
private theorem map039 : testWitness ⟨177806, 2088, 0, 139595⟩=true := by decide +kernel
private theorem map040 : testWitness ⟨177886, 2216, 2, 181273⟩=true := by decide +kernel
private theorem map041 : testWitness ⟨183853, 2082, 0, 143690⟩=true := by decide +kernel
private def group035 : List Witness := [⟨163316, 2186, 2, 109320⟩, ⟨165719, 161, 0, 180433⟩, ⟨166717, 162, 0, 176394⟩, ⟨172766, 168, 0, 172299⟩, ⟨177806, 2088, 0, 139595⟩, ⟨177886, 2216, 2, 181273⟩, ⟨183853, 2082, 0, 143690⟩]
private theorem group035OK : every testWitness group035=true :=
  verifyCons map035 (verifyCons map036 (verifyCons map037 (verifyCons map038 (verifyCons map039 (verifyCons map040 (verifyCons map041 (rfl)))))))

private theorem map042 : testWitness ⟨184125, 2210, 2, 181777⟩=true := by decide +kernel
private theorem map043 : testWitness ⟨185879, 2081, 0, 151761⟩=true := by decide +kernel
private theorem map044 : testWitness ⟨186196, 2208, 0, 22737⟩=true := by decide +kernel
private theorem map045 : testWitness ⟨186199, 2209, 1, 180433⟩=true := by decide +kernel
private theorem map046 : testWitness ⟨188276, 2210, 2, 101130⟩=true := by decide +kernel
private theorem map047 : testWitness ⟨194516, 2216, 2, 68363⟩=true := by decide +kernel
private theorem map048 : testWitness ⟨208229, 1154, 0, 120072⟩=true := by decide +kernel
private def group042 : List Witness := [⟨184125, 2210, 2, 181777⟩, ⟨185879, 2081, 0, 151761⟩, ⟨186196, 2208, 0, 22737⟩, ⟨186199, 2209, 1, 180433⟩, ⟨188276, 2210, 2, 101130⟩, ⟨194516, 2216, 2, 68363⟩, ⟨208229, 1154, 0, 120072⟩]
private theorem group042OK : every testWitness group042=true :=
  verifyCons map042 (verifyCons map043 (verifyCons map044 (verifyCons map045 (verifyCons map046 (verifyCons map047 (verifyCons map048 (rfl)))))))

private theorem map049 : testWitness ⟨208326, 1160, 0, 87816⟩=true := by decide +kernel
private theorem map050 : testWitness ⟨208359, 1162, 1, 177416⟩=true := by decide +kernel
private theorem map051 : testWitness ⟨211289, 1156, 0, 116033⟩=true := by decide +kernel
private theorem map052 : testWitness ⟨211421, 1164, 2, 178312⟩=true := by decide +kernel
private theorem map053 : testWitness ⟨212430, 1164, 2, 142017⟩=true := by decide +kernel
private theorem map054 : testWitness ⟨218345, 2116, 0, 120065⟩=true := by decide +kernel
private theorem map055 : testWitness ⟨218538, 2128, 0, 87809⟩=true := by decide +kernel
private def group049 : List Witness := [⟨208326, 1160, 0, 87816⟩, ⟨208359, 1162, 1, 177416⟩, ⟨211289, 1156, 0, 116033⟩, ⟨211421, 1164, 2, 178312⟩, ⟨212430, 1164, 2, 142017⟩, ⟨218345, 2116, 0, 120065⟩, ⟨218538, 2128, 0, 87809⟩]
private theorem group049OK : every testWitness group049=true :=
  verifyCons map049 (verifyCons map050 (verifyCons map051 (verifyCons map052 (verifyCons map053 (verifyCons map054 (verifyCons map055 (rfl)))))))

private theorem map056 : testWitness ⟨218603, 2132, 1, 177409⟩=true := by decide +kernel
private theorem map057 : testWitness ⟨219317, 2114, 0, 116040⟩=true := by decide +kernel
private theorem map058 : testWitness ⟨219581, 2130, 2, 178305⟩=true := by decide +kernel
private theorem map059 : testWitness ⟨220590, 2130, 2, 142024⟩=true := by decide +kernel
private theorem map060 : testWitness ⟨223578, 1168, 0, 83777⟩=true := by decide +kernel
private theorem map061 : testWitness ⟨223614, 1170, 2, 174280⟩=true := by decide +kernel
private theorem map062 : testWitness ⟨224621, 1170, 2, 146049⟩=true := by decide +kernel
private def group056 : List Witness := [⟨218603, 2132, 1, 177409⟩, ⟨219317, 2114, 0, 116040⟩, ⟨219581, 2130, 2, 178305⟩, ⟨220590, 2130, 2, 142024⟩, ⟨223578, 1168, 0, 83777⟩, ⟨223614, 1170, 2, 174280⟩, ⟨224621, 1170, 2, 146049⟩]
private theorem group056OK : every testWitness group056=true :=
  verifyCons map056 (verifyCons map057 (verifyCons map058 (verifyCons map059 (verifyCons map060 (verifyCons map061 (verifyCons map062 (rfl)))))))

private theorem map063 : testWitness ⟨225462, 2120, 0, 83784⟩=true := by decide +kernel
private theorem map064 : testWitness ⟨225534, 2124, 2, 174273⟩=true := by decide +kernel
private theorem map065 : testWitness ⟨226541, 2124, 2, 146056⟩=true := by decide +kernel
private theorem map066 : testWitness ⟨227511, 2122, 1, 144712⟩=true := by decide +kernel
private theorem map067 : testWitness ⟨227675, 1172, 1, 144705⟩=true := by decide +kernel
private theorem map068 : testWitness ⟨228876, 3104, 0, 135381⟩=true := by decide +kernel
private theorem map069 : testWitness ⟨228960, 3328, 0, 102677⟩=true := by decide +kernel
private def group063 : List Witness := [⟨225462, 2120, 0, 83784⟩, ⟨225534, 2124, 2, 174273⟩, ⟨226541, 2124, 2, 146056⟩, ⟨227511, 2122, 1, 144712⟩, ⟨227675, 1172, 1, 144705⟩, ⟨228876, 3104, 0, 135381⟩, ⟨228960, 3328, 0, 102677⟩]
private theorem group063OK : every testWitness group063=true :=
  verifyCons map063 (verifyCons map064 (verifyCons map065 (verifyCons map066 (verifyCons map067 (verifyCons map068 (verifyCons map069 (rfl)))))))

private theorem map070 : testWitness ⟨228972, 3360, 2, 143914⟩=true := by decide +kernel
private theorem map071 : testWitness ⟨229248, 3584, 0, 69917⟩=true := by decide +kernel
private theorem map072 : testWitness ⟨229260, 3616, 2, 139819⟩=true := by decide +kernel
private theorem map073 : testWitness ⟨229344, 3840, 2, 107052⟩=true := by decide +kernel
private theorem map074 : testWitness ⟨229884, 224, 0, 168148⟩=true := by decide +kernel
private theorem map075 : testWitness ⟨236016, 4288, 0, 102740⟩=true := by decide +kernel
private theorem map076 : testWitness ⟨236028, 4320, 2, 176674⟩=true := by decide +kernel
private def group070 : List Witness := [⟨228972, 3360, 2, 143914⟩, ⟨229248, 3584, 0, 69917⟩, ⟨229260, 3616, 2, 139819⟩, ⟨229344, 3840, 2, 107052⟩, ⟨229884, 224, 0, 168148⟩, ⟨236016, 4288, 0, 102740⟩, ⟨236028, 4320, 2, 176674⟩]
private theorem group070OK : every testWitness group070=true :=
  verifyCons map070 (verifyCons map071 (verifyCons map072 (verifyCons map073 (verifyCons map074 (verifyCons map075 (verifyCons map076 (rfl)))))))

private theorem map077 : testWitness ⟨254448, 8384, 0, 69980⟩=true := by decide +kernel
private theorem map078 : testWitness ⟨254460, 8416, 2, 172579⟩=true := by decide +kernel
private theorem map079 : testWitness ⟨260592, 12480, 2, 107045⟩=true := by decide +kernel
private theorem map080 : testWitness ⟨272087, 265, 0, 176912⟩=true := by decide +kernel
private theorem map081 : testWitness ⟨275179, 268, 0, 180930⟩=true := by decide +kernel
private theorem map082 : testWitness ⟨280379, 273, 0, 176401⟩=true := by decide +kernel
private theorem map083 : testWitness ⟨281447, 274, 0, 180426⟩=true := by decide +kernel
private def group077 : List Witness := [⟨254448, 8384, 0, 69980⟩, ⟨254460, 8416, 2, 172579⟩, ⟨260592, 12480, 2, 107045⟩, ⟨272087, 265, 0, 176912⟩, ⟨275179, 268, 0, 180930⟩, ⟨280379, 273, 0, 176401⟩, ⟨281447, 274, 0, 180426⟩]
private theorem group077OK : every testWitness group077=true :=
  verifyCons map077 (verifyCons map078 (verifyCons map079 (verifyCons map080 (verifyCons map081 (verifyCons map082 (verifyCons map083 (rfl)))))))

private theorem map084 : testWitness ⟨287214, 280, 0, 168211⟩=true := by decide +kernel
private theorem map085 : testWitness ⟨293262, 4120, 0, 135507⟩=true := by decide +kernel
private theorem map086 : testWitness ⟨293358, 4376, 2, 180762⟩=true := by decide +kernel
private theorem map087 : testWitness ⟨296574, 289, 0, 181826⟩=true := by decide +kernel
private theorem map088 : testWitness ⟨302622, 4129, 0, 153154⟩=true := by decide +kernel
private theorem map089 : testWitness ⟨302706, 4353, 0, 120898⟩=true := by decide +kernel
private theorem map090 : testWitness ⟨302718, 4385, 1, 181826⟩=true := by decide +kernel
private def group084 : List Witness := [⟨287214, 280, 0, 168211⟩, ⟨293262, 4120, 0, 135507⟩, ⟨293358, 4376, 2, 180762⟩, ⟨296574, 289, 0, 181826⟩, ⟨302622, 4129, 0, 153154⟩, ⟨302706, 4353, 0, 120898⟩, ⟨302718, 4385, 1, 181826⟩]
private theorem group084OK : every testWitness group084=true :=
  verifyCons map084 (verifyCons map085 (verifyCons map086 (verifyCons map087 (verifyCons map088 (verifyCons map089 (verifyCons map090 (rfl)))))))

private theorem map091 : testWitness ⟨308375, 4105, 0, 144208⟩=true := by decide +kernel
private theorem map092 : testWitness ⟨308951, 4361, 2, 181826⟩=true := by decide +kernel
private theorem map093 : testWitness ⟨309451, 4108, 0, 152258⟩=true := by decide +kernel
private theorem map094 : testWitness ⟨309986, 4360, 0, 55490⟩=true := by decide +kernel
private theorem map095 : testWitness ⟨309995, 4364, 1, 180930⟩=true := by decide +kernel
private theorem map096 : testWitness ⟨311026, 4361, 2, 105232⟩=true := by decide +kernel
private theorem map097 : testWitness ⟨314651, 4113, 0, 143697⟩=true := by decide +kernel
private def group091 : List Witness := [⟨308375, 4105, 0, 144208⟩, ⟨308951, 4361, 2, 181826⟩, ⟨309451, 4108, 0, 152258⟩, ⟨309986, 4360, 0, 55490⟩, ⟨309995, 4364, 1, 180930⟩, ⟨311026, 4361, 2, 105232⟩, ⟨314651, 4113, 0, 143697⟩]
private theorem group091OK : every testWitness group091=true :=
  verifyCons map091 (verifyCons map092 (verifyCons map093 (verifyCons map094 (verifyCons map095 (verifyCons map096 (verifyCons map097 (rfl)))))))

private theorem map098 : testWitness ⟨315195, 4369, 2, 181770⟩=true := by decide +kernel
private theorem map099 : testWitness ⟨317735, 4114, 0, 151754⟩=true := by decide +kernel
private theorem map100 : testWitness ⟨318306, 4368, 0, 22730⟩=true := by decide +kernel
private theorem map101 : testWitness ⟨318311, 4370, 1, 180426⟩=true := by decide +kernel
private theorem map102 : testWitness ⟨319346, 4369, 2, 101137⟩=true := by decide +kernel
private theorem map103 : testWitness ⟨326626, 4376, 2, 35603⟩=true := by decide +kernel
private theorem map104 : testWitness ⟨339539, 1281, 0, 119568⟩=true := by decide +kernel
private def group098 : List Witness := [⟨315195, 4369, 2, 181770⟩, ⟨317735, 4114, 0, 151754⟩, ⟨318306, 4368, 0, 22730⟩, ⟨318311, 4370, 1, 180426⟩, ⟨319346, 4369, 2, 101137⟩, ⟨326626, 4376, 2, 35603⟩, ⟨339539, 1281, 0, 119568⟩]
private theorem group098OK : every testWitness group098=true :=
  verifyCons map098 (verifyCons map099 (verifyCons map100 (verifyCons map101 (verifyCons map102 (verifyCons map103 (verifyCons map104 (rfl)))))))

private theorem map105 : testWitness ⟨339654, 1288, 0, 55056⟩=true := by decide +kernel
private theorem map106 : testWitness ⟨339671, 1289, 1, 176912⟩=true := by decide +kernel
private theorem map107 : testWitness ⟨341609, 1284, 0, 115522⟩=true := by decide +kernel
private theorem map108 : testWitness ⟨341739, 1292, 2, 178256⟩=true := by decide +kernel
private theorem map109 : testWitness ⟨343758, 1292, 2, 137922⟩=true := by decide +kernel
private theorem map110 : testWitness ⟨344826, 336, 0, 172236⟩=true := by decide +kernel
private theorem map111 : testWitness ⟨349936, 2368, 0, 106828⟩=true := by decide +kernel
private def group105 : List Witness := [⟨339654, 1288, 0, 55056⟩, ⟨339671, 1289, 1, 176912⟩, ⟨341609, 1284, 0, 115522⟩, ⟨341739, 1292, 2, 178256⟩, ⟨343758, 1292, 2, 137922⟩, ⟨344826, 336, 0, 172236⟩, ⟨349936, 2368, 0, 106828⟩]
private theorem group105OK : every testWitness group105=true :=
  verifyCons map105 (verifyCons map106 (verifyCons map107 (verifyCons map108 (verifyCons map109 (verifyCons map110 (verifyCons map111 (rfl)))))))

private theorem map112 : testWitness ⟨349946, 2384, 2, 177185⟩=true := by decide +kernel
private theorem map113 : testWitness ⟨365747, 4161, 0, 115536⟩=true := by decide +kernel
private theorem map114 : testWitness ⟨366267, 4193, 2, 178242⟩=true := by decide +kernel
private theorem map115 : testWitness ⟨366809, 4164, 0, 119554⟩=true := by decide +kernel
private theorem map116 : testWitness ⟨367260, 4192, 0, 55042⟩=true := by decide +kernel
private theorem map117 : testWitness ⟨367325, 4196, 1, 176898⟩=true := by decide +kernel
private theorem map118 : testWitness ⟨368286, 4193, 2, 137936⟩=true := by decide +kernel
private def group112 : List Witness := [⟨349946, 2384, 2, 177185⟩, ⟨365747, 4161, 0, 115536⟩, ⟨366267, 4193, 2, 178242⟩, ⟨366809, 4164, 0, 119554⟩, ⟨367260, 4192, 0, 55042⟩, ⟨367325, 4196, 1, 176898⟩, ⟨368286, 4193, 2, 137936⟩]
private theorem group112OK : every testWitness group112=true :=
  verifyCons map112 (verifyCons map113 (verifyCons map114 (verifyCons map115 (verifyCons map116 (verifyCons map117 (verifyCons map118 (rfl)))))))

private theorem map119 : testWitness ⟨370284, 1312, 0, 51010⟩=true := by decide +kernel
private theorem map120 : testWitness ⟨370302, 1313, 2, 170192⟩=true := by decide +kernel
private theorem map121 : testWitness ⟨372315, 1313, 2, 145986⟩=true := by decide +kernel
private theorem map122 : testWitness ⟨372918, 4168, 0, 51024⟩=true := by decide +kernel
private theorem map123 : testWitness ⟨372990, 4172, 2, 170178⟩=true := by decide +kernel
private theorem map124 : testWitness ⟨373943, 4169, 1, 144208⟩=true := by decide +kernel
private theorem map125 : testWitness ⟨374381, 1316, 1, 144194⟩=true := by decide +kernel
private def group119 : List Witness := [⟨370284, 1312, 0, 51010⟩, ⟨370302, 1313, 2, 170192⟩, ⟨372315, 1313, 2, 145986⟩, ⟨372918, 4168, 0, 51024⟩, ⟨372990, 4172, 2, 170178⟩, ⟨373943, 4169, 1, 144208⟩, ⟨374381, 1316, 1, 144194⟩]
private theorem group119OK : every testWitness group119=true :=
  verifyCons map119 (verifyCons map120 (verifyCons map121 (verifyCons map122 (verifyCons map123 (verifyCons map124 (verifyCons map125 (rfl)))))))

private theorem map126 : testWitness ⟨375003, 4172, 2, 146000⟩=true := by decide +kernel
private theorem map127 : testWitness ⟨376074, 5136, 0, 139469⟩=true := by decide +kernel
private theorem map128 : testWitness ⟨376144, 5248, 0, 106765⟩=true := by decide +kernel
private theorem map129 : testWitness ⟨376154, 5264, 2, 144425⟩=true := by decide +kernel
private theorem map130 : testWitness ⟨376704, 5632, 0, 41245⟩=true := by decide +kernel
private theorem map131 : testWitness ⟨376714, 5648, 2, 136235⟩=true := by decide +kernel
private theorem map132 : testWitness ⟨376784, 5760, 2, 103468⟩=true := by decide +kernel
private def group126 : List Witness := [⟨375003, 4172, 2, 146000⟩, ⟨376074, 5136, 0, 139469⟩, ⟨376144, 5248, 0, 106765⟩, ⟨376154, 5264, 2, 144425⟩, ⟨376704, 5632, 0, 41245⟩, ⟨376714, 5648, 2, 136235⟩, ⟨376784, 5760, 2, 103468⟩]
private theorem group126OK : every testWitness group126=true :=
  verifyCons map126 (verifyCons map127 (verifyCons map128 (verifyCons map129 (verifyCons map130 (verifyCons map131 (verifyCons map132 (rfl)))))))

private theorem map133 : testWitness ⟨385776, 8512, 0, 41308⟩=true := by decide +kernel
private theorem map134 : testWitness ⟨385786, 8528, 2, 168995⟩=true := by decide +kernel
private theorem map135 : testWitness ⟨390896, 10560, 2, 103461⟩=true := by decide +kernel
private theorem map136 : testWitness ⟨402294, 392, 0, 172740⟩=true := by decide +kernel
private theorem map137 : testWitness ⟨405360, 1408, 0, 107332⟩=true := by decide +kernel
private theorem map138 : testWitness ⟨405366, 1416, 2, 177248⟩=true := by decide +kernel
private theorem map139 : testWitness ⟨413285, 2306, 0, 115018⟩=true := by decide +kernel
private def group133 : List Witness := [⟨385776, 8512, 0, 41308⟩, ⟨385786, 8528, 2, 168995⟩, ⟨390896, 10560, 2, 103461⟩, ⟨402294, 392, 0, 172740⟩, ⟨405360, 1408, 0, 107332⟩, ⟨405366, 1416, 2, 177248⟩, ⟨413285, 2306, 0, 115018⟩]
private theorem group133OK : every testWitness group133=true :=
  verifyCons map133 (verifyCons map134 (verifyCons map135 (verifyCons map136 (verifyCons map137 (verifyCons map138 (verifyCons map139 (rfl)))))))

private theorem map140 : testWitness ⟨413543, 2322, 2, 178193⟩=true := by decide +kernel
private theorem map141 : testWitness ⟨415283, 2305, 0, 119057⟩=true := by decide +kernel
private theorem map142 : testWitness ⟨415530, 2320, 0, 22289⟩=true := by decide +kernel
private theorem map143 : testWitness ⟨415547, 2321, 1, 176401⟩=true := by decide +kernel
private theorem map144 : testWitness ⟨417582, 2322, 2, 133834⟩=true := by decide +kernel
private theorem map145 : testWitness ⟨429395, 4225, 0, 115025⟩=true := by decide +kernel
private theorem map146 : testWitness ⟨429911, 4257, 2, 178186⟩=true := by decide +kernel
private def group140 : List Witness := [⟨413543, 2322, 2, 178193⟩, ⟨415283, 2305, 0, 119057⟩, ⟨415530, 2320, 0, 22289⟩, ⟨415547, 2321, 1, 176401⟩, ⟨417582, 2322, 2, 133834⟩, ⟨429395, 4225, 0, 115025⟩, ⟨429911, 4257, 2, 178186⟩]
private theorem group140OK : every testWitness group140=true :=
  verifyCons map140 (verifyCons map141 (verifyCons map142 (verifyCons map143 (verifyCons map144 (verifyCons map145 (verifyCons map146 (rfl)))))))

private theorem map147 : testWitness ⟨432437, 4226, 0, 119050⟩=true := by decide +kernel
private theorem map148 : testWitness ⟨432924, 4256, 0, 22282⟩=true := by decide +kernel
private theorem map149 : testWitness ⟨432957, 4258, 1, 176394⟩=true := by decide +kernel
private theorem map150 : testWitness ⟨433950, 4257, 2, 133841⟩=true := by decide +kernel
private theorem map151 : testWitness ⟨444012, 2336, 0, 18250⟩=true := by decide +kernel
private theorem map152 : testWitness ⟨444030, 2337, 2, 166097⟩=true := by decide +kernel
private theorem map153 : testWitness ⟨444762, 4240, 0, 18257⟩=true := by decide +kernel
private def group147 : List Witness := [⟨432437, 4226, 0, 119050⟩, ⟨432924, 4256, 0, 22282⟩, ⟨432957, 4258, 1, 176394⟩, ⟨433950, 4257, 2, 133841⟩, ⟨444012, 2336, 0, 18250⟩, ⟨444030, 2337, 2, 166097⟩, ⟨444762, 4240, 0, 18257⟩]
private theorem group147OK : every testWitness group147=true :=
  verifyCons map147 (verifyCons map148 (verifyCons map149 (verifyCons map150 (verifyCons map151 (verifyCons map152 (verifyCons map153 (rfl)))))))

private theorem map154 : testWitness ⟨444798, 4242, 2, 166090⟩=true := by decide +kernel
private theorem map155 : testWitness ⟨445787, 4241, 1, 143697⟩=true := by decide +kernel
private theorem map156 : testWitness ⟨446061, 2338, 1, 143690⟩=true := by decide +kernel
private theorem map157 : testWitness ⟨448055, 2337, 2, 145930⟩=true := by decide +kernel
private theorem map158 : testWitness ⟨448823, 4242, 2, 145937⟩=true := by decide +kernel
private theorem map159 : testWitness ⟨449670, 6152, 0, 139973⟩=true := by decide +kernel
private theorem map160 : testWitness ⟨449712, 6208, 0, 107269⟩=true := by decide +kernel
private def group154 : List Witness := [⟨444798, 4242, 2, 166090⟩, ⟨445787, 4241, 1, 143697⟩, ⟨446061, 2338, 1, 143690⟩, ⟨448055, 2337, 2, 145930⟩, ⟨448823, 4242, 2, 145937⟩, ⟨449670, 6152, 0, 139973⟩, ⟨449712, 6208, 0, 107269⟩]
private theorem group154OK : every testWitness group154=true :=
  verifyCons map154 (verifyCons map155 (verifyCons map156 (verifyCons map157 (verifyCons map158 (verifyCons map159 (verifyCons map160 (rfl)))))))

private theorem map161 : testWitness ⟨449718, 6216, 2, 144488⟩=true := by decide +kernel
private theorem map162 : testWitness ⟨450432, 6656, 0, 8989⟩=true := by decide +kernel
private theorem map163 : testWitness ⟨450438, 6664, 2, 132203⟩=true := by decide +kernel
private theorem map164 : testWitness ⟨450480, 6720, 2, 99436⟩=true := by decide +kernel
private theorem map165 : testWitness ⟨451440, 8576, 0, 9052⟩=true := by decide +kernel
private theorem map166 : testWitness ⟨451446, 8584, 2, 164963⟩=true := by decide +kernel
private theorem map167 : testWitness ⟨454512, 9600, 2, 99429⟩=true := by decide +kernel
private def group161 : List Witness := [⟨449718, 6216, 2, 144488⟩, ⟨450432, 6656, 0, 8989⟩, ⟨450438, 6664, 2, 132203⟩, ⟨450480, 6720, 2, 99436⟩, ⟨451440, 8576, 0, 9052⟩, ⟨451446, 8584, 2, 164963⟩, ⟨454512, 9600, 2, 99429⟩]
private theorem group161OK : every testWitness group161=true :=
  verifyCons map161 (verifyCons map162 (verifyCons map163 (verifyCons map164 (verifyCons map165 (verifyCons map166 (verifyCons map167 (rfl)))))))

private theorem map168 : testWitness ⟨470982, 1416, 2, 72388⟩=true := by decide +kernel
private theorem map169 : testWitness ⟨481194, 2384, 2, 68300⟩=true := by decide +kernel
private theorem map170 : testWitness ⟨483726, 16408, 0, 69987⟩=true := by decide +kernel
private theorem map171 : testWitness ⟨483822, 16664, 2, 172572⟩=true := by decide +kernel
private theorem map172 : testWitness ⟨489870, 20504, 2, 139805⟩=true := by decide +kernel
private theorem map173 : testWitness ⟨498588, 4320, 2, 35540⟩=true := by decide +kernel
private theorem map174 : testWitness ⟨500366, 16424, 0, 41315⟩=true := by decide +kernel
private def group168 : List Witness := [⟨470982, 1416, 2, 72388⟩, ⟨481194, 2384, 2, 68300⟩, ⟨483726, 16408, 0, 69987⟩, ⟨483822, 16664, 2, 172572⟩, ⟨489870, 20504, 2, 139805⟩, ⟨498588, 4320, 2, 35540⟩, ⟨500366, 16424, 0, 41315⟩]
private theorem group168OK : every testWitness group168=true :=
  verifyCons map168 (verifyCons map169 (verifyCons map170 (verifyCons map171 (verifyCons map172 (verifyCons map173 (verifyCons map174 (rfl)))))))

private theorem map175 : testWitness ⟨500446, 16552, 2, 168988⟩=true := by decide +kernel
private theorem map176 : testWitness ⟨505486, 18472, 2, 136221⟩=true := by decide +kernel
private theorem map177 : testWitness ⟨508686, 16432, 0, 9059⟩=true := by decide +kernel
private theorem map178 : testWitness ⟨508734, 16496, 2, 164956⟩=true := by decide +kernel
private theorem map179 : testWitness ⟨511758, 17456, 2, 132189⟩=true := by decide +kernel
private theorem map180 : testWitness ⟨517006, 16440, 1, 69987⟩=true := by decide +kernel
private theorem map181 : testWitness ⟨517104, 8640, 1, 69980⟩=true := by decide +kernel
private def group175 : List Witness := [⟨500446, 16552, 2, 168988⟩, ⟨505486, 18472, 2, 136221⟩, ⟨508686, 16432, 0, 9059⟩, ⟨508734, 16496, 2, 164956⟩, ⟨511758, 17456, 2, 132189⟩, ⟨517006, 16440, 1, 69987⟩, ⟨517104, 8640, 1, 69980⟩]
private theorem group175OK : every testWitness group175=true :=
  verifyCons map175 (verifyCons map176 (verifyCons map177 (verifyCons map178 (verifyCons map179 (verifyCons map180 (verifyCons map181 (rfl)))))))

private theorem map182 : testWitness ⟨517740, 3360, 2, 35029⟩=true := by decide +kernel
private theorem map183 : testWitness ⟨518490, 5264, 2, 67789⟩=true := by decide +kernel
private theorem map184 : testWitness ⟨520374, 6216, 2, 71877⟩=true := by decide +kernel
private theorem map185 : testWitness ⟨524160, 7680, 1, 69917⟩=true := by decide +kernel
private theorem map186 : testWitness ⟨528183, 515, 0, 172824⟩=true := by decide +kernel
private theorem map187 : testWitness ⟨530139, 517, 0, 172313⟩=true := by decide +kernel
private theorem map188 : testWitness ⟨530925, 518, 0, 168218⟩=true := by decide +kernel
private def group182 : List Witness := [⟨517740, 3360, 2, 35029⟩, ⟨518490, 5264, 2, 67789⟩, ⟨520374, 6216, 2, 71877⟩, ⟨524160, 7680, 1, 69917⟩, ⟨528183, 515, 0, 172824⟩, ⟨530139, 517, 0, 172313⟩, ⟨530925, 518, 0, 168218⟩]
private theorem group182OK : every testWitness group182=true :=
  verifyCons map182 (verifyCons map183 (verifyCons map184 (verifyCons map185 (verifyCons map186 (verifyCons map187 (verifyCons map188 (rfl)))))))

private theorem map189 : testWitness ⟨537543, 524, 0, 180363⟩=true := by decide +kernel
private theorem map190 : testWitness ⟨543659, 530, 0, 180867⟩=true := by decide +kernel
private theorem map191 : testWitness ⟨555117, 8198, 0, 135514⟩=true := by decide +kernel
private theorem map192 : testWitness ⟨555501, 8710, 2, 180755⟩=true := by decide +kernel
private theorem map193 : testWitness ⟨559005, 545, 0, 181315⟩=true := by decide +kernel
private theorem map194 : testWitness ⟨570459, 8197, 0, 139609⟩=true := by decide +kernel
private theorem map195 : testWitness ⟨571099, 8709, 2, 181259⟩=true := by decide +kernel
private def group189 : List Witness := [⟨537543, 524, 0, 180363⟩, ⟨543659, 530, 0, 180867⟩, ⟨555117, 8198, 0, 135514⟩, ⟨555501, 8710, 2, 180755⟩, ⟨559005, 545, 0, 181315⟩, ⟨570459, 8197, 0, 139609⟩, ⟨571099, 8709, 2, 181259⟩]
private theorem group189OK : every testWitness group189=true :=
  verifyCons map189 (verifyCons map190 (verifyCons map191 (verifyCons map192 (verifyCons map193 (verifyCons map194 (verifyCons map195 (rfl)))))))

private theorem map196 : testWitness ⟨576567, 8195, 0, 140120⟩=true := by decide +kernel
private theorem map197 : testWitness ⟨577335, 8707, 2, 181315⟩=true := by decide +kernel
private theorem map198 : testWitness ⟨583197, 8225, 0, 152643⟩=true := by decide +kernel
private theorem map199 : testWitness ⟨583569, 8705, 0, 88131⟩=true := by decide +kernel
private theorem map200 : testWitness ⟨583581, 8737, 1, 181315⟩=true := by decide +kernel
private theorem map201 : testWitness ⟨583979, 8210, 0, 152195⟩=true := by decide +kernel
private theorem map202 : testWitness ⟨584609, 8706, 0, 55427⟩=true := by decide +kernel
private def group196 : List Witness := [⟨576567, 8195, 0, 140120⟩, ⟨577335, 8707, 2, 181315⟩, ⟨583197, 8225, 0, 152643⟩, ⟨583569, 8705, 0, 88131⟩, ⟨583581, 8737, 1, 181315⟩, ⟨583979, 8210, 0, 152195⟩, ⟨584609, 8706, 0, 55427⟩]
private theorem group196OK : every testWitness group196=true :=
  verifyCons map196 (verifyCons map197 (verifyCons map198 (verifyCons map199 (verifyCons map200 (verifyCons map201 (verifyCons map202 (rfl)))))))

private theorem map203 : testWitness ⟨584619, 8722, 1, 180867⟩=true := by decide +kernel
private theorem map204 : testWitness ⟨585649, 8707, 2, 72472⟩=true := by decide +kernel
private theorem map205 : testWitness ⟨585927, 8204, 0, 151691⟩=true := by decide +kernel
private theorem map206 : testWitness ⟨586689, 8708, 0, 22667⟩=true := by decide +kernel
private theorem map207 : testWitness ⟨586695, 8716, 1, 180363⟩=true := by decide +kernel
private theorem map208 : testWitness ⟨587729, 8709, 2, 68377⟩=true := by decide +kernel
private theorem map209 : testWitness ⟨588769, 8710, 2, 35610⟩=true := by decide +kernel
private def group203 : List Witness := [⟨584619, 8722, 1, 180867⟩, ⟨585649, 8707, 2, 72472⟩, ⟨585927, 8204, 0, 151691⟩, ⟨586689, 8708, 0, 22667⟩, ⟨586695, 8716, 1, 180363⟩, ⟨587729, 8709, 2, 68377⟩, ⟨588769, 8710, 2, 35610⟩]
private theorem group203OK : every testWitness group203=true :=
  verifyCons map203 (verifyCons map204 (verifyCons map205 (verifyCons map206 (verifyCons map207 (verifyCons map208 (verifyCons map209 (rfl)))))))

private theorem map210 : testWitness ⟨594873, 580, 0, 176268⟩=true := by decide +kernel
private theorem map211 : testWitness ⟨601875, 1537, 0, 86808⟩=true := by decide +kernel
private theorem map212 : testWitness ⟨601893, 1538, 0, 54552⟩=true := by decide +kernel
private theorem map213 : testWitness ⟨601911, 1539, 1, 172824⟩=true := by decide +kernel
private theorem map214 : testWitness ⟨610186, 1552, 0, 82755⟩=true := by decide +kernel
private theorem map215 : testWitness ⟨610219, 1554, 2, 174168⟩=true := by decide +kernel
private theorem map216 : testWitness ⟨612272, 2624, 0, 78156⟩=true := by decide +kernel
private def group210 : List Witness := [⟨594873, 580, 0, 176268⟩, ⟨601875, 1537, 0, 86808⟩, ⟨601893, 1538, 0, 54552⟩, ⟨601911, 1539, 1, 172824⟩, ⟨610186, 1552, 0, 82755⟩, ⟨610219, 1554, 2, 174168⟩, ⟨612272, 2624, 0, 78156⟩]
private theorem group210OK : every testWitness group210=true :=
  verifyCons map210 (verifyCons map211 (verifyCons map212 (verifyCons map213 (verifyCons map214 (verifyCons map215 (verifyCons map216 (rfl)))))))

private theorem map217 : testWitness ⟨612281, 2628, 2, 173601⟩=true := by decide +kernel
private theorem map218 : testWitness ⟨618285, 1554, 2, 137859⟩=true := by decide +kernel
private theorem map219 : testWitness ⟨626572, 1568, 0, 50499⟩=true := by decide +kernel
private theorem map220 : testWitness ⟨626589, 1569, 2, 170136⟩=true := by decide +kernel
private theorem map221 : testWitness ⟨629680, 4672, 0, 45396⟩=true := by decide +kernel
private theorem map222 : testWitness ⟨629689, 4676, 2, 169506⟩=true := by decide +kernel
private theorem map223 : testWitness ⟨634651, 1569, 2, 141891⟩=true := by decide +kernel
private def group217 : List Witness := [⟨612281, 2628, 2, 173601⟩, ⟨618285, 1554, 2, 137859⟩, ⟨626572, 1568, 0, 50499⟩, ⟨626589, 1569, 2, 170136⟩, ⟨629680, 4672, 0, 45396⟩, ⟨629689, 4676, 2, 169506⟩, ⟨634651, 1569, 2, 141891⟩]
private theorem group217OK : every testWitness group217=true :=
  verifyCons map217 (verifyCons map218 (verifyCons map219 (verifyCons map220 (verifyCons map221 (verifyCons map222 (verifyCons map223 (rfl)))))))

private theorem map224 : testWitness ⟨640179, 8257, 0, 82776⟩=true := by decide +kernel
private theorem map225 : testWitness ⟨640699, 8289, 2, 174147⟩=true := by decide +kernel
private theorem map226 : testWitness ⟨641205, 8258, 0, 50520⟩=true := by decide +kernel
private theorem map227 : testWitness ⟨641469, 8274, 2, 170115⟩=true := by decide +kernel
private theorem map228 : testWitness ⟨642231, 8259, 1, 140120⟩=true := by decide +kernel
private theorem map229 : testWitness ⟨642958, 1584, 1, 140099⟩=true := by decide +kernel
private theorem map230 : testWitness ⟨647088, 6720, 2, 71205⟩=true := by decide +kernel
private def group224 : List Witness := [⟨640179, 8257, 0, 82776⟩, ⟨640699, 8289, 2, 174147⟩, ⟨641205, 8258, 0, 50520⟩, ⟨641469, 8274, 2, 170115⟩, ⟨642231, 8259, 1, 140120⟩, ⟨642958, 1584, 1, 140099⟩, ⟨647088, 6720, 2, 71205⟩]
private theorem group224OK : every testWitness group224=true :=
  verifyCons map224 (verifyCons map225 (verifyCons map226 (verifyCons map227 (verifyCons map228 (verifyCons map229 (verifyCons map230 (rfl)))))))

private theorem map231 : testWitness ⟨647482, 8272, 0, 86787⟩=true := by decide +kernel
private theorem map232 : testWitness ⟨647740, 8288, 0, 54531⟩=true := by decide +kernel
private theorem map233 : testWitness ⟨647998, 8304, 1, 172803⟩=true := by decide +kernel
private theorem map234 : testWitness ⟨648765, 8289, 2, 137880⟩=true := by decide +kernel
private theorem map235 : testWitness ⟨649531, 8274, 2, 141912⟩=true := by decide +kernel
private theorem map236 : testWitness ⟨650313, 9220, 0, 143501⟩=true := by decide +kernel
private theorem map237 : testWitness ⟨650576, 9344, 0, 78093⟩=true := by decide +kernel
private def group231 : List Witness := [⟨647482, 8272, 0, 86787⟩, ⟨647740, 8288, 0, 54531⟩, ⟨647998, 8304, 1, 172803⟩, ⟨648765, 8289, 2, 137880⟩, ⟨649531, 8274, 2, 141912⟩, ⟨650313, 9220, 0, 143501⟩, ⟨650576, 9344, 0, 78093⟩]
private theorem group231OK : every testWitness group231=true :=
  verifyCons map231 (verifyCons map232 (verifyCons map233 (verifyCons map234 (verifyCons map235 (verifyCons map236 (verifyCons map237 (rfl)))))))

private theorem map238 : testWitness ⟨650585, 9348, 2, 140841⟩=true := by decide +kernel
private theorem map239 : testWitness ⟨650848, 9472, 0, 45333⟩=true := by decide +kernel
private theorem map240 : testWitness ⟨650857, 9476, 2, 136746⟩=true := by decide +kernel
private theorem map241 : testWitness ⟨651120, 9600, 2, 71212⟩=true := by decide +kernel
private theorem map242 : testWitness ⟨658389, 642, 0, 176772⟩=true := by decide +kernel
private theorem map243 : testWitness ⟨667600, 1664, 0, 78660⟩=true := by decide +kernel
private theorem map244 : testWitness ⟨667605, 1666, 2, 173664⟩=true := by decide +kernel
private def group238 : List Witness := [⟨650585, 9348, 2, 140841⟩, ⟨650848, 9472, 0, 45333⟩, ⟨650857, 9476, 2, 136746⟩, ⟨651120, 9600, 2, 71212⟩, ⟨658389, 642, 0, 176772⟩, ⟨667600, 1664, 0, 78660⟩, ⟨667605, 1666, 2, 173664⟩]
private theorem group238OK : every testWitness group238=true :=
  verifyCons map238 (verifyCons map239 (verifyCons map240 (verifyCons map241 (verifyCons map242 (verifyCons map243 (verifyCons map244 (rfl)))))))

private theorem map245 : testWitness ⟨669574, 2568, 0, 82251⟩=true := by decide +kernel
private theorem map246 : testWitness ⟨669639, 2572, 2, 174105⟩=true := by decide +kernel
private theorem map247 : testWitness ⟨677523, 2561, 0, 86297⟩=true := by decide +kernel
private theorem map248 : testWitness ⟨677577, 2564, 0, 21785⟩=true := by decide +kernel
private theorem map249 : testWitness ⟨677595, 2565, 1, 172313⟩=true := by decide +kernel
private theorem map250 : testWitness ⟨685773, 2572, 2, 133771⟩=true := by decide +kernel
private theorem map251 : testWitness ⟨694156, 2592, 0, 17739⟩=true := by decide +kernel
private def group245 : List Witness := [⟨669574, 2568, 0, 82251⟩, ⟨669639, 2572, 2, 174105⟩, ⟨677523, 2561, 0, 86297⟩, ⟨677577, 2564, 0, 21785⟩, ⟨677595, 2565, 1, 172313⟩, ⟨685773, 2572, 2, 133771⟩, ⟨694156, 2592, 0, 17739⟩]
private theorem group245OK : every testWitness group245=true :=
  verifyCons map245 (verifyCons map246 (verifyCons map247 (verifyCons map248 (verifyCons map249 (verifyCons map250 (verifyCons map251 (rfl)))))))

private theorem map252 : testWitness ⟨694173, 2593, 2, 166041⟩=true := by decide +kernel
private theorem map253 : testWitness ⟨695248, 4736, 0, 13140⟩=true := by decide +kernel
private theorem map254 : testWitness ⟨695253, 4738, 2, 165474⟩=true := by decide +kernel
private theorem map255 : testWitness ⟨697683, 8321, 0, 82265⟩=true := by decide +kernel
private theorem map256 : testWitness ⟨698199, 8353, 2, 174091⟩=true := by decide +kernel
private theorem map257 : testWitness ⟨700761, 8324, 0, 17753⟩=true := by decide +kernel
private theorem map258 : testWitness ⟨700893, 8332, 2, 166027⟩=true := by decide +kernel
private def group252 : List Witness := [⟨694173, 2593, 2, 166041⟩, ⟨695248, 4736, 0, 13140⟩, ⟨695253, 4738, 2, 165474⟩, ⟨697683, 8321, 0, 82265⟩, ⟨698199, 8353, 2, 174091⟩, ⟨700761, 8324, 0, 17753⟩, ⟨700893, 8332, 2, 166027⟩]
private theorem group252OK : every testWitness group252=true :=
  verifyCons map252 (verifyCons map253 (verifyCons map254 (verifyCons map255 (verifyCons map256 (verifyCons map257 (verifyCons map258 (rfl)))))))

private theorem map259 : testWitness ⟨701787, 8325, 1, 139609⟩=true := by decide +kernel
private theorem map260 : testWitness ⟨702350, 2600, 1, 139595⟩=true := by decide +kernel
private theorem map261 : testWitness ⟨704464, 5760, 2, 67173⟩=true := by decide +kernel
private theorem map262 : testWitness ⟨710295, 2593, 2, 141835⟩=true := by decide +kernel
private theorem map263 : testWitness ⟨712918, 8328, 0, 86283⟩=true := by decide +kernel
private theorem map264 : testWitness ⟨713308, 8352, 0, 21771⟩=true := by decide +kernel
private theorem map265 : testWitness ⟨713438, 8360, 1, 172299⟩=true := by decide +kernel
private def group259 : List Witness := [⟨701787, 8325, 1, 139609⟩, ⟨702350, 2600, 1, 139595⟩, ⟨704464, 5760, 2, 67173⟩, ⟨710295, 2593, 2, 141835⟩, ⟨712918, 8328, 0, 86283⟩, ⟨713308, 8352, 0, 21771⟩, ⟨713438, 8360, 1, 172299⟩]
private theorem group259OK : every testWitness group259=true :=
  verifyCons map259 (verifyCons map260 (verifyCons map261 (verifyCons map262 (verifyCons map263 (verifyCons map264 (verifyCons map265 (rfl)))))))

private theorem map266 : testWitness ⟨714333, 8353, 2, 133785⟩=true := by decide +kernel
private theorem map267 : testWitness ⟨717015, 8332, 2, 141849⟩=true := by decide +kernel
private theorem map268 : testWitness ⟨717861, 10242, 0, 144005⟩=true := by decide +kernel
private theorem map269 : testWitness ⟨718000, 10304, 0, 78597⟩=true := by decide +kernel
private theorem map270 : testWitness ⟨718005, 10306, 2, 140904⟩=true := by decide +kernel
private theorem map271 : testWitness ⟨718432, 10496, 0, 13077⟩=true := by decide +kernel
private theorem map272 : testWitness ⟨718437, 10498, 2, 132714⟩=true := by decide +kernel
private def group266 : List Witness := [⟨714333, 8353, 2, 133785⟩, ⟨717015, 8332, 2, 141849⟩, ⟨717861, 10242, 0, 144005⟩, ⟨718000, 10304, 0, 78597⟩, ⟨718005, 10306, 2, 140904⟩, ⟨718432, 10496, 0, 13077⟩, ⟨718437, 10498, 2, 132714⟩]
private theorem group266OK : every testWitness group266=true :=
  verifyCons map266 (verifyCons map267 (verifyCons map268 (verifyCons map269 (verifyCons map270 (verifyCons map271 (verifyCons map272 (rfl)))))))

private theorem map273 : testWitness ⟨718576, 10560, 2, 67180⟩=true := by decide +kernel
private theorem map274 : testWitness ⟨727149, 16390, 0, 102754⟩=true := by decide +kernel
private theorem map275 : testWitness ⟨727533, 16902, 2, 176660⟩=true := by decide +kernel
private theorem map276 : testWitness ⟨733029, 1666, 2, 105092⟩=true := by decide +kernel
private theorem map277 : testWitness ⟨743145, 2628, 2, 101004⟩=true := by decide +kernel
private theorem map278 : testWitness ⟨751725, 24582, 2, 143893⟩=true := by decide +kernel
private theorem map279 : testWitness ⟨756269, 16418, 0, 45410⟩=true := by decide +kernel
private def group273 : List Witness := [⟨718576, 10560, 2, 67180⟩, ⟨727149, 16390, 0, 102754⟩, ⟨727533, 16902, 2, 176660⟩, ⟨733029, 1666, 2, 105092⟩, ⟨743145, 2628, 2, 101004⟩, ⟨751725, 24582, 2, 143893⟩, ⟨756269, 16418, 0, 45410⟩]
private theorem group273OK : every testWitness group273=true :=
  verifyCons map273 (verifyCons map274 (verifyCons map275 (verifyCons map276 (verifyCons map277 (verifyCons map278 (verifyCons map279 (rfl)))))))

private theorem map280 : testWitness ⟨756541, 16546, 2, 169492⟩=true := by decide +kernel
private theorem map281 : testWitness ⟨758349, 16420, 0, 13154⟩=true := by decide +kernel
private theorem map282 : testWitness ⟨758493, 16484, 2, 165460⟩=true := by decide +kernel
private theorem map283 : testWitness ⟨760429, 16422, 1, 102754⟩=true := by decide +kernel
private theorem map284 : testWitness ⟨760816, 4800, 1, 102740⟩=true := by decide +kernel
private theorem map285 : testWitness ⟨761740, 3616, 2, 34973⟩=true := by decide +kernel
private theorem map286 : testWitness ⟨767565, 17444, 2, 132693⟩=true := by decide +kernel
private def group280 : List Witness := [⟨756541, 16546, 2, 169492⟩, ⟨758349, 16420, 0, 13154⟩, ⟨758493, 16484, 2, 165460⟩, ⟨760429, 16422, 1, 102754⟩, ⟨760816, 4800, 1, 102740⟩, ⟨761740, 3616, 2, 34973⟩, ⟨767565, 17444, 2, 132693⟩]
private theorem group280OK : every testWitness group280=true :=
  verifyCons map280 (verifyCons map281 (verifyCons map282 (verifyCons map283 (verifyCons map284 (verifyCons map285 (verifyCons map286 (rfl)))))))

private theorem map287 : testWitness ⟨768345, 9348, 2, 100493⟩=true := by decide +kernel
private theorem map288 : testWitness ⟨773677, 18466, 2, 136725⟩=true := by decide +kernel
private theorem map289 : testWitness ⟨776373, 10306, 2, 104581⟩=true := by decide +kernel
private theorem map290 : testWitness ⟨778876, 8416, 2, 35484⟩=true := by decide +kernel
private theorem map291 : testWitness ⟨786016, 11520, 1, 102677⟩=true := by decide +kernel
private theorem map292 : testWitness ⟨788451, 769, 0, 177220⟩=true := by decide +kernel
private theorem map293 : testWitness ⟨798688, 1792, 0, 46404⟩=true := by decide +kernel
private def group287 : List Witness := [⟨768345, 9348, 2, 100493⟩, ⟨773677, 18466, 2, 136725⟩, ⟨776373, 10306, 2, 104581⟩, ⟨778876, 8416, 2, 35484⟩, ⟨786016, 11520, 1, 102677⟩, ⟨788451, 769, 0, 177220⟩, ⟨798688, 1792, 0, 46404⟩]
private theorem group287OK : every testWitness group287=true :=
  verifyCons map287 (verifyCons map288 (verifyCons map289 (verifyCons map290 (verifyCons map291 (verifyCons map292 (verifyCons map293 (rfl)))))))

private theorem map294 : testWitness ⟨798691, 1793, 2, 169632⟩=true := by decide +kernel
private theorem map295 : testWitness ⟨801670, 4616, 0, 49491⟩=true := by decide +kernel
private theorem map296 : testWitness ⟨801735, 4620, 2, 170010⟩=true := by decide +kernel
private theorem map297 : testWitness ⟨808928, 2816, 0, 13644⟩=true := by decide +kernel
private theorem map298 : testWitness ⟨808931, 2817, 2, 165537⟩=true := by decide +kernel
private theorem map299 : testWitness ⟨809866, 4624, 0, 17235⟩=true := by decide +kernel
private theorem map300 : testWitness ⟨809899, 4626, 2, 165978⟩=true := by decide +kernel
private def group294 : List Witness := [⟨798691, 1793, 2, 169632⟩, ⟨801670, 4616, 0, 49491⟩, ⟨801735, 4620, 2, 170010⟩, ⟨808928, 2816, 0, 13644⟩, ⟨808931, 2817, 2, 165537⟩, ⟨809866, 4624, 0, 17235⟩, ⟨809899, 4626, 2, 165978⟩]
private theorem group294OK : every testWitness group294=true :=
  verifyCons map294 (verifyCons map295 (verifyCons map296 (verifyCons map297 (verifyCons map298 (verifyCons map299 (verifyCons map300 (rfl)))))))

private theorem map301 : testWitness ⟨813669, 8450, 0, 49498⟩=true := by decide +kernel
private theorem map302 : testWitness ⟨813927, 8466, 2, 170003⟩=true := by decide +kernel
private theorem map303 : testWitness ⟨815721, 8452, 0, 17242⟩=true := by decide +kernel
private theorem map304 : testWitness ⟨815851, 8460, 2, 165971⟩=true := by decide +kernel
private theorem map305 : testWitness ⟨817773, 8454, 1, 135514⟩=true := by decide +kernel
private theorem map306 : testWitness ⟨818062, 4632, 1, 135507⟩=true := by decide +kernel
private theorem map307 : testWitness ⟨819168, 3840, 2, 34469⟩=true := by decide +kernel
private def group301 : List Witness := [⟨813669, 8450, 0, 49498⟩, ⟨813927, 8466, 2, 170003⟩, ⟨815721, 8452, 0, 17242⟩, ⟨815851, 8460, 2, 165971⟩, ⟨817773, 8454, 1, 135514⟩, ⟨818062, 4632, 1, 135507⟩, ⟨819168, 3840, 2, 34469⟩]
private theorem group301OK : every testWitness group301=true :=
  verifyCons map301 (verifyCons map302 (verifyCons map303 (verifyCons map304 (verifyCons map305 (verifyCons map306 (verifyCons map307 (rfl)))))))

private theorem map308 : testWitness ⟨825765, 4610, 0, 53530⟩=true := by decide +kernel
private theorem map309 : testWitness ⟨825801, 4612, 0, 21274⟩=true := by decide +kernel
private theorem map310 : testWitness ⟨825837, 4614, 1, 168218⟩=true := by decide +kernel
private theorem map311 : testWitness ⟨833995, 4620, 2, 133715⟩=true := by decide +kernel
private theorem map312 : testWitness ⟨842151, 4626, 2, 137747⟩=true := by decide +kernel
private theorem map313 : testWitness ⟨844006, 8456, 0, 53523⟩=true := by decide +kernel
private theorem map314 : testWitness ⟨844138, 8464, 0, 21267⟩=true := by decide +kernel
private def group308 : List Witness := [⟨825765, 4610, 0, 53530⟩, ⟨825801, 4612, 0, 21274⟩, ⟨825837, 4614, 1, 168218⟩, ⟨833995, 4620, 2, 133715⟩, ⟨842151, 4626, 2, 137747⟩, ⟨844006, 8456, 0, 53523⟩, ⟨844138, 8464, 0, 21267⟩]
private theorem group308OK : every testWitness group308=true :=
  verifyCons map308 (verifyCons map309 (verifyCons map310 (verifyCons map311 (verifyCons map312 (verifyCons map313 (verifyCons map314 (rfl)))))))

private theorem map315 : testWitness ⟨844270, 8472, 1, 168211⟩=true := by decide +kernel
private theorem map316 : testWitness ⟨846187, 8466, 2, 133722⟩=true := by decide +kernel
private theorem map317 : testWitness ⟨848103, 8460, 2, 137754⟩=true := by decide +kernel
private theorem map318 : testWitness ⟨849939, 12289, 0, 144453⟩=true := by decide +kernel
private theorem map319 : testWitness ⟨850096, 12352, 0, 46341⟩=true := by decide +kernel
private theorem map320 : testWitness ⟨850099, 12353, 2, 136872⟩=true := by decide +kernel
private theorem map321 : testWitness ⟨850256, 12416, 0, 13581⟩=true := by decide +kernel
private def group315 : List Witness := [⟨844270, 8472, 1, 168211⟩, ⟨846187, 8466, 2, 133722⟩, ⟨848103, 8460, 2, 137754⟩, ⟨849939, 12289, 0, 144453⟩, ⟨850096, 12352, 0, 46341⟩, ⟨850099, 12353, 2, 136872⟩, ⟨850256, 12416, 0, 13581⟩]
private theorem group315OK : every testWitness group315=true :=
  verifyCons map315 (verifyCons map316 (verifyCons map317 (verifyCons map318 (verifyCons map319 (verifyCons map320 (verifyCons map321 (rfl)))))))

private theorem map322 : testWitness ⟨850259, 12417, 2, 132777⟩=true := by decide +kernel
private theorem map323 : testWitness ⟨850416, 12480, 2, 34476⟩=true := by decide +kernel
private theorem map324 : testWitness ⟨857179, 16389, 0, 106849⟩=true := by decide +kernel
private theorem map325 : testWitness ⟨857819, 16901, 2, 177164⟩=true := by decide +kernel
private theorem map326 : testWitness ⟨864083, 1793, 2, 109124⟩=true := by decide +kernel
private theorem map327 : testWitness ⟨869659, 16401, 0, 78177⟩=true := by decide +kernel
private theorem map328 : testWitness ⟨870203, 16657, 2, 173580⟩=true := by decide +kernel
private def group322 : List Witness := [⟨850259, 12417, 2, 132777⟩, ⟨850416, 12480, 2, 34476⟩, ⟨857179, 16389, 0, 106849⟩, ⟨857819, 16901, 2, 177164⟩, ⟨864083, 1793, 2, 109124⟩, ⟨869659, 16401, 0, 78177⟩, ⟨870203, 16657, 2, 173580⟩]
private theorem group322OK : every testWitness group322=true :=
  verifyCons map322 (verifyCons map323 (verifyCons map324 (verifyCons map325 (verifyCons map326 (verifyCons map327 (verifyCons map328 (rfl)))))))

private theorem map329 : testWitness ⟨872779, 16404, 0, 13665⟩=true := by decide +kernel
private theorem map330 : testWitness ⟨872939, 16468, 2, 165516⟩=true := by decide +kernel
private theorem map331 : testWitness ⟨873819, 16405, 1, 106849⟩=true := by decide +kernel
private theorem map332 : testWitness ⟨874480, 2880, 1, 106828⟩=true := by decide +kernel
private theorem map333 : testWitness ⟨876426, 5648, 2, 67677⟩=true := by decide +kernel
private theorem map334 : testWitness ⟨882281, 9476, 2, 100437⟩=true := by decide +kernel
private theorem map335 : testWitness ⟨883019, 17428, 2, 132749⟩=true := by decide +kernel
private def group329 : List Witness := [⟨872779, 16404, 0, 13665⟩, ⟨872939, 16468, 2, 165516⟩, ⟨873819, 16405, 1, 106849⟩, ⟨874480, 2880, 1, 106828⟩, ⟨876426, 5648, 2, 67677⟩, ⟨882281, 9476, 2, 100437⟩, ⟨883019, 17428, 2, 132749⟩]
private theorem group329OK : every testWitness group329=true :=
  verifyCons map329 (verifyCons map330 (verifyCons map331 (verifyCons map332 (verifyCons map333 (verifyCons map334 (verifyCons map335 (rfl)))))))

private theorem map336 : testWitness ⟨891353, 4676, 2, 100948⟩=true := by decide +kernel
private theorem map337 : testWitness ⟨898139, 24581, 2, 144397⟩=true := by decide +kernel
private theorem map338 : testWitness ⟨904475, 20497, 2, 140813⟩=true := by decide +kernel
private theorem map339 : testWitness ⟨906419, 12353, 2, 108613⟩=true := by decide +kernel
private theorem map340 : testWitness ⟨909690, 8528, 2, 68188⟩=true := by decide +kernel
private theorem map341 : testWitness ⟨916816, 13440, 1, 106765⟩=true := by decide +kernel
private theorem map342 : testWitness ⟨920631, 16387, 0, 107360⟩=true := by decide +kernel
private def group336 : List Witness := [⟨891353, 4676, 2, 100948⟩, ⟨898139, 24581, 2, 144397⟩, ⟨904475, 20497, 2, 140813⟩, ⟨906419, 12353, 2, 108613⟩, ⟨909690, 8528, 2, 68188⟩, ⟨916816, 13440, 1, 106765⟩, ⟨920631, 16387, 0, 107360⟩]
private theorem group336OK : every testWitness group336=true :=
  verifyCons map336 (verifyCons map337 (verifyCons map338 (verifyCons map339 (verifyCons map340 (verifyCons map341 (verifyCons map342 (rfl)))))))

private theorem map343 : testWitness ⟨921399, 16899, 2, 177220⟩=true := by decide +kernel
private theorem map344 : testWitness ⟨926871, 16393, 0, 78688⟩=true := by decide +kernel
private theorem map345 : testWitness ⟨927447, 16649, 2, 173636⟩=true := by decide +kernel
private theorem map346 : testWitness ⟨927911, 16394, 0, 46432⟩=true := by decide +kernel
private theorem map347 : testWitness ⟨928231, 16522, 2, 169604⟩=true := by decide +kernel
private theorem map348 : testWitness ⟨928951, 16395, 1, 107360⟩=true := by decide +kernel
private theorem map349 : testWitness ⟨929776, 1920, 1, 107332⟩=true := by decide +kernel
private def group343 : List Witness := [⟨921399, 16899, 2, 177220⟩, ⟨926871, 16393, 0, 78688⟩, ⟨927447, 16649, 2, 173636⟩, ⟨927911, 16394, 0, 46432⟩, ⟨928231, 16522, 2, 169604⟩, ⟨928951, 16395, 1, 107360⟩, ⟨929776, 1920, 1, 107332⟩]
private theorem group343OK : every testWitness group343=true :=
  verifyCons map343 (verifyCons map344 (verifyCons map345 (verifyCons map346 (verifyCons map347 (verifyCons map348 (verifyCons map349 (rfl)))))))

private theorem map350 : testWitness ⟨933766, 6664, 2, 71709⟩=true := by decide +kernel
private theorem map351 : testWitness ⟨939699, 2817, 2, 109068⟩=true := by decide +kernel
private theorem map352 : testWitness ⟨945765, 10498, 2, 104469⟩=true := by decide +kernel
private theorem map353 : testWitness ⟨948391, 18442, 2, 136837⟩=true := by decide +kernel
private theorem map354 : testWitness ⟨956853, 4738, 2, 104980⟩=true := by decide +kernel
private theorem map355 : testWitness ⟨961875, 12417, 2, 108557⟩=true := by decide +kernel
private theorem map356 : testWitness ⟨963735, 20489, 2, 140869⟩=true := by decide +kernel
private def group350 : List Witness := [⟨933766, 6664, 2, 71709⟩, ⟨939699, 2817, 2, 109068⟩, ⟨945765, 10498, 2, 104469⟩, ⟨948391, 18442, 2, 136837⟩, ⟨956853, 4738, 2, 104980⟩, ⟨961875, 12417, 2, 108557⟩, ⟨963735, 20489, 2, 140869⟩]
private theorem group350OK : every testWitness group350=true :=
  verifyCons map350 (verifyCons map351 (verifyCons map352 (verifyCons map353 (verifyCons map354 (verifyCons map355 (verifyCons map356 (rfl)))))))

private theorem map357 : testWitness ⟨969783, 24579, 2, 144453⟩=true := by decide +kernel
private theorem map358 : testWitness ⟨975094, 8584, 2, 72220⟩=true := by decide +kernel
private theorem map359 : testWitness ⟨982192, 14400, 1, 107269⟩=true := by decide +kernel
private theorem map360 : testWitness ⟨984675, 16641, 0, 119876⟩=true := by decide +kernel
private theorem map361 : testWitness ⟨984963, 16897, 0, 87620⟩=true := by decide +kernel
private theorem map362 : testWitness ⟨985059, 17153, 1, 177220⟩=true := by decide +kernel
private theorem map363 : testWitness ⟨985429, 16514, 0, 119428⟩=true := by decide +kernel
private def group357 : List Witness := [⟨969783, 24579, 2, 144453⟩, ⟨975094, 8584, 2, 72220⟩, ⟨982192, 14400, 1, 107269⟩, ⟨984675, 16641, 0, 119876⟩, ⟨984963, 16897, 0, 87620⟩, ⟨985059, 17153, 1, 177220⟩, ⟨985429, 16514, 0, 119428⟩]
private theorem group357OK : every testWitness group357=true :=
  verifyCons map357 (verifyCons map358 (verifyCons map359 (verifyCons map360 (verifyCons map361 (verifyCons map362 (verifyCons map363 (rfl)))))))

private theorem map364 : testWitness ⟨985989, 16898, 0, 54916⟩=true := by decide +kernel
private theorem map365 : testWitness ⟨986069, 17026, 1, 176772⟩=true := by decide +kernel
private theorem map366 : testWitness ⟨987015, 16899, 2, 72416⟩=true := by decide +kernel
private theorem map367 : testWitness ⟨987321, 16452, 0, 118924⟩=true := by decide +kernel
private theorem map368 : testWitness ⟨988041, 16900, 0, 22156⟩=true := by decide +kernel
private theorem map369 : testWitness ⟨988089, 16964, 1, 176268⟩=true := by decide +kernel
private theorem map370 : testWitness ⟨989067, 16901, 2, 68321⟩=true := by decide +kernel
private def group364 : List Witness := [⟨985989, 16898, 0, 54916⟩, ⟨986069, 17026, 1, 176772⟩, ⟨987015, 16899, 2, 72416⟩, ⟨987321, 16452, 0, 118924⟩, ⟨988041, 16900, 0, 22156⟩, ⟨988089, 16964, 1, 176268⟩, ⟨989067, 16901, 2, 68321⟩]
private theorem group364OK : every testWitness group364=true :=
  verifyCons map364 (verifyCons map365 (verifyCons map366 (verifyCons map367 (verifyCons map368 (verifyCons map369 (verifyCons map370 (rfl)))))))

private theorem map371 : testWitness ⟨990093, 16902, 2, 35554⟩=true := by decide +kernel
private theorem map372 : testWitness ⟨991574, 16520, 0, 86724⟩=true := by decide +kernel
private theorem map373 : testWitness ⟨991846, 16648, 0, 54468⟩=true := by decide +kernel
private theorem map374 : testWitness ⟨992118, 16776, 1, 172740⟩=true := by decide +kernel
private theorem map375 : testWitness ⟨992871, 16649, 2, 105120⟩=true := by decide +kernel
private theorem map376 : testWitness ⟨993623, 16522, 2, 109152⟩=true := by decide +kernel
private theorem map377 : testWitness ⟨994377, 17412, 0, 114829⟩=true := by decide +kernel
private def group371 : List Witness := [⟨990093, 16902, 2, 35554⟩, ⟨991574, 16520, 0, 86724⟩, ⟨991846, 16648, 0, 54468⟩, ⟨992118, 16776, 1, 172740⟩, ⟨992871, 16649, 2, 105120⟩, ⟨993623, 16522, 2, 109152⟩, ⟨994377, 17412, 0, 114829⟩]
private theorem group371OK : every testWitness group371=true :=
  verifyCons map371 (verifyCons map372 (verifyCons map373 (verifyCons map374 (verifyCons map375 (verifyCons map376 (verifyCons map377 (rfl)))))))

private theorem map378 : testWitness ⟨994570, 17424, 0, 82125⟩=true := by decide +kernel
private theorem map379 : testWitness ⟨994635, 17428, 2, 108585⟩=true := by decide +kernel
private theorem map380 : testWitness ⟨994828, 17440, 0, 49365⟩=true := by decide +kernel
private theorem map381 : testWitness ⟨994893, 17444, 2, 104490⟩=true := by decide +kernel
private theorem map382 : testWitness ⟨995086, 17456, 2, 71723⟩=true := by decide +kernel
private theorem map383 : testWitness ⟨999610, 16464, 0, 86220⟩=true := by decide +kernel
private theorem map384 : testWitness ⟨1000042, 16656, 0, 21708⟩=true := by decide +kernel
private def group378 : List Witness := [⟨994570, 17424, 0, 82125⟩, ⟨994635, 17428, 2, 108585⟩, ⟨994828, 17440, 0, 49365⟩, ⟨994893, 17444, 2, 104490⟩, ⟨995086, 17456, 2, 71723⟩, ⟨999610, 16464, 0, 86220⟩, ⟨1000042, 16656, 0, 21708⟩]
private theorem group378OK : every testWitness group378=true :=
  verifyCons map378 (verifyCons map379 (verifyCons map380 (verifyCons map381 (verifyCons map382 (verifyCons map383 (verifyCons map384 (rfl)))))))

private theorem map385 : testWitness ⟨1000186, 16720, 1, 172236⟩=true := by decide +kernel
private theorem map386 : testWitness ⟨1001067, 16657, 2, 101025⟩=true := by decide +kernel
private theorem map387 : testWitness ⟨1003707, 16468, 2, 109089⟩=true := by decide +kernel
private theorem map388 : testWitness ⟨1004581, 18434, 0, 115333⟩=true := by decide +kernel
private theorem map389 : testWitness ⟨1004678, 18440, 0, 82629⟩=true := by decide +kernel
private theorem map390 : testWitness ⟨1004711, 18442, 2, 108648⟩=true := by decide +kernel
private theorem map391 : testWitness ⟨1005068, 18464, 0, 17109⟩=true := by decide +kernel
private def group385 : List Witness := [⟨1000186, 16720, 1, 172236⟩, ⟨1001067, 16657, 2, 101025⟩, ⟨1003707, 16468, 2, 109089⟩, ⟨1004581, 18434, 0, 115333⟩, ⟨1004678, 18440, 0, 82629⟩, ⟨1004711, 18442, 2, 108648⟩, ⟨1005068, 18464, 0, 17109⟩]
private theorem group385OK : every testWitness group385=true :=
  verifyCons map385 (verifyCons map386 (verifyCons map387 (verifyCons map388 (verifyCons map389 (verifyCons map390 (verifyCons map391 (rfl)))))))

private theorem map392 : testWitness ⟨1005101, 18466, 2, 100458⟩=true := by decide +kernel
private theorem map393 : testWitness ⟨1005198, 18472, 2, 67691⟩=true := by decide +kernel
private theorem map394 : testWitness ⟨1008238, 16664, 2, 35491⟩=true := by decide +kernel
private theorem map395 : testWitness ⟨1015308, 19488, 1, 135381⟩=true := by decide +kernel
private theorem map396 : testWitness ⟨1015996, 16480, 0, 53460⟩=true := by decide +kernel
private theorem map397 : testWitness ⟨1016156, 16544, 0, 21204⟩=true := by decide +kernel
private theorem map398 : testWitness ⟨1016316, 16608, 1, 168148⟩=true := by decide +kernel
private def group392 : List Witness := [⟨1005101, 18466, 2, 100458⟩, ⟨1005198, 18472, 2, 67691⟩, ⟨1008238, 16664, 2, 35491⟩, ⟨1015308, 19488, 1, 135381⟩, ⟨1015996, 16480, 0, 53460⟩, ⟨1016156, 16544, 0, 21204⟩, ⟨1016316, 16608, 1, 168148⟩]
private theorem group392OK : every testWitness group392=true :=
  verifyCons map392 (verifyCons map393 (verifyCons map394 (verifyCons map395 (verifyCons map396 (verifyCons map397 (verifyCons map398 (rfl)))))))

private theorem map399 : testWitness ⟨1018205, 16546, 2, 100962⟩=true := by decide +kernel
private theorem map400 : testWitness ⟨1020093, 16484, 2, 104994⟩=true := by decide +kernel
private theorem map401 : testWitness ⟨1021971, 20481, 0, 115781⟩=true := by decide +kernel
private theorem map402 : testWitness ⟨1022086, 20488, 0, 50373⟩=true := by decide +kernel
private theorem map403 : testWitness ⟨1022103, 20489, 2, 104616⟩=true := by decide +kernel
private theorem map404 : testWitness ⟨1022218, 20496, 0, 17613⟩=true := by decide +kernel
private theorem map405 : testWitness ⟨1022235, 20497, 2, 100521⟩=true := by decide +kernel
private def group399 : List Witness := [⟨1018205, 16546, 2, 100962⟩, ⟨1020093, 16484, 2, 104994⟩, ⟨1021971, 20481, 0, 115781⟩, ⟨1022086, 20488, 0, 50373⟩, ⟨1022103, 20489, 2, 104616⟩, ⟨1022218, 20496, 0, 17613⟩, ⟨1022235, 20497, 2, 100521⟩]
private theorem group399OK : every testWitness group399=true :=
  verifyCons map399 (verifyCons map400 (verifyCons map401 (verifyCons map402 (verifyCons map403 (verifyCons map404 (verifyCons map405 (rfl)))))))

private theorem map406 : testWitness ⟨1022350, 20504, 2, 34987⟩=true := by decide +kernel
private theorem map407 : testWitness ⟨1024350, 16552, 2, 68195⟩=true := by decide +kernel
private theorem map408 : testWitness ⟨1031434, 21520, 1, 139469⟩=true := by decide +kernel
private theorem map409 : testWitness ⟨1032382, 16496, 2, 72227⟩=true := by decide +kernel
private theorem map410 : testWitness ⟨1039494, 22536, 1, 139973⟩=true := by decide +kernel
private theorem map411 : testWitness ⟨1040403, 24577, 0, 83525⟩=true := by decide +kernel
private theorem map412 : testWitness ⟨1040421, 24578, 0, 50821⟩=true := by decide +kernel
private def group406 : List Witness := [⟨1022350, 20504, 2, 34987⟩, ⟨1024350, 16552, 2, 68195⟩, ⟨1031434, 21520, 1, 139469⟩, ⟨1032382, 16496, 2, 72227⟩, ⟨1039494, 22536, 1, 139973⟩, ⟨1040403, 24577, 0, 83525⟩, ⟨1040421, 24578, 0, 50821⟩]
private theorem group406OK : every testWitness group406=true :=
  verifyCons map406 (verifyCons map407 (verifyCons map408 (verifyCons map409 (verifyCons map410 (verifyCons map411 (verifyCons map412 (rfl)))))))

private theorem map413 : testWitness ⟨1040439, 24579, 2, 71912⟩=true := by decide +kernel
private theorem map414 : testWitness ⟨1040457, 24580, 0, 18061⟩=true := by decide +kernel
private theorem map415 : testWitness ⟨1040475, 24581, 2, 67817⟩=true := by decide +kernel
private theorem map416 : testWitness ⟨1040493, 24582, 2, 35050⟩=true := by decide +kernel
private theorem map417 : testWitness ⟨1043529, 25604, 1, 143501⟩=true := by decide +kernel
private theorem map418 : testWitness ⟨1045541, 26626, 1, 144005⟩=true := by decide +kernel
private theorem map419 : testWitness ⟨1046547, 28673, 1, 144453⟩=true := by decide +kernel
private def group413 : List Witness := [⟨1040439, 24579, 2, 71912⟩, ⟨1040457, 24580, 0, 18061⟩, ⟨1040475, 24581, 2, 67817⟩, ⟨1040493, 24582, 2, 35050⟩, ⟨1043529, 25604, 1, 143501⟩, ⟨1045541, 26626, 1, 144005⟩, ⟨1046547, 28673, 1, 144453⟩]
private theorem group413OK : every testWitness group413=true :=
  verifyCons map413 (verifyCons map414 (verifyCons map415 (verifyCons map416 (verifyCons map417 (verifyCons map418 (verifyCons map419 (rfl)))))))

theorem allChecks : every testWitness sixWitnesses=true := by
  change every testWitness (group000 ++ (group007 ++ (group014 ++ (group021 ++ (group028 ++ (group035 ++ (group042 ++ (group049 ++ (group056 ++ (group063 ++ (group070 ++ (group077 ++ (group084 ++ (group091 ++ (group098 ++ (group105 ++ (group112 ++ (group119 ++ (group126 ++ (group133 ++ (group140 ++ (group147 ++ (group154 ++ (group161 ++ (group168 ++ (group175 ++ (group182 ++ (group189 ++ (group196 ++ (group203 ++ (group210 ++ (group217 ++ (group224 ++ (group231 ++ (group238 ++ (group245 ++ (group252 ++ (group259 ++ (group266 ++ (group273 ++ (group280 ++ (group287 ++ (group294 ++ (group301 ++ (group308 ++ (group315 ++ (group322 ++ (group329 ++ (group336 ++ (group343 ++ (group350 ++ (group357 ++ (group364 ++ (group371 ++ (group378 ++ (group385 ++ (group392 ++ (group399 ++ (group406 ++ (group413 ++ ([])))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))=true
  exact verifyJoin group000OK (verifyJoin group007OK (verifyJoin group014OK (verifyJoin group021OK (verifyJoin group028OK (verifyJoin group035OK (verifyJoin group042OK (verifyJoin group049OK (verifyJoin group056OK (verifyJoin group063OK (verifyJoin group070OK (verifyJoin group077OK (verifyJoin group084OK (verifyJoin group091OK (verifyJoin group098OK (verifyJoin group105OK (verifyJoin group112OK (verifyJoin group119OK (verifyJoin group126OK (verifyJoin group133OK (verifyJoin group140OK (verifyJoin group147OK (verifyJoin group154OK (verifyJoin group161OK (verifyJoin group168OK (verifyJoin group175OK (verifyJoin group182OK (verifyJoin group189OK (verifyJoin group196OK (verifyJoin group203OK (verifyJoin group210OK (verifyJoin group217OK (verifyJoin group224OK (verifyJoin group231OK (verifyJoin group238OK (verifyJoin group245OK (verifyJoin group252OK (verifyJoin group259OK (verifyJoin group266OK (verifyJoin group273OK (verifyJoin group280OK (verifyJoin group287OK (verifyJoin group294OK (verifyJoin group301OK (verifyJoin group308OK (verifyJoin group315OK (verifyJoin group322OK (verifyJoin group329OK (verifyJoin group336OK (verifyJoin group343OK (verifyJoin group350OK (verifyJoin group357OK (verifyJoin group364OK (verifyJoin group371OK (verifyJoin group378OK (verifyJoin group385OK (verifyJoin group392OK (verifyJoin group399OK (verifyJoin group406OK (verifyJoin group413OK (rfl))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

#print axioms allChecks
end FleetHelpers.MarkedNineGeometryChecks
