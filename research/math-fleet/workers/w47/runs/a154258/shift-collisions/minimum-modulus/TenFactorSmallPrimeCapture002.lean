import FiniteResiduePartitions
import TenFactorSampleValues
import TenFactorSmallPrimeEncoding

namespace A154258.TenFactorSmallPrimeCapture002

open TenFactorSampleValues TenFactorCertificate

set_option maxRecDepth 65000
set_option maxHeartbeats 0

private def codes157 : Array Nat := #[
  0, 1188, 1187, 1186, 52848, 4257, 1189, 0, 0, 1148, 1176, 4133, 1198, 61742, 1149, 4161, 1196, 1150, 0, 4345, 48258, 4289, 1151, 1199, 0, 0, 0, 1159, 0, 1166, 4101, 0,
  1197, 0, 43668, 4341, 0, 0, 59669, 4297, 4149, 0, 0, 56418, 1200, 0, 4317, 0, 1184, 4125, 1162, 1177, 0, 46728, 50298, 1163, 0, 0, 0, 1152, 43158, 1179, 1185, 0,
  1164, 0, 0, 0, 1178, 1158, 4249, 0, 0, 1183, 0, 0, 0, 1172, 4233, 4277, 1174, 0, 0, 0, 1156, 0, 0, 4261, 1154, 44688, 0, 4129, 0, 49788, 0, 1160,
  44178, 1182, 1195, 0, 0, 4105, 50043, 1161, 1173, 0, 45198, 1167, 0, 1155, 0, 4193, 0, 1180, 56163, 4137, 0, 0, 4213, 4197, 0, 0, 4169, 1181, 4157, 1171, 0, 0,
  49023, 0, 51063, 0, 0, 0, 1175, 1165, 4221, 1168, 4165, 0, 55908, 1157, 4349, 1170, 42845, 1169, 0, 45708, 1194, 0, 0, 1190, 4253, 1153, 1191, 1193, 1192
]

def residues157 : Finset Nat := {1, 2, 3, 4, 5, 6, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 21, 22, 23, 27, 29, 30, 32, 34, 35, 38, 39, 40, 43, 44, 46, 48, 49, 50, 51, 53, 54, 55, 59, 60, 61, 62, 64, 68, 69, 70, 73, 77, 78, 79, 80, 84, 87, 88, 89, 91, 93, 95, 96, 97, 98, 101, 102, 103, 104, 106, 107, 109, 111, 113, 114, 115, 118, 119, 122, 123, 124, 125, 128, 130, 134, 135, 136, 137, 138, 140, 141, 142, 143, 144, 145, 147, 148, 151, 152, 153, 154, 155, 156}

def code157 (residue : Nat) : Nat := (codes157[residue]?).getD 0

def parts157 (residue : Nat) : Finset Nat :=
  TenFactorSmallPrimeEncoding.part (code157 residue)

def choice157 (residue : Nat) : Nat :=
  TenFactorSmallPrimeEncoding.choice (code157 residue)

theorem partition157_checked :
    (Finset.range 255) ⊆ (residues157).biUnion parts157 ∧
    (∀ residue ∈ residues157,
      parts157 residue ⊆ Finset.range 255 ∧
      (∀ index ∈ parts157 residue, values index % 157 = residue) ∧
      (2 < (parts157 residue).card →
        choice157 residue ∈ Finset.range 5148 ∧
        labels (choice157 residue) = (157 : Int) ∧
        parts157 residue = masks (choice157 residue))) := by
  decide +kernel

theorem prime157_captured (residue : Nat)
    (large :
      2 < ((Finset.range 255).filter
        (fun index => values index % 157 = residue)).card) :
    ∃ choice ∈ Finset.range 5148, labels choice = (157 : Int) ∧
      (Finset.range 255).filter (fun index => values index % 157 = residue) =
        masks choice := by
  apply FiniteResiduePartitions.residue_class_captured
    (Finset.range 255) values 157 residues157 parts157
    (Finset.range 5148) masks labels partition157_checked.1
    (fun r hr => (partition157_checked.2 r hr).1)
    (fun r hr => (partition157_checked.2 r hr).2.1) ?_ residue large
  intro r member big
  obtain ⟨allowed, label, exact_mask⟩ :=
    (partition157_checked.2 r member).2.2 big
  exact ⟨choice157 r, allowed, label, exact_mask⟩

#print axioms partition157_checked
#print axioms prime157_captured

private def codes163 : Array Nat := #[
  1226, 60038, 60891, 1229, 1208, 67614, 59863, 4211, 48425, 60929, 47678, 1217, 4149, 55338, 4098, 4194, 0, 1201, 19001, 4288, 4238, 0, 1202, 54831, 34585, 4251, 38753, 0, 41833, 4174, 16389, 0,
  4255, 0, 1206, 0, 44623, 52093, 1220, 0, 4329, 1222, 4178, 1223, 0, 4117, 1216, 4179, 4282, 1225, 0, 67356, 0, 27421, 4199, 1209, 48036, 4208, 4109, 1203, 56689, 52363, 4256, 1227,
  4206, 1213, 56153, 50073, 0, 4272, 4259, 1214, 4278, 62474, 4252, 33381, 1205, 4240, 0, 46984, 4298, 4176, 4303, 26177, 42872, 0, 4239, 4156, 4270, 44419, 4155, 4202, 37163, 1228, 4207, 32009,
  4204, 4180, 1211, 4274, 50342, 4223, 1221, 0, 4159, 0, 4271, 35700, 28724, 4280, 4292, 4349, 4136, 0, 58295, 4198, 56517, 1219, 0, 0, 55115, 4302, 1207, 4129, 0, 68127, 4196, 57474,
  0, 50488, 4261, 42368, 0, 65300, 4306, 4236, 4305, 55704, 4228, 4264, 1212, 20541, 4113, 41557, 38239, 62987, 54090, 0, 4286, 4173, 1215, 0, 1218, 1204, 4162, 0, 4268, 4168, 67879, 1210,
  22339, 4164, 1224
]

def residues163 : Finset Nat := {0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 22, 23, 24, 25, 26, 28, 29, 30, 32, 34, 36, 37, 38, 40, 41, 42, 43, 45, 46, 47, 48, 49, 51, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 69, 70, 71, 72, 73, 74, 75, 76, 77, 79, 80, 81, 82, 83, 84, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 104, 106, 107, 108, 109, 110, 111, 112, 114, 115, 116, 117, 120, 121, 122, 123, 125, 126, 127, 129, 130, 131, 133, 134, 135, 136, 137, 138, 139, 140, 141, 142, 143, 144, 145, 146, 148, 149, 150, 152, 153, 154, 156, 157, 158, 159, 160, 161, 162}

def code163 (residue : Nat) : Nat := (codes163[residue]?).getD 0

def parts163 (residue : Nat) : Finset Nat :=
  TenFactorSmallPrimeEncoding.part (code163 residue)

def choice163 (residue : Nat) : Nat :=
  TenFactorSmallPrimeEncoding.choice (code163 residue)

theorem partition163_checked :
    (Finset.range 255) ⊆ (residues163).biUnion parts163 ∧
    (∀ residue ∈ residues163,
      parts163 residue ⊆ Finset.range 255 ∧
      (∀ index ∈ parts163 residue, values index % 163 = residue) ∧
      (2 < (parts163 residue).card →
        choice163 residue ∈ Finset.range 5148 ∧
        labels (choice163 residue) = (163 : Int) ∧
        parts163 residue = masks (choice163 residue))) := by
  decide +kernel

theorem prime163_captured (residue : Nat)
    (large :
      2 < ((Finset.range 255).filter
        (fun index => values index % 163 = residue)).card) :
    ∃ choice ∈ Finset.range 5148, labels choice = (163 : Int) ∧
      (Finset.range 255).filter (fun index => values index % 163 = residue) =
        masks choice := by
  apply FiniteResiduePartitions.residue_class_captured
    (Finset.range 255) values 163 residues163 parts163
    (Finset.range 5148) masks labels partition163_checked.1
    (fun r hr => (partition163_checked.2 r hr).1)
    (fun r hr => (partition163_checked.2 r hr).2.1) ?_ residue large
  intro r member big
  obtain ⟨allowed, label, exact_mask⟩ :=
    (partition163_checked.2 r member).2.2 big
  exact ⟨choice163 r, allowed, label, exact_mask⟩

#print axioms partition163_checked
#print axioms prime163_captured

private def codes167 : Array Nat := #[
  0, 61346, 1273, 1271, 0, 57520, 60580, 0, 0, 1230, 1272, 0, 0, 0, 1231, 0, 0, 1232, 1269, 1268, 1261, 0, 1233, 31287, 0, 1241, 0, 0, 1251, 0, 1234, 0,
  1267, 34856, 58540, 0, 42317, 0, 1247, 0, 57011, 1258, 34347, 60071, 33836, 36896, 50477, 1265, 56500, 1239, 0, 0, 1264, 0, 0, 0, 1245, 0, 0, 1235, 1248, 28227, 0, 33327,
  0, 32562, 0, 0, 1237, 26696, 57266, 0, 0, 1256, 0, 0, 0, 0, 0, 0, 34602, 1240, 0, 1254, 31542, 0, 0, 0, 0, 0, 0, 1238, 33582, 1257, 1250, 0,
  28736, 0, 1259, 1263, 0, 55991, 0, 30522, 0, 1260, 56246, 0, 29502, 1252, 1275, 59051, 0, 1242, 1246, 0, 1262, 4176, 0, 0, 36197, 0, 0, 29247, 1255, 0, 0, 0,
  1244, 0, 59306, 0, 27207, 0, 1253, 0, 0, 0, 0, 38237, 1249, 0, 53951, 0, 0, 0, 0, 0, 0, 0, 0, 4288, 1270, 1236, 1266, 0, 0, 30267, 25422, 0,
  1274, 0, 27462, 1243, 0, 0, 0
]

def residues167 : Finset Nat := {1, 2, 3, 5, 6, 9, 10, 14, 17, 18, 19, 20, 22, 23, 25, 28, 30, 32, 33, 34, 36, 38, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 52, 56, 59, 60, 61, 63, 65, 68, 69, 70, 73, 80, 81, 83, 84, 91, 92, 93, 94, 96, 98, 99, 101, 103, 105, 106, 108, 109, 110, 111, 113, 114, 116, 117, 120, 123, 124, 128, 130, 132, 134, 139, 140, 142, 151, 152, 153, 154, 157, 158, 160, 162, 163}

def code167 (residue : Nat) : Nat := (codes167[residue]?).getD 0

def parts167 (residue : Nat) : Finset Nat :=
  TenFactorSmallPrimeEncoding.part (code167 residue)

def choice167 (residue : Nat) : Nat :=
  TenFactorSmallPrimeEncoding.choice (code167 residue)

theorem partition167_checked :
    (Finset.range 255) ⊆ (residues167).biUnion parts167 ∧
    (∀ residue ∈ residues167,
      parts167 residue ⊆ Finset.range 255 ∧
      (∀ index ∈ parts167 residue, values index % 167 = residue) ∧
      (2 < (parts167 residue).card →
        choice167 residue ∈ Finset.range 5148 ∧
        labels (choice167 residue) = (167 : Int) ∧
        parts167 residue = masks (choice167 residue))) := by
  decide +kernel

theorem prime167_captured (residue : Nat)
    (large :
      2 < ((Finset.range 255).filter
        (fun index => values index % 167 = residue)).card) :
    ∃ choice ∈ Finset.range 5148, labels choice = (167 : Int) ∧
      (Finset.range 255).filter (fun index => values index % 167 = residue) =
        masks choice := by
  apply FiniteResiduePartitions.residue_class_captured
    (Finset.range 255) values 167 residues167 parts167
    (Finset.range 5148) masks labels partition167_checked.1
    (fun r hr => (partition167_checked.2 r hr).1)
    (fun r hr => (partition167_checked.2 r hr).2.1) ?_ residue large
  intro r member big
  obtain ⟨allowed, label, exact_mask⟩ :=
    (partition167_checked.2 r member).2.2 big
  exact ⟨choice167 r, allowed, label, exact_mask⟩

#print axioms partition167_checked
#print axioms prime167_captured

private def codes173 : Array Nat := #[
  0, 4327, 63976, 64230, 28738, 4138, 62547, 26446, 0, 64257, 1284, 1293, 0, 66058, 1276, 1303, 0, 1277, 0, 4296, 35652, 4131, 64516, 0, 0, 0, 4199, 0, 4136, 0, 58885, 4274,
  4134, 1299, 1304, 52050, 4262, 0, 4200, 0, 45151, 4284, 1306, 4322, 4130, 4303, 0, 0, 4260, 1309, 68371, 1296, 0, 4243, 4287, 1302, 65544, 0, 4263, 1278, 42112, 55947, 4282, 20527,
  4155, 0, 1294, 4240, 40508, 0, 4186, 4123, 4292, 4120, 4288, 4312, 4126, 47911, 0, 1287, 4291, 39523, 0, 1286, 4184, 1280, 1305, 1297, 1285, 4300, 52868, 0, 1290, 4175, 1308, 0,
  43831, 4242, 4196, 4172, 4236, 4176, 4239, 4302, 0, 49178, 4124, 1307, 0, 4271, 50339, 4166, 1291, 1282, 61562, 4147, 0, 4220, 1300, 4171, 4127, 0, 1301, 4231, 1283, 4144, 0, 0,
  4187, 4246, 4206, 1295, 4168, 58156, 0, 4316, 0, 4146, 54855, 1298, 1292, 4250, 4158, 4194, 0, 4252, 0, 4315, 0, 0, 0, 4216, 4247, 1279, 4180, 0, 43119, 0, 1281, 1288,
  4222, 0, 1289, 50050, 4215, 0, 56258, 55152, 4254, 58550, 34418, 34164, 4211
]

def residues173 : Finset Nat := {1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 13, 14, 15, 17, 19, 20, 21, 22, 26, 28, 30, 31, 32, 33, 34, 35, 36, 38, 40, 41, 42, 43, 44, 45, 48, 49, 50, 51, 53, 54, 55, 56, 58, 59, 60, 61, 62, 63, 64, 66, 67, 68, 70, 71, 72, 73, 74, 75, 76, 77, 79, 80, 81, 83, 84, 85, 86, 87, 88, 89, 90, 92, 93, 94, 96, 97, 98, 99, 100, 101, 102, 103, 105, 106, 107, 109, 110, 111, 112, 113, 114, 115, 117, 118, 119, 120, 122, 123, 124, 125, 128, 129, 130, 131, 132, 133, 135, 137, 138, 139, 140, 141, 142, 143, 145, 147, 151, 152, 153, 154, 156, 158, 159, 160, 162, 163, 164, 166, 167, 168, 169, 170, 171, 172}

def code173 (residue : Nat) : Nat := (codes173[residue]?).getD 0

def parts173 (residue : Nat) : Finset Nat :=
  TenFactorSmallPrimeEncoding.part (code173 residue)

def choice173 (residue : Nat) : Nat :=
  TenFactorSmallPrimeEncoding.choice (code173 residue)

theorem partition173_checked :
    (Finset.range 255) ⊆ (residues173).biUnion parts173 ∧
    (∀ residue ∈ residues173,
      parts173 residue ⊆ Finset.range 255 ∧
      (∀ index ∈ parts173 residue, values index % 173 = residue) ∧
      (2 < (parts173 residue).card →
        choice173 residue ∈ Finset.range 5148 ∧
        labels (choice173 residue) = (173 : Int) ∧
        parts173 residue = masks (choice173 residue))) := by
  decide +kernel

theorem prime173_captured (residue : Nat)
    (large :
      2 < ((Finset.range 255).filter
        (fun index => values index % 173 = residue)).card) :
    ∃ choice ∈ Finset.range 5148, labels choice = (173 : Int) ∧
      (Finset.range 255).filter (fun index => values index % 173 = residue) =
        masks choice := by
  apply FiniteResiduePartitions.residue_class_captured
    (Finset.range 255) values 173 residues173 parts173
    (Finset.range 5148) masks labels partition173_checked.1
    (fun r hr => (partition173_checked.2 r hr).1)
    (fun r hr => (partition173_checked.2 r hr).2.1) ?_ residue large
  intro r member big
  obtain ⟨allowed, label, exact_mask⟩ :=
    (partition173_checked.2 r member).2.2 big
  exact ⟨choice173 r, allowed, label, exact_mask⟩

#print axioms partition173_checked
#print axioms prime173_captured

private def codes179 : Array Nat := #[
  25662, 64710, 1329, 65515, 45922, 4257, 66026, 4269, 4208, 1310, 0, 1326, 0, 10005, 4098, 0, 4284, 63491, 4152, 1319, 0, 4296, 66052, 4232, 4273, 4267, 39722, 60889, 0, 4127, 13061, 1327,
  58906, 4255, 31516, 50342, 4175, 34606, 63860, 4140, 54603, 4213, 4275, 4327, 1313, 4185, 68108, 0, 4272, 4197, 16669, 4297, 4210, 51375, 54331, 0, 4178, 4141, 1318, 1311, 47156, 43796, 61069, 62321,
  53317, 50842, 4306, 4191, 1315, 61969, 17967, 0, 1317, 4221, 4307, 4290, 69136, 4156, 0, 1314, 4168, 4134, 4139, 1323, 4192, 4118, 4253, 0, 4162, 49705, 4302, 4176, 0, 4309, 4220, 4146,
  26660, 4199, 66924, 4170, 20243, 0, 37206, 4226, 4286, 48165, 0, 60292, 0, 1328, 47518, 4231, 4147, 4270, 63178, 4287, 4252, 4258, 1324, 1322, 4236, 4224, 4181, 4160, 0, 52055, 57543, 4128,
  0, 0, 0, 57145, 0, 4230, 0, 39448, 4248, 62924, 0, 4167, 53606, 4126, 29723, 1325, 1330, 1320, 61561, 1316, 59447, 4207, 4211, 4281, 0, 1312, 58573, 4345, 67338, 4238, 4279, 0,
  22084, 4186, 4247, 4291, 0, 0, 4219, 0, 68623, 0, 45199, 39202, 0, 42521, 0, 1321, 42128, 41512, 1331
]

def residues179 : Finset Nat := {0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 16, 17, 18, 19, 21, 22, 23, 24, 25, 26, 27, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 48, 49, 50, 51, 52, 53, 54, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 72, 73, 74, 75, 76, 77, 79, 80, 81, 82, 83, 84, 85, 86, 88, 89, 90, 91, 93, 94, 95, 96, 97, 98, 99, 100, 102, 103, 104, 105, 107, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 125, 126, 127, 131, 133, 135, 136, 137, 139, 140, 141, 142, 143, 144, 145, 146, 147, 148, 149, 150, 151, 153, 154, 155, 156, 157, 158, 160, 161, 162, 163, 166, 168, 170, 171, 173, 175, 176, 177, 178}

def code179 (residue : Nat) : Nat := (codes179[residue]?).getD 0

def parts179 (residue : Nat) : Finset Nat :=
  TenFactorSmallPrimeEncoding.part (code179 residue)

def choice179 (residue : Nat) : Nat :=
  TenFactorSmallPrimeEncoding.choice (code179 residue)

theorem partition179_checked :
    (Finset.range 255) ⊆ (residues179).biUnion parts179 ∧
    (∀ residue ∈ residues179,
      parts179 residue ⊆ Finset.range 255 ∧
      (∀ index ∈ parts179 residue, values index % 179 = residue) ∧
      (2 < (parts179 residue).card →
        choice179 residue ∈ Finset.range 5148 ∧
        labels (choice179 residue) = (179 : Int) ∧
        parts179 residue = masks (choice179 residue))) := by
  decide +kernel

theorem prime179_captured (residue : Nat)
    (large :
      2 < ((Finset.range 255).filter
        (fun index => values index % 179 = residue)).card) :
    ∃ choice ∈ Finset.range 5148, labels choice = (179 : Int) ∧
      (Finset.range 255).filter (fun index => values index % 179 = residue) =
        masks choice := by
  apply FiniteResiduePartitions.residue_class_captured
    (Finset.range 255) values 179 residues179 parts179
    (Finset.range 5148) masks labels partition179_checked.1
    (fun r hr => (partition179_checked.2 r hr).1)
    (fun r hr => (partition179_checked.2 r hr).2.1) ?_ residue large
  intro r member big
  obtain ⟨allowed, label, exact_mask⟩ :=
    (partition179_checked.2 r member).2.2 big
  exact ⟨choice179 r, allowed, label, exact_mask⟩

#print axioms partition179_checked
#print axioms prime179_captured

private def codes181 : Array Nat := #[
  0, 1369, 1368, 1367, 0, 0, 1370, 0, 0, 1332, 1363, 1365, 1376, 0, 1333, 0, 1375, 1334, 1348, 0, 0, 0, 1335, 1380, 0, 0, 0, 0, 0, 1360, 4101, 0,
  0, 0, 1374, 1349, 0, 0, 1341, 0, 1338, 0, 0, 1344, 0, 0, 0, 1353, 1347, 1355, 0, 1351, 1377, 0, 0, 1372, 0, 0, 0, 1336, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1352, 1364, 0, 0, 59231, 0, 1339, 0, 1357, 1346, 0, 0, 0, 1350, 0, 0, 0, 1373, 1358, 0, 0, 0, 0, 0, 0,
  0, 1343, 0, 1359, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 43811, 0, 1371, 0, 1361, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1366, 0, 1378, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1340, 1342, 0, 0, 0, 0, 0, 1337, 0, 0, 0, 0, 0, 0,
  1354, 1345, 0, 0, 0, 0, 1356, 1362, 0, 0, 0, 0, 0, 1379, 0, 0, 0, 0, 0, 0, 0
]

def residues181 : Finset Nat := {1, 2, 3, 6, 9, 10, 11, 12, 14, 16, 17, 18, 22, 23, 29, 30, 34, 35, 38, 40, 43, 47, 48, 49, 51, 52, 55, 59, 71, 72, 75, 77, 79, 80, 84, 88, 89, 97, 99, 112, 114, 116, 134, 136, 146, 147, 153, 160, 161, 166, 167, 173}

def code181 (residue : Nat) : Nat := (codes181[residue]?).getD 0

def parts181 (residue : Nat) : Finset Nat :=
  TenFactorSmallPrimeEncoding.part (code181 residue)

def choice181 (residue : Nat) : Nat :=
  TenFactorSmallPrimeEncoding.choice (code181 residue)

theorem partition181_checked :
    (Finset.range 255) ⊆ (residues181).biUnion parts181 ∧
    (∀ residue ∈ residues181,
      parts181 residue ⊆ Finset.range 255 ∧
      (∀ index ∈ parts181 residue, values index % 181 = residue) ∧
      (2 < (parts181 residue).card →
        choice181 residue ∈ Finset.range 5148 ∧
        labels (choice181 residue) = (181 : Int) ∧
        parts181 residue = masks (choice181 residue))) := by
  decide +kernel

theorem prime181_captured (residue : Nat)
    (large :
      2 < ((Finset.range 255).filter
        (fun index => values index % 181 = residue)).card) :
    ∃ choice ∈ Finset.range 5148, labels choice = (181 : Int) ∧
      (Finset.range 255).filter (fun index => values index % 181 = residue) =
        masks choice := by
  apply FiniteResiduePartitions.residue_class_captured
    (Finset.range 255) values 181 residues181 parts181
    (Finset.range 5148) masks labels partition181_checked.1
    (fun r hr => (partition181_checked.2 r hr).1)
    (fun r hr => (partition181_checked.2 r hr).2.1) ?_ residue large
  intro r member big
  obtain ⟨allowed, label, exact_mask⟩ :=
    (partition181_checked.2 r member).2.2 big
  exact ⟨choice181 r, allowed, label, exact_mask⟩

#print axioms partition181_checked
#print axioms prime181_captured

private def codes191 : Array Nat := #[
  0, 68742, 1396, 69627, 4153, 4120, 4346, 4112, 34111, 16897, 4290, 56679, 0, 4300, 4098, 1391, 0, 67587, 41780, 57527, 37896, 48198, 1381, 4181, 62691, 0, 4241, 0, 4335, 0, 1382, 0,
  55477, 4258, 4288, 0, 4315, 59594, 1384, 0, 39550, 37142, 1389, 67557, 60847, 35673, 4322, 52783, 49301, 52291, 1395, 0, 24081, 4154, 4135, 0, 4303, 55219, 32568, 4102, 4142, 53635, 4122, 1388,
  4282, 4141, 4261, 32777, 0, 4337, 64589, 55732, 4131, 0, 0, 4215, 31819, 4194, 0, 4107, 4129, 56100, 1393, 1387, 0, 4195, 4270, 4329, 1386, 44051, 4287, 0, 4280, 4262, 4202, 24594,
  1383, 4334, 4274, 4255, 0, 66968, 52039, 19228, 0, 59818, 66601, 4165, 4138, 61294, 39990, 0, 4175, 4293, 4342, 64271, 61477, 4145, 0, 58679, 4259, 4203, 4321, 17689, 4327, 0, 4117, 44617,
  66078, 4160, 4308, 4140, 25661, 63522, 46224, 57736, 0, 35123, 4128, 4108, 4233, 54898, 43799, 4263, 43563, 4214, 4316, 4264, 4192, 59150, 4164, 60110, 4281, 4103, 40575, 4220, 0, 4247, 1394, 4239,
  4197, 4226, 0, 4200, 0, 0, 0, 33907, 0, 35414, 1385, 58194, 1392, 54310, 4191, 0, 4196, 0, 64907, 0, 4336, 4246, 26408, 4123, 4170, 4190, 24898, 0, 27736, 54106, 1390
]

def residues191 : Finset Nat := {1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 17, 18, 19, 20, 21, 22, 23, 24, 26, 28, 30, 32, 33, 34, 36, 37, 38, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 52, 53, 54, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 69, 70, 71, 72, 75, 76, 77, 79, 80, 81, 82, 83, 85, 86, 87, 88, 89, 90, 92, 93, 94, 95, 96, 97, 98, 99, 101, 102, 103, 105, 106, 107, 108, 109, 110, 112, 113, 114, 115, 116, 117, 119, 120, 121, 122, 123, 124, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 137, 138, 139, 140, 141, 142, 143, 144, 145, 146, 147, 148, 149, 150, 151, 152, 153, 154, 155, 157, 158, 159, 160, 161, 163, 167, 169, 170, 171, 172, 173, 174, 176, 178, 180, 181, 182, 183, 184, 185, 186, 188, 189, 190}

def code191 (residue : Nat) : Nat := (codes191[residue]?).getD 0

def parts191 (residue : Nat) : Finset Nat :=
  TenFactorSmallPrimeEncoding.part (code191 residue)

def choice191 (residue : Nat) : Nat :=
  TenFactorSmallPrimeEncoding.choice (code191 residue)

theorem partition191_checked :
    (Finset.range 255) ⊆ (residues191).biUnion parts191 ∧
    (∀ residue ∈ residues191,
      parts191 residue ⊆ Finset.range 255 ∧
      (∀ index ∈ parts191 residue, values index % 191 = residue) ∧
      (2 < (parts191 residue).card →
        choice191 residue ∈ Finset.range 5148 ∧
        labels (choice191 residue) = (191 : Int) ∧
        parts191 residue = masks (choice191 residue))) := by
  decide +kernel

theorem prime191_captured (residue : Nat)
    (large :
      2 < ((Finset.range 255).filter
        (fun index => values index % 191 = residue)).card) :
    ∃ choice ∈ Finset.range 5148, labels choice = (191 : Int) ∧
      (Finset.range 255).filter (fun index => values index % 191 = residue) =
        masks choice := by
  apply FiniteResiduePartitions.residue_class_captured
    (Finset.range 255) values 191 residues191 parts191
    (Finset.range 5148) masks labels partition191_checked.1
    (fun r hr => (partition191_checked.2 r hr).1)
    (fun r hr => (partition191_checked.2 r hr).2.1) ?_ residue large
  intro r member big
  obtain ⟨allowed, label, exact_mask⟩ :=
    (partition191_checked.2 r member).2.2 big
  exact ⟨choice191 r, allowed, label, exact_mask⟩

#print axioms partition191_checked
#print axioms prime191_captured

private def codes193 : Array Nat := #[
  1406, 4246, 0, 0, 29968, 60595, 4351, 67794, 4258, 4097, 0, 4303, 27176, 0, 1397, 4240, 63752, 69123, 4134, 4288, 4320, 0, 28676, 1404, 0, 47378, 44093, 4283, 0, 1414, 1398, 4196,
  0, 4338, 4130, 64110, 4172, 0, 4158, 4195, 1413, 4143, 0, 68696, 0, 0, 0, 62863, 25134, 4331, 53690, 4107, 0, 0, 0, 4264, 49510, 4213, 4328, 4102, 45205, 4299, 4286, 4150,
  4139, 1400, 61854, 4212, 4151, 4291, 4301, 59856, 4300, 27923, 50839, 66760, 4294, 4144, 4312, 35398, 4319, 46147, 4311, 31565, 1410, 4214, 1401, 4305, 0, 34858, 65204, 0, 48754, 4290, 0, 4233,
  0, 0, 68985, 0, 4160, 66348, 4153, 31795, 68267, 0, 4277, 39716, 4343, 62410, 4332, 26161, 54307, 4190, 1403, 4183, 4274, 4164, 33607, 17430, 4244, 4171, 48463, 4281, 4162, 4280, 4342, 46364,
  4238, 4268, 4279, 4156, 23069, 65823, 4231, 4199, 4165, 63445, 4135, 0, 0, 0, 4236, 54584, 4202, 58287, 45326, 4129, 0, 4113, 60027, 0, 49225, 1399, 4324, 53117, 0, 4302, 65384, 4259,
  4208, 0, 4326, 41239, 1408, 0, 4154, 4123, 60819, 0, 1411, 62086, 0, 4191, 4159, 46869, 4220, 44426, 4111, 10776, 0, 1409, 4174, 4109, 4228, 32032, 34640, 1412, 1407, 4242, 1405, 37505,
  1402
]

def residues193 : Finset Nat := {0, 1, 4, 5, 6, 7, 8, 9, 11, 12, 14, 15, 16, 17, 18, 19, 20, 22, 23, 25, 26, 27, 29, 30, 31, 33, 34, 35, 36, 38, 39, 40, 41, 43, 47, 48, 49, 50, 51, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 89, 90, 92, 93, 95, 98, 100, 101, 102, 103, 104, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 142, 143, 144, 145, 146, 147, 149, 150, 152, 153, 154, 155, 157, 158, 159, 160, 162, 163, 164, 166, 167, 168, 170, 171, 173, 174, 175, 176, 177, 178, 179, 181, 182, 183, 184, 185, 186, 187, 188, 189, 190, 191, 192}

def code193 (residue : Nat) : Nat := (codes193[residue]?).getD 0

def parts193 (residue : Nat) : Finset Nat :=
  TenFactorSmallPrimeEncoding.part (code193 residue)

def choice193 (residue : Nat) : Nat :=
  TenFactorSmallPrimeEncoding.choice (code193 residue)

theorem partition193_checked :
    (Finset.range 255) ⊆ (residues193).biUnion parts193 ∧
    (∀ residue ∈ residues193,
      parts193 residue ⊆ Finset.range 255 ∧
      (∀ index ∈ parts193 residue, values index % 193 = residue) ∧
      (2 < (parts193 residue).card →
        choice193 residue ∈ Finset.range 5148 ∧
        labels (choice193 residue) = (193 : Int) ∧
        parts193 residue = masks (choice193 residue))) := by
  decide +kernel

theorem prime193_captured (residue : Nat)
    (large :
      2 < ((Finset.range 255).filter
        (fun index => values index % 193 = residue)).card) :
    ∃ choice ∈ Finset.range 5148, labels choice = (193 : Int) ∧
      (Finset.range 255).filter (fun index => values index % 193 = residue) =
        masks choice := by
  apply FiniteResiduePartitions.residue_class_captured
    (Finset.range 255) values 193 residues193 parts193
    (Finset.range 5148) masks labels partition193_checked.1
    (fun r hr => (partition193_checked.2 r hr).1)
    (fun r hr => (partition193_checked.2 r hr).2.1) ?_ residue large
  intro r member big
  obtain ⟨allowed, label, exact_mask⟩ :=
    (partition193_checked.2 r member).2.2 big
  exact ⟨choice193 r, allowed, label, exact_mask⟩

#print axioms partition193_checked
#print axioms prime193_captured

private def codes197 : Array Nat := #[
  0, 4152, 0, 0, 4196, 1428, 4134, 0, 4104, 1415, 4322, 0, 4300, 4127, 29186, 0, 34407, 4099, 4347, 4343, 0, 53423, 27396, 64576, 0, 44952, 50195, 0, 0, 0, 48133, 50740,
  1419, 4164, 0, 4316, 4166, 54970, 0, 1432, 0, 47132, 1420, 0, 4235, 1424, 4208, 4258, 4138, 1422, 0, 0, 52770, 1425, 4243, 4338, 4306, 4135, 0, 63238, 4304, 4105, 4207, 66837,
  4212, 51011, 4106, 4120, 1430, 4188, 4131, 0, 1433, 30279, 4210, 58443, 0, 59291, 4142, 4122, 4178, 4180, 4112, 41084, 4140, 0, 4170, 65103, 4128, 0, 0, 68877, 0, 4291, 1427, 4183,
  42591, 4219, 4118, 4250, 4351, 62226, 4315, 1429, 4159, 0, 41337, 0, 0, 4260, 58218, 4302, 0, 4272, 4108, 4244, 4312, 4310, 4254, 4274, 25367, 0, 57168, 4342, 64203, 1421, 0, 4263,
  4320, 1426, 4252, 4238, 55091, 4344, 43377, 4339, 40317, 4172, 39523, 0, 4267, 4174, 4206, 4111, 1431, 46650, 0, 0, 1418, 4270, 4126, 4340, 1417, 4103, 4222, 1434, 45092, 0, 1423, 0,
  21046, 4298, 4184, 0, 4296, 1435, 51250, 4136, 0, 0, 0, 42800, 11028, 0, 54376, 61320, 19499, 0, 4211, 4215, 4223, 68331, 0, 1437, 4259, 4168, 0, 4190, 1436, 4236, 0, 47744,
  1416, 4328, 38530, 38276, 52355
]

def residues197 : Finset Nat := {1, 4, 5, 6, 8, 9, 10, 12, 13, 14, 16, 17, 18, 19, 21, 22, 23, 25, 26, 30, 31, 32, 33, 35, 36, 37, 39, 41, 42, 44, 45, 46, 47, 48, 49, 52, 53, 54, 55, 56, 57, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 72, 73, 74, 75, 77, 78, 79, 80, 81, 82, 83, 84, 86, 87, 88, 91, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 106, 109, 110, 111, 113, 114, 115, 116, 117, 118, 119, 120, 122, 123, 124, 125, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 140, 141, 142, 143, 144, 145, 148, 149, 150, 151, 152, 153, 154, 155, 156, 158, 160, 161, 162, 164, 165, 166, 167, 171, 172, 174, 175, 176, 178, 179, 180, 181, 183, 184, 185, 187, 188, 189, 191, 192, 193, 194, 195, 196}

def code197 (residue : Nat) : Nat := (codes197[residue]?).getD 0

def parts197 (residue : Nat) : Finset Nat :=
  TenFactorSmallPrimeEncoding.part (code197 residue)

def choice197 (residue : Nat) : Nat :=
  TenFactorSmallPrimeEncoding.choice (code197 residue)

theorem partition197_checked :
    (Finset.range 255) ⊆ (residues197).biUnion parts197 ∧
    (∀ residue ∈ residues197,
      parts197 residue ⊆ Finset.range 255 ∧
      (∀ index ∈ parts197 residue, values index % 197 = residue) ∧
      (2 < (parts197 residue).card →
        choice197 residue ∈ Finset.range 5148 ∧
        labels (choice197 residue) = (197 : Int) ∧
        parts197 residue = masks (choice197 residue))) := by
  decide +kernel

theorem prime197_captured (residue : Nat)
    (large :
      2 < ((Finset.range 255).filter
        (fun index => values index % 197 = residue)).card) :
    ∃ choice ∈ Finset.range 5148, labels choice = (197 : Int) ∧
      (Finset.range 255).filter (fun index => values index % 197 = residue) =
        masks choice := by
  apply FiniteResiduePartitions.residue_class_captured
    (Finset.range 255) values 197 residues197 parts197
    (Finset.range 5148) masks labels partition197_checked.1
    (fun r hr => (partition197_checked.2 r hr).1)
    (fun r hr => (partition197_checked.2 r hr).2.1) ?_ residue large
  intro r member big
  obtain ⟨allowed, label, exact_mask⟩ :=
    (partition197_checked.2 r member).2.2 big
  exact ⟨choice197 r, allowed, label, exact_mask⟩

#print axioms partition197_checked
#print axioms prime197_captured

private def codes199 : Array Nat := #[
  0, 1462, 1463, 1461, 1444, 0, 1460, 0, 0, 1438, 0, 0, 0, 0, 1439, 0, 0, 1440, 0, 0, 0, 0, 1441, 0, 0, 0, 0, 0, 0, 0, 4101, 0,
  0, 0, 0, 0, 0, 0, 1459, 0, 0, 1450, 1447, 1458, 0, 1448, 0, 0, 1453, 0, 0, 0, 0, 0, 0, 0, 1445, 0, 0, 1442, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1456, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1455, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1457, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1443, 0, 0, 0, 0, 0, 0,
  0, 1449, 1452, 1451, 0, 0, 1446, 0, 0, 0, 0, 0, 0, 0, 1464, 0, 0, 0, 0, 0, 0, 0, 1454, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0
]

def residues199 : Finset Nat := {1, 2, 3, 4, 6, 9, 14, 17, 22, 30, 38, 41, 42, 43, 45, 48, 56, 59, 77, 98, 114, 153, 161, 162, 163, 166, 174, 182}

def code199 (residue : Nat) : Nat := (codes199[residue]?).getD 0

def parts199 (residue : Nat) : Finset Nat :=
  TenFactorSmallPrimeEncoding.part (code199 residue)

def choice199 (residue : Nat) : Nat :=
  TenFactorSmallPrimeEncoding.choice (code199 residue)

theorem partition199_checked :
    (Finset.range 255) ⊆ (residues199).biUnion parts199 ∧
    (∀ residue ∈ residues199,
      parts199 residue ⊆ Finset.range 255 ∧
      (∀ index ∈ parts199 residue, values index % 199 = residue) ∧
      (2 < (parts199 residue).card →
        choice199 residue ∈ Finset.range 5148 ∧
        labels (choice199 residue) = (199 : Int) ∧
        parts199 residue = masks (choice199 residue))) := by
  decide +kernel

theorem prime199_captured (residue : Nat)
    (large :
      2 < ((Finset.range 255).filter
        (fun index => values index % 199 = residue)).card) :
    ∃ choice ∈ Finset.range 5148, labels choice = (199 : Int) ∧
      (Finset.range 255).filter (fun index => values index % 199 = residue) =
        masks choice := by
  apply FiniteResiduePartitions.residue_class_captured
    (Finset.range 255) values 199 residues199 parts199
    (Finset.range 5148) masks labels partition199_checked.1
    (fun r hr => (partition199_checked.2 r hr).1)
    (fun r hr => (partition199_checked.2 r hr).2.1) ?_ residue large
  intro r member big
  obtain ⟨allowed, label, exact_mask⟩ :=
    (partition199_checked.2 r member).2.2 big
  exact ⟨choice199 r, allowed, label, exact_mask⟩

#print axioms partition199_checked
#print axioms prime199_captured

private def codes211 : Array Nat := #[
  0, 1508, 1509, 1507, 1483, 0, 1506, 0, 0, 1465, 1474, 0, 0, 0, 1466, 0, 1494, 1467, 0, 1477, 0, 0, 1468, 1479, 0, 0, 0, 0, 0, 0, 4101, 0,
  1475, 0, 0, 0, 0, 0, 0, 1497, 0, 0, 0, 1505, 1489, 1500, 1491, 1472, 0, 1486, 0, 0, 0, 0, 0, 0, 0, 1487, 0, 1469, 0, 0, 1501, 0,
  0, 1493, 0, 0, 0, 0, 0, 1482, 0, 0, 0, 1499, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1484, 0, 1476, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1480, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1504, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1481, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1502, 0, 0, 0, 0, 0, 0, 1503, 0, 1496, 0, 0, 0, 0, 1470, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1490, 1488, 0, 0, 0, 0, 0, 1492, 1498, 0, 0, 0, 1478, 0, 0, 1485, 0, 0, 0, 0, 0, 1471,
  0, 0, 0, 0, 1495, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1473, 0, 0, 0
]

def residues211 : Finset Nat := {1, 2, 3, 4, 6, 9, 10, 14, 16, 17, 19, 22, 23, 30, 32, 39, 43, 44, 45, 46, 47, 49, 57, 59, 62, 65, 71, 75, 86, 88, 103, 114, 129, 139, 146, 148, 153, 170, 171, 177, 178, 182, 185, 191, 196, 207}

def code211 (residue : Nat) : Nat := (codes211[residue]?).getD 0

def parts211 (residue : Nat) : Finset Nat :=
  TenFactorSmallPrimeEncoding.part (code211 residue)

def choice211 (residue : Nat) : Nat :=
  TenFactorSmallPrimeEncoding.choice (code211 residue)

theorem partition211_checked :
    (Finset.range 255) ⊆ (residues211).biUnion parts211 ∧
    (∀ residue ∈ residues211,
      parts211 residue ⊆ Finset.range 255 ∧
      (∀ index ∈ parts211 residue, values index % 211 = residue) ∧
      (2 < (parts211 residue).card →
        choice211 residue ∈ Finset.range 5148 ∧
        labels (choice211 residue) = (211 : Int) ∧
        parts211 residue = masks (choice211 residue))) := by
  decide +kernel

theorem prime211_captured (residue : Nat)
    (large :
      2 < ((Finset.range 255).filter
        (fun index => values index % 211 = residue)).card) :
    ∃ choice ∈ Finset.range 5148, labels choice = (211 : Int) ∧
      (Finset.range 255).filter (fun index => values index % 211 = residue) =
        masks choice := by
  apply FiniteResiduePartitions.residue_class_captured
    (Finset.range 255) values 211 residues211 parts211
    (Finset.range 5148) masks labels partition211_checked.1
    (fun r hr => (partition211_checked.2 r hr).1)
    (fun r hr => (partition211_checked.2 r hr).2.1) ?_ residue large
  intro r member big
  obtain ⟨allowed, label, exact_mask⟩ :=
    (partition211_checked.2 r member).2.2 big
  exact ⟨choice211 r, allowed, label, exact_mask⟩

#print axioms partition211_checked
#print axioms prime211_captured

private def codes223 : Array Nat := #[
  4181, 0, 0, 0, 4163, 0, 0, 0, 4130, 50177, 47681, 0, 4219, 45138, 56322, 4309, 4289, 4099, 4120, 48937, 1520, 4118, 60164, 54692, 33864, 0, 1521, 4303, 4182, 4172, 1510, 4251,
  4126, 33042, 52543, 1511, 0, 4186, 0, 1519, 4170, 24877, 4290, 0, 68294, 61791, 4144, 0, 0, 0, 0, 4286, 4241, 4295, 0, 0, 4143, 0, 49969, 39942, 24628, 23874, 4331, 4258,
  67714, 0, 4318, 4189, 4166, 4267, 1512, 4197, 59310, 55952, 0, 0, 0, 54283, 0, 4221, 48434, 4248, 0, 0, 43398, 0, 4312, 4243, 66710, 4196, 4239, 32300, 0, 61291, 0, 0,
  1513, 0, 4171, 62420, 65191, 0, 4234, 1514, 1515, 4232, 4154, 4188, 4257, 4328, 68879, 49562, 4200, 4339, 37146, 0, 4262, 55461, 64890, 18208, 63270, 4216, 0, 27412, 15903, 4279, 4277, 41491,
  4237, 0, 1517, 4245, 1523, 57715, 1516, 31758, 4207, 4138, 0, 4220, 0, 4301, 4202, 4304, 0, 4313, 1522, 0, 0, 0, 33336, 25643, 0, 67079, 4183, 4284, 0, 4132, 4281, 36874,
  4192, 4119, 53261, 57010, 68726, 4175, 0, 4307, 4329, 0, 4155, 0, 4164, 4169, 0, 0, 0, 57965, 4259, 19464, 4337, 38208, 0, 55736, 60030, 4121, 47221, 0, 4223, 4291, 65625, 4324,
  4199, 51996, 4278, 4268, 4147, 44816, 0, 51854, 4190, 1518, 4332, 44171, 4179, 4330, 0, 0, 0, 4150, 49250, 4231, 0, 26641, 69454, 67040, 0, 0, 0, 4287, 0, 0, 62889
]

def residues223 : Finset Nat := {0, 4, 8, 9, 10, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 37, 39, 40, 41, 42, 44, 45, 46, 51, 52, 53, 56, 58, 59, 60, 61, 62, 63, 64, 66, 67, 68, 69, 70, 71, 72, 73, 77, 79, 80, 81, 84, 86, 87, 88, 89, 90, 91, 93, 96, 98, 99, 100, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 116, 117, 118, 119, 120, 121, 123, 124, 125, 126, 127, 128, 130, 131, 132, 133, 134, 135, 136, 137, 139, 141, 142, 143, 145, 146, 150, 151, 153, 154, 155, 157, 158, 159, 160, 161, 162, 163, 164, 165, 167, 168, 170, 172, 173, 177, 178, 179, 180, 181, 183, 184, 185, 186, 188, 189, 190, 191, 192, 193, 194, 195, 196, 197, 199, 200, 201, 202, 203, 204, 205, 209, 210, 211, 213, 214, 215, 219, 222}

def code223 (residue : Nat) : Nat := (codes223[residue]?).getD 0

def parts223 (residue : Nat) : Finset Nat :=
  TenFactorSmallPrimeEncoding.part (code223 residue)

def choice223 (residue : Nat) : Nat :=
  TenFactorSmallPrimeEncoding.choice (code223 residue)

theorem partition223_checked :
    (Finset.range 255) ⊆ (residues223).biUnion parts223 ∧
    (∀ residue ∈ residues223,
      parts223 residue ⊆ Finset.range 255 ∧
      (∀ index ∈ parts223 residue, values index % 223 = residue) ∧
      (2 < (parts223 residue).card →
        choice223 residue ∈ Finset.range 5148 ∧
        labels (choice223 residue) = (223 : Int) ∧
        parts223 residue = masks (choice223 residue))) := by
  decide +kernel

theorem prime223_captured (residue : Nat)
    (large :
      2 < ((Finset.range 255).filter
        (fun index => values index % 223 = residue)).card) :
    ∃ choice ∈ Finset.range 5148, labels choice = (223 : Int) ∧
      (Finset.range 255).filter (fun index => values index % 223 = residue) =
        masks choice := by
  apply FiniteResiduePartitions.residue_class_captured
    (Finset.range 255) values 223 residues223 parts223
    (Finset.range 5148) masks labels partition223_checked.1
    (fun r hr => (partition223_checked.2 r hr).1)
    (fun r hr => (partition223_checked.2 r hr).2.1) ?_ residue large
  intro r member big
  obtain ⟨allowed, label, exact_mask⟩ :=
    (partition223_checked.2 r member).2.2 big
  exact ⟨choice223 r, allowed, label, exact_mask⟩

#print axioms partition223_checked
#print axioms prime223_captured

private def codes227 : Array Nat := #[
  47706, 0, 0, 57697, 0, 0, 0, 0, 1541, 4097, 1531, 0, 56120, 65046, 1524, 0, 47960, 4099, 0, 61986, 40820, 39800, 69380, 41075, 0, 0, 1528, 0, 0, 1526, 4101, 4105,
  0, 0, 0, 0, 51577, 50255, 38526, 40566, 0, 0, 0, 59435, 65300, 62797, 1545, 41586, 0, 0, 49537, 51275, 0, 63260, 0, 0, 0, 0, 0, 69126, 0, 61777, 0, 0,
  1539, 0, 0, 0, 44135, 0, 0, 51786, 0, 4137, 0, 0, 1543, 0, 44646, 0, 1544, 0, 4109, 0, 42095, 0, 62240, 1530, 0, 42860, 66066, 4113, 0, 0, 54080, 40055,
  0, 48980, 0, 0, 0, 4129, 0, 0, 0, 0, 1546, 0, 45920, 53826, 0, 46686, 0, 0, 56677, 0, 0, 0, 0, 0, 1537, 65555, 0, 1536, 48726, 1532, 0, 55355,
  43880, 60200, 54637, 48517, 0, 0, 1529, 1535, 64026, 60757, 0, 0, 53060, 0, 0, 1525, 0, 0, 59180, 0, 46175, 50000, 0, 66320, 0, 68615, 0, 0, 0, 0, 1540, 58717,
  0, 0, 0, 0, 1542, 0, 0, 0, 0, 1527, 58926, 54335, 0, 63006, 45666, 68360, 0, 1533, 0, 0, 64837, 49746, 1538, 46940, 0, 0, 4117, 1534, 0, 45155, 0, 50766,
  52295, 39546, 54846, 64280, 0, 55866, 0, 0, 61475, 0, 0, 68917, 0, 0, 0, 0, 59946, 0, 0, 4133, 0, 47195, 0, 63515, 38015, 0, 0, 0, 64535, 65857, 0, 0,
  0, 0, 0
]

def residues227 : Finset Nat := {0, 3, 8, 9, 10, 12, 13, 14, 16, 17, 19, 20, 21, 22, 23, 26, 29, 30, 31, 36, 37, 38, 39, 43, 44, 45, 46, 47, 50, 51, 53, 59, 61, 64, 68, 71, 73, 76, 78, 80, 82, 84, 86, 87, 89, 90, 91, 94, 95, 97, 101, 106, 108, 109, 111, 114, 120, 121, 123, 124, 125, 127, 128, 129, 130, 131, 134, 135, 136, 137, 140, 143, 146, 148, 149, 151, 153, 158, 159, 164, 169, 170, 171, 173, 174, 175, 177, 180, 181, 182, 183, 186, 187, 189, 191, 192, 193, 194, 195, 197, 200, 203, 208, 211, 213, 215, 216, 220, 221}

def code227 (residue : Nat) : Nat := (codes227[residue]?).getD 0

def parts227 (residue : Nat) : Finset Nat :=
  TenFactorSmallPrimeEncoding.part (code227 residue)

def choice227 (residue : Nat) : Nat :=
  TenFactorSmallPrimeEncoding.choice (code227 residue)

theorem partition227_checked :
    (Finset.range 255) ⊆ (residues227).biUnion parts227 ∧
    (∀ residue ∈ residues227,
      parts227 residue ⊆ Finset.range 255 ∧
      (∀ index ∈ parts227 residue, values index % 227 = residue) ∧
      (2 < (parts227 residue).card →
        choice227 residue ∈ Finset.range 5148 ∧
        labels (choice227 residue) = (227 : Int) ∧
        parts227 residue = masks (choice227 residue))) := by
  decide +kernel

theorem prime227_captured (residue : Nat)
    (large :
      2 < ((Finset.range 255).filter
        (fun index => values index % 227 = residue)).card) :
    ∃ choice ∈ Finset.range 5148, labels choice = (227 : Int) ∧
      (Finset.range 255).filter (fun index => values index % 227 = residue) =
        masks choice := by
  apply FiniteResiduePartitions.residue_class_captured
    (Finset.range 255) values 227 residues227 parts227
    (Finset.range 5148) masks labels partition227_checked.1
    (fun r hr => (partition227_checked.2 r hr).1)
    (fun r hr => (partition227_checked.2 r hr).2.1) ?_ residue large
  intro r member big
  obtain ⟨allowed, label, exact_mask⟩ :=
    (partition227_checked.2 r member).2.2 big
  exact ⟨choice227 r, allowed, label, exact_mask⟩

#print axioms partition227_checked
#print axioms prime227_captured

private def codes229 : Array Nat := #[
  0, 1563, 1575, 43670, 0, 45835, 4244, 0, 0, 43777, 0, 1574, 0, 48919, 1547, 0, 0, 41731, 0, 52003, 0, 0, 44036, 1568, 0, 0, 4211, 0, 0, 1549, 4101, 0,
  4204, 0, 50975, 0, 0, 0, 0, 4231, 67166, 4200, 1550, 4242, 4228, 0, 0, 1572, 1552, 0, 65367, 0, 0, 0, 63311, 0, 55087, 0, 0, 44550, 0, 0, 1570, 0,
  4207, 0, 0, 69222, 4239, 0, 4235, 1560, 0, 0, 1569, 48662, 55344, 0, 1561, 0, 0, 0, 1566, 1557, 0, 1553, 50204, 0, 0, 46606, 65110, 0, 4238, 1567, 54830, 4214,
  0, 0, 0, 47891, 0, 0, 0, 0, 64082, 0, 0, 46092, 64339, 4206, 0, 0, 49690, 66395, 4240, 59199, 4212, 50718, 0, 0, 68194, 4220, 54059, 1558, 0, 4222, 0, 1554,
  1562, 0, 52260, 0, 0, 0, 66138, 45578, 0, 59970, 0, 4218, 53802, 0, 0, 49947, 1559, 0, 0, 0, 0, 0, 0, 0, 0, 44807, 51746, 0, 0, 0, 1551, 60484,
  0, 59456, 4202, 0, 0, 67680, 0, 39031, 0, 0, 55858, 0, 0, 1548, 0, 4224, 0, 0, 0, 4216, 0, 4230, 4227, 0, 0, 1555, 58942, 63054, 69479, 4210, 61512, 0,
  0, 0, 0, 49176, 0, 68451, 1571, 0, 0, 0, 0, 66652, 0, 0, 1573, 56115, 0, 0, 48148, 0, 58428, 0, 0, 0, 51232, 0, 1556, 0, 56372, 0, 0, 58171,
  54316, 0, 1564, 1565, 57400
]

def residues229 : Finset Nat := {1, 2, 3, 5, 6, 9, 11, 13, 14, 17, 19, 22, 23, 26, 29, 30, 32, 34, 39, 40, 41, 42, 43, 44, 47, 48, 50, 54, 56, 59, 62, 64, 67, 68, 70, 71, 74, 75, 76, 78, 82, 83, 85, 86, 89, 90, 92, 93, 94, 95, 99, 104, 107, 108, 109, 112, 113, 114, 115, 116, 117, 120, 121, 122, 123, 125, 127, 128, 130, 134, 135, 137, 139, 140, 143, 144, 153, 154, 158, 159, 161, 162, 165, 167, 170, 173, 175, 179, 181, 182, 185, 186, 187, 188, 189, 190, 195, 197, 198, 203, 206, 207, 210, 212, 216, 218, 220, 223, 224, 226, 227, 228}

def code229 (residue : Nat) : Nat := (codes229[residue]?).getD 0

def parts229 (residue : Nat) : Finset Nat :=
  TenFactorSmallPrimeEncoding.part (code229 residue)

def choice229 (residue : Nat) : Nat :=
  TenFactorSmallPrimeEncoding.choice (code229 residue)

theorem partition229_checked :
    (Finset.range 255) ⊆ (residues229).biUnion parts229 ∧
    (∀ residue ∈ residues229,
      parts229 residue ⊆ Finset.range 255 ∧
      (∀ index ∈ parts229 residue, values index % 229 = residue) ∧
      (2 < (parts229 residue).card →
        choice229 residue ∈ Finset.range 5148 ∧
        labels (choice229 residue) = (229 : Int) ∧
        parts229 residue = masks (choice229 residue))) := by
  decide +kernel

theorem prime229_captured (residue : Nat)
    (large :
      2 < ((Finset.range 255).filter
        (fun index => values index % 229 = residue)).card) :
    ∃ choice ∈ Finset.range 5148, labels choice = (229 : Int) ∧
      (Finset.range 255).filter (fun index => values index % 229 = residue) =
        masks choice := by
  apply FiniteResiduePartitions.residue_class_captured
    (Finset.range 255) values 229 residues229 parts229
    (Finset.range 5148) masks labels partition229_checked.1
    (fun r hr => (partition229_checked.2 r hr).1)
    (fun r hr => (partition229_checked.2 r hr).2.1) ?_ residue large
  intro r member big
  obtain ⟨allowed, label, exact_mask⟩ :=
    (partition229_checked.2 r member).2.2 big
  exact ⟨choice229 r, allowed, label, exact_mask⟩

#print axioms partition229_checked
#print axioms prime229_captured

private def codes233 : Array Nat := #[
  0, 1603, 1604, 1602, 0, 0, 1601, 0, 0, 1576, 0, 0, 0, 0, 1577, 0, 0, 1578, 0, 0, 0, 0, 1579, 0, 0, 1583, 0, 0, 0, 0, 4101, 0,
  0, 0, 0, 0, 0, 0, 1605, 0, 0, 0, 0, 1599, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1580, 0, 0, 0, 0,
  1597, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1595, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1600, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1598, 0, 0, 0, 0, 1584, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1596, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1581, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 1582, 0, 0, 0, 0, 1594, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1585, 0,
  0, 0, 0, 1587, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1606, 0, 0, 1593, 0, 0, 0, 0, 1586, 0, 0, 1607, 0, 0, 0, 0,
  1592, 0, 0, 1588, 0, 0, 1589, 1591, 1590
]

def residues233 : Finset Nat := {1, 2, 3, 6, 9, 14, 17, 22, 25, 30, 38, 43, 59, 64, 80, 98, 114, 119, 135, 153, 169, 174, 190, 195, 208, 211, 216, 219, 224, 227, 230, 231, 232}

def code233 (residue : Nat) : Nat := (codes233[residue]?).getD 0

def parts233 (residue : Nat) : Finset Nat :=
  TenFactorSmallPrimeEncoding.part (code233 residue)

def choice233 (residue : Nat) : Nat :=
  TenFactorSmallPrimeEncoding.choice (code233 residue)

theorem partition233_checked :
    (Finset.range 255) ⊆ (residues233).biUnion parts233 ∧
    (∀ residue ∈ residues233,
      parts233 residue ⊆ Finset.range 255 ∧
      (∀ index ∈ parts233 residue, values index % 233 = residue) ∧
      (2 < (parts233 residue).card →
        choice233 residue ∈ Finset.range 5148 ∧
        labels (choice233 residue) = (233 : Int) ∧
        parts233 residue = masks (choice233 residue))) := by
  decide +kernel

theorem prime233_captured (residue : Nat)
    (large :
      2 < ((Finset.range 255).filter
        (fun index => values index % 233 = residue)).card) :
    ∃ choice ∈ Finset.range 5148, labels choice = (233 : Int) ∧
      (Finset.range 255).filter (fun index => values index % 233 = residue) =
        masks choice := by
  apply FiniteResiduePartitions.residue_class_captured
    (Finset.range 255) values 233 residues233 parts233
    (Finset.range 5148) masks labels partition233_checked.1
    (fun r hr => (partition233_checked.2 r hr).1)
    (fun r hr => (partition233_checked.2 r hr).2.1) ?_ residue large
  intro r member big
  obtain ⟨allowed, label, exact_mask⟩ :=
    (partition233_checked.2 r member).2.2 big
  exact ⟨choice233 r, allowed, label, exact_mask⟩

#print axioms partition233_checked
#print axioms prime233_captured

private def codes239 : Array Nat := #[
  0, 4231, 4230, 39044, 0, 4321, 4234, 0, 0, 37633, 1619, 4246, 4286, 4113, 4098, 34320, 0, 1608, 1620, 1610, 0, 0, 37380, 4290, 0, 0, 4145, 1615, 4173, 0, 19717, 4329,
  0, 4268, 0, 0, 35340, 23100, 0, 28200, 0, 0, 4289, 4236, 0, 4279, 0, 0, 4264, 4255, 65948, 4249, 69065, 4253, 0, 0, 4258, 4284, 40797, 1609, 0, 0, 49040, 63198,
  4250, 0, 24375, 0, 0, 4277, 0, 0, 26160, 1624, 25140, 0, 4272, 0, 4341, 41829, 0, 4109, 0, 57685, 0, 1614, 68807, 4241, 0, 68552, 0, 0, 0, 0, 4229, 1611,
  0, 1623, 0, 0, 4301, 4193, 0, 0, 64472, 0, 46756, 4317, 0, 4244, 22335, 54665, 4270, 0, 4238, 0, 0, 33555, 0, 66767, 64727, 0, 0, 1613, 35595, 0, 4242, 24630,
  0, 0, 0, 0, 1618, 0, 4201, 0, 27690, 0, 1617, 28710, 4245, 0, 0, 23355, 66258, 4117, 0, 4161, 0, 4265, 4291, 1625, 0, 36615, 0, 4225, 0, 4280, 0, 1612,
  4288, 52119, 4153, 36360, 4274, 0, 26670, 4345, 66512, 30240, 62687, 1628, 4163, 0, 1626, 0, 0, 0, 0, 1629, 0, 0, 0, 0, 4133, 4282, 69572, 0, 0, 0, 64218, 1630,
  0, 4254, 4257, 45097, 0, 29220, 43897, 51629, 4169, 0, 0, 0, 31770, 0, 0, 29730, 31260, 22590, 1627, 1622, 0, 67532, 62883, 1616, 4287, 0, 1621, 62134, 0, 0, 0, 4237,
  0, 34830, 33300, 0, 4267, 63707, 0, 0, 0, 0, 4185, 4248, 0, 32280, 26415
]

def residues239 : Finset Nat := {1, 2, 3, 5, 6, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 22, 23, 26, 27, 28, 30, 31, 33, 36, 37, 39, 42, 43, 45, 48, 49, 50, 51, 52, 53, 56, 57, 58, 59, 62, 63, 64, 66, 69, 72, 73, 74, 76, 78, 79, 81, 83, 85, 86, 87, 89, 94, 95, 97, 100, 101, 104, 106, 107, 109, 110, 111, 112, 114, 117, 119, 120, 123, 124, 126, 127, 132, 134, 136, 138, 139, 140, 143, 144, 145, 147, 149, 150, 151, 153, 155, 157, 159, 160, 161, 162, 163, 164, 166, 167, 168, 169, 170, 171, 172, 174, 179, 184, 185, 186, 190, 191, 193, 194, 195, 197, 198, 199, 200, 204, 207, 208, 209, 210, 211, 213, 214, 215, 216, 218, 219, 223, 225, 226, 228, 229, 234, 235, 237, 238}

def code239 (residue : Nat) : Nat := (codes239[residue]?).getD 0

def parts239 (residue : Nat) : Finset Nat :=
  TenFactorSmallPrimeEncoding.part (code239 residue)

def choice239 (residue : Nat) : Nat :=
  TenFactorSmallPrimeEncoding.choice (code239 residue)

theorem partition239_checked :
    (Finset.range 255) ⊆ (residues239).biUnion parts239 ∧
    (∀ residue ∈ residues239,
      parts239 residue ⊆ Finset.range 255 ∧
      (∀ index ∈ parts239 residue, values index % 239 = residue) ∧
      (2 < (parts239 residue).card →
        choice239 residue ∈ Finset.range 5148 ∧
        labels (choice239 residue) = (239 : Int) ∧
        parts239 residue = masks (choice239 residue))) := by
  decide +kernel

theorem prime239_captured (residue : Nat)
    (large :
      2 < ((Finset.range 255).filter
        (fun index => values index % 239 = residue)).card) :
    ∃ choice ∈ Finset.range 5148, labels choice = (239 : Int) ∧
      (Finset.range 255).filter (fun index => values index % 239 = residue) =
        masks choice := by
  apply FiniteResiduePartitions.residue_class_captured
    (Finset.range 255) values 239 residues239 parts239
    (Finset.range 5148) masks labels partition239_checked.1
    (fun r hr => (partition239_checked.2 r hr).1)
    (fun r hr => (partition239_checked.2 r hr).2.1) ?_ residue large
  intro r member big
  obtain ⟨allowed, label, exact_mask⟩ :=
    (partition239_checked.2 r member).2.2 big
  exact ⟨choice239 r, allowed, label, exact_mask⟩

#print axioms partition239_checked
#print axioms prime239_captured

private def codes241 : Array Nat := #[
  4234, 4255, 45472, 45726, 0, 4200, 4252, 1654, 0, 1631, 60219, 0, 0, 0, 1632, 0, 0, 1633, 0, 0, 0, 0, 46084, 0, 0, 0, 0, 0, 0, 4202, 4101, 0,
  1656, 0, 1645, 4243, 0, 0, 0, 1659, 66387, 0, 1637, 1636, 51224, 0, 65102, 1658, 0, 4223, 0, 4211, 0, 0, 0, 0, 1648, 57906, 4210, 46598, 54822, 0, 4224, 4219,
  59191, 0, 0, 4238, 0, 48654, 0, 0, 0, 1640, 4207, 0, 0, 60476, 0, 55079, 0, 0, 62532, 0, 40811, 0, 59448, 1634, 0, 0, 50196, 0, 0, 4212, 0, 0,
  0, 0, 0, 1644, 50710, 0, 1635, 61504, 4227, 68186, 0, 0, 1651, 0, 4244, 4216, 0, 4215, 4248, 4236, 0, 0, 1642, 1650, 0, 0, 0, 0, 1639, 4208, 0, 0,
  4231, 67672, 0, 0, 0, 0, 53794, 4226, 63303, 0, 49168, 0, 0, 0, 0, 57135, 0, 1646, 0, 0, 0, 1655, 0, 0, 4192, 46855, 0, 0, 0, 0, 1647, 0,
  0, 47112, 0, 51738, 0, 53280, 1652, 0, 0, 0, 66644, 0, 49939, 0, 0, 4228, 63560, 0, 1657, 55336, 0, 0, 4230, 49682, 0, 0, 1649, 4240, 68443, 66130, 4198, 1641,
  59962, 0, 0, 0, 0, 0, 0, 62018, 0, 0, 0, 56878, 1661, 0, 51995, 0, 50967, 0, 1653, 0, 52252, 0, 0, 55850, 68700, 48140, 4218, 0, 0, 1660, 0, 1638,
  0, 4199, 0, 56107, 57392, 48911, 4214, 67158, 0, 0, 1643, 0, 0, 0, 0, 54051, 0
]

def residues241 : Finset Nat := {0, 1, 2, 3, 5, 6, 7, 9, 10, 14, 17, 22, 29, 30, 32, 34, 35, 39, 40, 42, 43, 44, 46, 47, 49, 51, 56, 57, 58, 59, 60, 62, 63, 64, 67, 69, 73, 74, 77, 79, 82, 84, 86, 87, 90, 93, 99, 100, 102, 103, 104, 105, 108, 110, 111, 113, 114, 115, 118, 119, 124, 125, 128, 129, 134, 135, 136, 138, 143, 145, 149, 152, 153, 158, 161, 163, 165, 166, 170, 172, 175, 176, 178, 179, 182, 183, 186, 187, 188, 189, 190, 191, 192, 199, 203, 204, 206, 208, 210, 212, 215, 216, 217, 218, 221, 223, 225, 227, 228, 229, 230, 231, 234, 239}

def code241 (residue : Nat) : Nat := (codes241[residue]?).getD 0

def parts241 (residue : Nat) : Finset Nat :=
  TenFactorSmallPrimeEncoding.part (code241 residue)

def choice241 (residue : Nat) : Nat :=
  TenFactorSmallPrimeEncoding.choice (code241 residue)

theorem partition241_checked :
    (Finset.range 255) ⊆ (residues241).biUnion parts241 ∧
    (∀ residue ∈ residues241,
      parts241 residue ⊆ Finset.range 255 ∧
      (∀ index ∈ parts241 residue, values index % 241 = residue) ∧
      (2 < (parts241 residue).card →
        choice241 residue ∈ Finset.range 5148 ∧
        labels (choice241 residue) = (241 : Int) ∧
        parts241 residue = masks (choice241 residue))) := by
  decide +kernel

theorem prime241_captured (residue : Nat)
    (large :
      2 < ((Finset.range 255).filter
        (fun index => values index % 241 = residue)).card) :
    ∃ choice ∈ Finset.range 5148, labels choice = (241 : Int) ∧
      (Finset.range 255).filter (fun index => values index % 241 = residue) =
        masks choice := by
  apply FiniteResiduePartitions.residue_class_captured
    (Finset.range 255) values 241 residues241 parts241
    (Finset.range 5148) masks labels partition241_checked.1
    (fun r hr => (partition241_checked.2 r hr).1)
    (fun r hr => (partition241_checked.2 r hr).2.1) ?_ residue large
  intro r member big
  obtain ⟨allowed, label, exact_mask⟩ :=
    (partition241_checked.2 r member).2.2 big
  exact ⟨choice241 r, allowed, label, exact_mask⟩

#print axioms partition241_checked
#print axioms prime241_captured

def primes : Finset Nat := {157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241}

theorem captured (prime : Nat) (member : prime ∈ primes) (residue : Nat)
    (large :
      2 < ((Finset.range 255).filter
        (fun index => values index % prime = residue)).card) :
    ∃ choice ∈ Finset.range 5148, labels choice = (prime : Int) ∧
      (Finset.range 255).filter (fun index => values index % prime = residue) =
        masks choice := by
  simp only [primes, Finset.mem_insert, Finset.mem_singleton] at member
  rcases member with h157 | h163 | h167 | h173 | h179 | h181 | h191 | h193 | h197 | h199 | h211 | h223 | h227 | h229 | h233 | h239 | h241
  · subst prime
    exact prime157_captured residue large
  · subst prime
    exact prime163_captured residue large
  · subst prime
    exact prime167_captured residue large
  · subst prime
    exact prime173_captured residue large
  · subst prime
    exact prime179_captured residue large
  · subst prime
    exact prime181_captured residue large
  · subst prime
    exact prime191_captured residue large
  · subst prime
    exact prime193_captured residue large
  · subst prime
    exact prime197_captured residue large
  · subst prime
    exact prime199_captured residue large
  · subst prime
    exact prime211_captured residue large
  · subst prime
    exact prime223_captured residue large
  · subst prime
    exact prime227_captured residue large
  · subst prime
    exact prime229_captured residue large
  · subst prime
    exact prime233_captured residue large
  · subst prime
    exact prime239_captured residue large
  · subst prime
    exact prime241_captured residue large

#print axioms captured
end A154258.TenFactorSmallPrimeCapture002
