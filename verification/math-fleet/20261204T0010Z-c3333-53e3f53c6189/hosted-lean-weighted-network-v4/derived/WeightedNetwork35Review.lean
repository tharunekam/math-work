import SignedGateAssembly35Review

/-!
Concrete soundness of the exact cross-hole counter network. The 66 stored gates
and all 903 saved clauses are retained in order. Six level equations derive
conservation from the checked signed gate arithmetic; the desired global sum
identity is not a premise. No injectivity of a literal substitution is used.

This newly prepared source is UNCOMPILED. It does not prove auxiliary extension,
physical meanings of the 69 boundary variables, the other 20 counter networks,
the full strengthened CNF, a kernel refutation, or the complete A214294 target.
-/

open Std.Sat
open Packing35.SignedGateAssemblyReview

namespace Packing35.WeightedNetworkReview

def bitValue (assign : ℕ → Bool) (idx : ℕ) : ℕ :=
  CounterGatesReview.bit (literalValue assign (idx, true))

/-- Exact ledger gates at level 0, retaining input occurrence order. -/
def crossLevel0 : List (Gate ℕ) := [
  .full (1150, true) (1149, true) (1148, true) (9151, true) (9152, true),
  .full (9151, true) (1147, true) (1146, true) (9153, true) (9154, true),
  .full (9153, true) (1145, true) (1144, true) (9155, true) (9156, true),
  .full (9155, true) (1143, true) (1142, true) (9157, true) (9158, true),
  .full (9157, true) (1141, true) (1140, true) (9159, true) (9160, true),
  .full (9159, true) (1139, true) (1138, true) (9161, true) (9162, true),
  .full (9161, true) (1137, true) (1136, true) (9163, true) (9164, true),
  .full (9163, true) (1135, true) (1134, true) (9165, true) (9166, true),
  .full (9165, true) (1133, true) (1132, true) (9167, true) (9168, true),
  .full (9167, true) (1131, true) (1130, true) (9169, true) (9170, true),
  .full (9169, true) (1129, true) (1128, true) (9171, true) (9172, true),
  .full (9171, true) (1127, true) (1126, true) (9173, true) (9174, true),
  .full (9173, true) (1125, true) (1124, true) (9175, true) (9176, true),
  .full (9175, true) (1123, true) (1122, true) (9177, true) (9178, true),
  .full (9177, true) (1121, true) (1120, true) (9179, true) (9180, true),
  .full (9179, true) (1119, true) (1118, true) (9181, true) (9182, true),
  .full (9181, true) (1117, true) (1116, true) (9183, true) (9184, true),
  .full (9183, true) (1115, true) (1114, true) (9185, true) (9186, true),
  .full (9185, true) (1113, true) (1112, true) (9187, true) (9188, true),
  .full (9187, true) (1111, true) (1110, true) (9189, true) (9190, true),
  .full (9189, true) (1109, true) (1108, true) (9191, true) (9192, true),
  .full (9191, true) (1107, true) (1106, true) (9193, true) (9194, true),
  .full (9193, true) (1105, true) (1104, true) (9195, true) (9196, true),
  .full (9195, true) (1103, true) (1102, true) (9197, true) (9198, true),
  .full (9197, true) (1101, true) (1100, true) (9199, true) (9200, true),
  .full (9199, true) (1099, true) (1098, true) (9201, true) (9202, true),
  .full (9201, true) (1097, true) (1096, true) (9203, true) (9204, true),
  .full (9203, true) (1095, true) (1094, true) (9205, true) (9206, true),
  .full (9205, true) (1093, true) (1092, true) (9207, true) (9208, true),
  .full (9207, true) (1091, true) (1090, true) (9209, true) (9210, true),
  .full (9209, true) (1089, true) (1088, true) (9211, true) (9212, true),
  .full (9211, true) (1087, true) (1086, true) (9213, true) (9214, true),
  .full (9213, true) (1085, true) (1084, true) (9215, true) (9216, true),
  .full (9215, true) (1083, true) (1082, true) (9217, true) (9218, true)
]

/-- Exact ledger gates at level 1, retaining input occurrence order. -/
def crossLevel1 : List (Gate ℕ) := [
  .full (9218, true) (9216, true) (9214, true) (9219, true) (9220, true),
  .full (9219, true) (9212, true) (9210, true) (9221, true) (9222, true),
  .full (9221, true) (9208, true) (9206, true) (9223, true) (9224, true),
  .full (9223, true) (9204, true) (9202, true) (9225, true) (9226, true),
  .full (9225, true) (9200, true) (9198, true) (9227, true) (9228, true),
  .full (9227, true) (9196, true) (9194, true) (9229, true) (9230, true),
  .full (9229, true) (9192, true) (9190, true) (9231, true) (9232, true),
  .full (9231, true) (9188, true) (9186, true) (9233, true) (9234, true),
  .full (9233, true) (9184, true) (9182, true) (9235, true) (9236, true),
  .full (9235, true) (9180, true) (9178, true) (9237, true) (9238, true),
  .full (9237, true) (9176, true) (9174, true) (9239, true) (9240, true),
  .full (9239, true) (9172, true) (9170, true) (9241, true) (9242, true),
  .full (9241, true) (9168, true) (9166, true) (9243, true) (9244, true),
  .full (9243, true) (9164, true) (9162, true) (9245, true) (9246, true),
  .full (9245, true) (9160, true) (9158, true) (9247, true) (9248, true),
  .full (9247, true) (9156, true) (9154, true) (9249, true) (9250, true),
  .half (9152, true) (9249, true) (9251, true) (9252, true)
]

/-- Exact ledger gates at level 2, retaining input occurrence order. -/
def crossLevel2 : List (Gate ℕ) := [
  .full (9252, true) (9250, true) (9248, true) (9253, true) (9254, true),
  .full (9253, true) (9246, true) (9244, true) (9255, true) (9256, true),
  .full (9255, true) (9242, true) (9240, true) (9257, true) (9258, true),
  .full (9257, true) (9238, true) (9236, true) (9259, true) (9260, true),
  .full (9259, true) (9234, true) (9232, true) (9261, true) (9262, true),
  .full (9261, true) (9230, true) (9228, true) (9263, true) (9264, true),
  .full (9263, true) (9226, true) (9224, true) (9265, true) (9266, true),
  .full (9265, true) (9222, true) (9220, true) (9267, true) (9268, true)
]

/-- Exact ledger gates at level 3, retaining input occurrence order. -/
def crossLevel3 : List (Gate ℕ) := [
  .full (9268, true) (9266, true) (9264, true) (9269, true) (9270, true),
  .full (9269, true) (9262, true) (9260, true) (9271, true) (9272, true),
  .full (9271, true) (9258, true) (9256, true) (9273, true) (9274, true),
  .half (9254, true) (9273, true) (9275, true) (9276, true)
]

/-- Exact ledger gates at level 4, retaining input occurrence order. -/
def crossLevel4 : List (Gate ℕ) := [
  .full (9276, true) (9274, true) (9272, true) (9277, true) (9278, true),
  .half (9270, true) (9277, true) (9279, true) (9280, true)
]

/-- Exact ledger gates at level 5, retaining input occurrence order. -/
def crossLevel5 : List (Gate ℕ) := [
  .half (9278, true) (9280, true) (9281, true) (9282, true)
]

def crossGates : List (Gate ℕ) :=
  crossLevel0 ++ crossLevel1 ++ crossLevel2 ++ crossLevel3 ++ crossLevel4 ++ crossLevel5

/-- Exact occurrence frontier before level 0; no occurrences are dropped. -/
def crossInput0 (assign : ℕ → Bool) : ℕ :=
  bitValue assign 1082 +
    bitValue assign 1083 +
    bitValue assign 1084 +
    bitValue assign 1085 +
    bitValue assign 1086 +
    bitValue assign 1087 +
    bitValue assign 1088 +
    bitValue assign 1089 +
    bitValue assign 1090 +
    bitValue assign 1091 +
    bitValue assign 1092 +
    bitValue assign 1093 +
    bitValue assign 1094 +
    bitValue assign 1095 +
    bitValue assign 1096 +
    bitValue assign 1097 +
    bitValue assign 1098 +
    bitValue assign 1099 +
    bitValue assign 1100 +
    bitValue assign 1101 +
    bitValue assign 1102 +
    bitValue assign 1103 +
    bitValue assign 1104 +
    bitValue assign 1105 +
    bitValue assign 1106 +
    bitValue assign 1107 +
    bitValue assign 1108 +
    bitValue assign 1109 +
    bitValue assign 1110 +
    bitValue assign 1111 +
    bitValue assign 1112 +
    bitValue assign 1113 +
    bitValue assign 1114 +
    bitValue assign 1115 +
    bitValue assign 1116 +
    bitValue assign 1117 +
    bitValue assign 1118 +
    bitValue assign 1119 +
    bitValue assign 1120 +
    bitValue assign 1121 +
    bitValue assign 1122 +
    bitValue assign 1123 +
    bitValue assign 1124 +
    bitValue assign 1125 +
    bitValue assign 1126 +
    bitValue assign 1127 +
    bitValue assign 1128 +
    bitValue assign 1129 +
    bitValue assign 1130 +
    bitValue assign 1131 +
    bitValue assign 1132 +
    bitValue assign 1133 +
    bitValue assign 1134 +
    bitValue assign 1135 +
    bitValue assign 1136 +
    bitValue assign 1137 +
    bitValue assign 1138 +
    bitValue assign 1139 +
    bitValue assign 1140 +
    bitValue assign 1141 +
    bitValue assign 1142 +
    bitValue assign 1143 +
    bitValue assign 1144 +
    bitValue assign 1145 +
    bitValue assign 1146 +
    bitValue assign 1147 +
    bitValue assign 1148 +
    bitValue assign 1149 +
    bitValue assign 1150

/-- Exact occurrence frontier before level 1; no occurrences are dropped. -/
def crossInput1 (assign : ℕ → Bool) : ℕ :=
  bitValue assign 9152 +
    bitValue assign 9154 +
    bitValue assign 9156 +
    bitValue assign 9158 +
    bitValue assign 9160 +
    bitValue assign 9162 +
    bitValue assign 9164 +
    bitValue assign 9166 +
    bitValue assign 9168 +
    bitValue assign 9170 +
    bitValue assign 9172 +
    bitValue assign 9174 +
    bitValue assign 9176 +
    bitValue assign 9178 +
    bitValue assign 9180 +
    bitValue assign 9182 +
    bitValue assign 9184 +
    bitValue assign 9186 +
    bitValue assign 9188 +
    bitValue assign 9190 +
    bitValue assign 9192 +
    bitValue assign 9194 +
    bitValue assign 9196 +
    bitValue assign 9198 +
    bitValue assign 9200 +
    bitValue assign 9202 +
    bitValue assign 9204 +
    bitValue assign 9206 +
    bitValue assign 9208 +
    bitValue assign 9210 +
    bitValue assign 9212 +
    bitValue assign 9214 +
    bitValue assign 9216 +
    bitValue assign 9218

/-- Exact occurrence frontier before level 2; no occurrences are dropped. -/
def crossInput2 (assign : ℕ → Bool) : ℕ :=
  bitValue assign 9220 +
    bitValue assign 9222 +
    bitValue assign 9224 +
    bitValue assign 9226 +
    bitValue assign 9228 +
    bitValue assign 9230 +
    bitValue assign 9232 +
    bitValue assign 9234 +
    bitValue assign 9236 +
    bitValue assign 9238 +
    bitValue assign 9240 +
    bitValue assign 9242 +
    bitValue assign 9244 +
    bitValue assign 9246 +
    bitValue assign 9248 +
    bitValue assign 9250 +
    bitValue assign 9252

/-- Exact occurrence frontier before level 3; no occurrences are dropped. -/
def crossInput3 (assign : ℕ → Bool) : ℕ :=
  bitValue assign 9254 +
    bitValue assign 9256 +
    bitValue assign 9258 +
    bitValue assign 9260 +
    bitValue assign 9262 +
    bitValue assign 9264 +
    bitValue assign 9266 +
    bitValue assign 9268

/-- Exact occurrence frontier before level 4; no occurrences are dropped. -/
def crossInput4 (assign : ℕ → Bool) : ℕ :=
  bitValue assign 9270 +
    bitValue assign 9272 +
    bitValue assign 9274 +
    bitValue assign 9276

/-- Exact occurrence frontier before level 5; no occurrences are dropped. -/
def crossInput5 (assign : ℕ → Bool) : ℕ :=
  bitValue assign 9278 +
    bitValue assign 9280

/-- Exact occurrence frontier before level 6; no occurrences are dropped. -/
def crossInput6 (assign : ℕ → Bool) : ℕ :=
  bitValue assign 9282

def crossOutputValue (assign : ℕ → Bool) : ℕ :=
  bitValue assign 9217 +
    2 * bitValue assign 9251 +
    4 * bitValue assign 9267 +
    8 * bitValue assign 9275 +
    16 * bitValue assign 9279 +
    32 * bitValue assign 9281 +
    64 * bitValue assign 9282

theorem cross_level_0_conservation (assign : ℕ → Bool)
    (all : ∀ gate ∈ crossLevel0, gate.arithmetic assign) :
    crossInput0 assign = bitValue assign 9217 + 2 * crossInput1 assign := by
  have gate0 : bitValue assign 1150 + bitValue assign 1149 + bitValue assign 1148 = bitValue assign 9151 + 2 * bitValue assign 9152 := by
    exact all (.full (1150, true) (1149, true) (1148, true) (9151, true) (9152, true)) (by simp [crossLevel0])
  have gate1 : bitValue assign 9151 + bitValue assign 1147 + bitValue assign 1146 = bitValue assign 9153 + 2 * bitValue assign 9154 := by
    exact all (.full (9151, true) (1147, true) (1146, true) (9153, true) (9154, true)) (by simp [crossLevel0])
  have gate2 : bitValue assign 9153 + bitValue assign 1145 + bitValue assign 1144 = bitValue assign 9155 + 2 * bitValue assign 9156 := by
    exact all (.full (9153, true) (1145, true) (1144, true) (9155, true) (9156, true)) (by simp [crossLevel0])
  have gate3 : bitValue assign 9155 + bitValue assign 1143 + bitValue assign 1142 = bitValue assign 9157 + 2 * bitValue assign 9158 := by
    exact all (.full (9155, true) (1143, true) (1142, true) (9157, true) (9158, true)) (by simp [crossLevel0])
  have gate4 : bitValue assign 9157 + bitValue assign 1141 + bitValue assign 1140 = bitValue assign 9159 + 2 * bitValue assign 9160 := by
    exact all (.full (9157, true) (1141, true) (1140, true) (9159, true) (9160, true)) (by simp [crossLevel0])
  have gate5 : bitValue assign 9159 + bitValue assign 1139 + bitValue assign 1138 = bitValue assign 9161 + 2 * bitValue assign 9162 := by
    exact all (.full (9159, true) (1139, true) (1138, true) (9161, true) (9162, true)) (by simp [crossLevel0])
  have gate6 : bitValue assign 9161 + bitValue assign 1137 + bitValue assign 1136 = bitValue assign 9163 + 2 * bitValue assign 9164 := by
    exact all (.full (9161, true) (1137, true) (1136, true) (9163, true) (9164, true)) (by simp [crossLevel0])
  have gate7 : bitValue assign 9163 + bitValue assign 1135 + bitValue assign 1134 = bitValue assign 9165 + 2 * bitValue assign 9166 := by
    exact all (.full (9163, true) (1135, true) (1134, true) (9165, true) (9166, true)) (by simp [crossLevel0])
  have gate8 : bitValue assign 9165 + bitValue assign 1133 + bitValue assign 1132 = bitValue assign 9167 + 2 * bitValue assign 9168 := by
    exact all (.full (9165, true) (1133, true) (1132, true) (9167, true) (9168, true)) (by simp [crossLevel0])
  have gate9 : bitValue assign 9167 + bitValue assign 1131 + bitValue assign 1130 = bitValue assign 9169 + 2 * bitValue assign 9170 := by
    exact all (.full (9167, true) (1131, true) (1130, true) (9169, true) (9170, true)) (by simp [crossLevel0])
  have gate10 : bitValue assign 9169 + bitValue assign 1129 + bitValue assign 1128 = bitValue assign 9171 + 2 * bitValue assign 9172 := by
    exact all (.full (9169, true) (1129, true) (1128, true) (9171, true) (9172, true)) (by simp [crossLevel0])
  have gate11 : bitValue assign 9171 + bitValue assign 1127 + bitValue assign 1126 = bitValue assign 9173 + 2 * bitValue assign 9174 := by
    exact all (.full (9171, true) (1127, true) (1126, true) (9173, true) (9174, true)) (by simp [crossLevel0])
  have gate12 : bitValue assign 9173 + bitValue assign 1125 + bitValue assign 1124 = bitValue assign 9175 + 2 * bitValue assign 9176 := by
    exact all (.full (9173, true) (1125, true) (1124, true) (9175, true) (9176, true)) (by simp [crossLevel0])
  have gate13 : bitValue assign 9175 + bitValue assign 1123 + bitValue assign 1122 = bitValue assign 9177 + 2 * bitValue assign 9178 := by
    exact all (.full (9175, true) (1123, true) (1122, true) (9177, true) (9178, true)) (by simp [crossLevel0])
  have gate14 : bitValue assign 9177 + bitValue assign 1121 + bitValue assign 1120 = bitValue assign 9179 + 2 * bitValue assign 9180 := by
    exact all (.full (9177, true) (1121, true) (1120, true) (9179, true) (9180, true)) (by simp [crossLevel0])
  have gate15 : bitValue assign 9179 + bitValue assign 1119 + bitValue assign 1118 = bitValue assign 9181 + 2 * bitValue assign 9182 := by
    exact all (.full (9179, true) (1119, true) (1118, true) (9181, true) (9182, true)) (by simp [crossLevel0])
  have gate16 : bitValue assign 9181 + bitValue assign 1117 + bitValue assign 1116 = bitValue assign 9183 + 2 * bitValue assign 9184 := by
    exact all (.full (9181, true) (1117, true) (1116, true) (9183, true) (9184, true)) (by simp [crossLevel0])
  have gate17 : bitValue assign 9183 + bitValue assign 1115 + bitValue assign 1114 = bitValue assign 9185 + 2 * bitValue assign 9186 := by
    exact all (.full (9183, true) (1115, true) (1114, true) (9185, true) (9186, true)) (by simp [crossLevel0])
  have gate18 : bitValue assign 9185 + bitValue assign 1113 + bitValue assign 1112 = bitValue assign 9187 + 2 * bitValue assign 9188 := by
    exact all (.full (9185, true) (1113, true) (1112, true) (9187, true) (9188, true)) (by simp [crossLevel0])
  have gate19 : bitValue assign 9187 + bitValue assign 1111 + bitValue assign 1110 = bitValue assign 9189 + 2 * bitValue assign 9190 := by
    exact all (.full (9187, true) (1111, true) (1110, true) (9189, true) (9190, true)) (by simp [crossLevel0])
  have gate20 : bitValue assign 9189 + bitValue assign 1109 + bitValue assign 1108 = bitValue assign 9191 + 2 * bitValue assign 9192 := by
    exact all (.full (9189, true) (1109, true) (1108, true) (9191, true) (9192, true)) (by simp [crossLevel0])
  have gate21 : bitValue assign 9191 + bitValue assign 1107 + bitValue assign 1106 = bitValue assign 9193 + 2 * bitValue assign 9194 := by
    exact all (.full (9191, true) (1107, true) (1106, true) (9193, true) (9194, true)) (by simp [crossLevel0])
  have gate22 : bitValue assign 9193 + bitValue assign 1105 + bitValue assign 1104 = bitValue assign 9195 + 2 * bitValue assign 9196 := by
    exact all (.full (9193, true) (1105, true) (1104, true) (9195, true) (9196, true)) (by simp [crossLevel0])
  have gate23 : bitValue assign 9195 + bitValue assign 1103 + bitValue assign 1102 = bitValue assign 9197 + 2 * bitValue assign 9198 := by
    exact all (.full (9195, true) (1103, true) (1102, true) (9197, true) (9198, true)) (by simp [crossLevel0])
  have gate24 : bitValue assign 9197 + bitValue assign 1101 + bitValue assign 1100 = bitValue assign 9199 + 2 * bitValue assign 9200 := by
    exact all (.full (9197, true) (1101, true) (1100, true) (9199, true) (9200, true)) (by simp [crossLevel0])
  have gate25 : bitValue assign 9199 + bitValue assign 1099 + bitValue assign 1098 = bitValue assign 9201 + 2 * bitValue assign 9202 := by
    exact all (.full (9199, true) (1099, true) (1098, true) (9201, true) (9202, true)) (by simp [crossLevel0])
  have gate26 : bitValue assign 9201 + bitValue assign 1097 + bitValue assign 1096 = bitValue assign 9203 + 2 * bitValue assign 9204 := by
    exact all (.full (9201, true) (1097, true) (1096, true) (9203, true) (9204, true)) (by simp [crossLevel0])
  have gate27 : bitValue assign 9203 + bitValue assign 1095 + bitValue assign 1094 = bitValue assign 9205 + 2 * bitValue assign 9206 := by
    exact all (.full (9203, true) (1095, true) (1094, true) (9205, true) (9206, true)) (by simp [crossLevel0])
  have gate28 : bitValue assign 9205 + bitValue assign 1093 + bitValue assign 1092 = bitValue assign 9207 + 2 * bitValue assign 9208 := by
    exact all (.full (9205, true) (1093, true) (1092, true) (9207, true) (9208, true)) (by simp [crossLevel0])
  have gate29 : bitValue assign 9207 + bitValue assign 1091 + bitValue assign 1090 = bitValue assign 9209 + 2 * bitValue assign 9210 := by
    exact all (.full (9207, true) (1091, true) (1090, true) (9209, true) (9210, true)) (by simp [crossLevel0])
  have gate30 : bitValue assign 9209 + bitValue assign 1089 + bitValue assign 1088 = bitValue assign 9211 + 2 * bitValue assign 9212 := by
    exact all (.full (9209, true) (1089, true) (1088, true) (9211, true) (9212, true)) (by simp [crossLevel0])
  have gate31 : bitValue assign 9211 + bitValue assign 1087 + bitValue assign 1086 = bitValue assign 9213 + 2 * bitValue assign 9214 := by
    exact all (.full (9211, true) (1087, true) (1086, true) (9213, true) (9214, true)) (by simp [crossLevel0])
  have gate32 : bitValue assign 9213 + bitValue assign 1085 + bitValue assign 1084 = bitValue assign 9215 + 2 * bitValue assign 9216 := by
    exact all (.full (9213, true) (1085, true) (1084, true) (9215, true) (9216, true)) (by simp [crossLevel0])
  have gate33 : bitValue assign 9215 + bitValue assign 1083 + bitValue assign 1082 = bitValue assign 9217 + 2 * bitValue assign 9218 := by
    exact all (.full (9215, true) (1083, true) (1082, true) (9217, true) (9218, true)) (by simp [crossLevel0])
  simp only [crossInput0, crossInput1]
  omega

theorem cross_level_1_conservation (assign : ℕ → Bool)
    (all : ∀ gate ∈ crossLevel1, gate.arithmetic assign) :
    crossInput1 assign = bitValue assign 9251 + 2 * crossInput2 assign := by
  have gate0 : bitValue assign 9218 + bitValue assign 9216 + bitValue assign 9214 = bitValue assign 9219 + 2 * bitValue assign 9220 := by
    exact all (.full (9218, true) (9216, true) (9214, true) (9219, true) (9220, true)) (by simp [crossLevel1])
  have gate1 : bitValue assign 9219 + bitValue assign 9212 + bitValue assign 9210 = bitValue assign 9221 + 2 * bitValue assign 9222 := by
    exact all (.full (9219, true) (9212, true) (9210, true) (9221, true) (9222, true)) (by simp [crossLevel1])
  have gate2 : bitValue assign 9221 + bitValue assign 9208 + bitValue assign 9206 = bitValue assign 9223 + 2 * bitValue assign 9224 := by
    exact all (.full (9221, true) (9208, true) (9206, true) (9223, true) (9224, true)) (by simp [crossLevel1])
  have gate3 : bitValue assign 9223 + bitValue assign 9204 + bitValue assign 9202 = bitValue assign 9225 + 2 * bitValue assign 9226 := by
    exact all (.full (9223, true) (9204, true) (9202, true) (9225, true) (9226, true)) (by simp [crossLevel1])
  have gate4 : bitValue assign 9225 + bitValue assign 9200 + bitValue assign 9198 = bitValue assign 9227 + 2 * bitValue assign 9228 := by
    exact all (.full (9225, true) (9200, true) (9198, true) (9227, true) (9228, true)) (by simp [crossLevel1])
  have gate5 : bitValue assign 9227 + bitValue assign 9196 + bitValue assign 9194 = bitValue assign 9229 + 2 * bitValue assign 9230 := by
    exact all (.full (9227, true) (9196, true) (9194, true) (9229, true) (9230, true)) (by simp [crossLevel1])
  have gate6 : bitValue assign 9229 + bitValue assign 9192 + bitValue assign 9190 = bitValue assign 9231 + 2 * bitValue assign 9232 := by
    exact all (.full (9229, true) (9192, true) (9190, true) (9231, true) (9232, true)) (by simp [crossLevel1])
  have gate7 : bitValue assign 9231 + bitValue assign 9188 + bitValue assign 9186 = bitValue assign 9233 + 2 * bitValue assign 9234 := by
    exact all (.full (9231, true) (9188, true) (9186, true) (9233, true) (9234, true)) (by simp [crossLevel1])
  have gate8 : bitValue assign 9233 + bitValue assign 9184 + bitValue assign 9182 = bitValue assign 9235 + 2 * bitValue assign 9236 := by
    exact all (.full (9233, true) (9184, true) (9182, true) (9235, true) (9236, true)) (by simp [crossLevel1])
  have gate9 : bitValue assign 9235 + bitValue assign 9180 + bitValue assign 9178 = bitValue assign 9237 + 2 * bitValue assign 9238 := by
    exact all (.full (9235, true) (9180, true) (9178, true) (9237, true) (9238, true)) (by simp [crossLevel1])
  have gate10 : bitValue assign 9237 + bitValue assign 9176 + bitValue assign 9174 = bitValue assign 9239 + 2 * bitValue assign 9240 := by
    exact all (.full (9237, true) (9176, true) (9174, true) (9239, true) (9240, true)) (by simp [crossLevel1])
  have gate11 : bitValue assign 9239 + bitValue assign 9172 + bitValue assign 9170 = bitValue assign 9241 + 2 * bitValue assign 9242 := by
    exact all (.full (9239, true) (9172, true) (9170, true) (9241, true) (9242, true)) (by simp [crossLevel1])
  have gate12 : bitValue assign 9241 + bitValue assign 9168 + bitValue assign 9166 = bitValue assign 9243 + 2 * bitValue assign 9244 := by
    exact all (.full (9241, true) (9168, true) (9166, true) (9243, true) (9244, true)) (by simp [crossLevel1])
  have gate13 : bitValue assign 9243 + bitValue assign 9164 + bitValue assign 9162 = bitValue assign 9245 + 2 * bitValue assign 9246 := by
    exact all (.full (9243, true) (9164, true) (9162, true) (9245, true) (9246, true)) (by simp [crossLevel1])
  have gate14 : bitValue assign 9245 + bitValue assign 9160 + bitValue assign 9158 = bitValue assign 9247 + 2 * bitValue assign 9248 := by
    exact all (.full (9245, true) (9160, true) (9158, true) (9247, true) (9248, true)) (by simp [crossLevel1])
  have gate15 : bitValue assign 9247 + bitValue assign 9156 + bitValue assign 9154 = bitValue assign 9249 + 2 * bitValue assign 9250 := by
    exact all (.full (9247, true) (9156, true) (9154, true) (9249, true) (9250, true)) (by simp [crossLevel1])
  have gate16 : bitValue assign 9152 + bitValue assign 9249 = bitValue assign 9251 + 2 * bitValue assign 9252 := by
    exact all (.half (9152, true) (9249, true) (9251, true) (9252, true)) (by simp [crossLevel1])
  simp only [crossInput1, crossInput2]
  omega

theorem cross_level_2_conservation (assign : ℕ → Bool)
    (all : ∀ gate ∈ crossLevel2, gate.arithmetic assign) :
    crossInput2 assign = bitValue assign 9267 + 2 * crossInput3 assign := by
  have gate0 : bitValue assign 9252 + bitValue assign 9250 + bitValue assign 9248 = bitValue assign 9253 + 2 * bitValue assign 9254 := by
    exact all (.full (9252, true) (9250, true) (9248, true) (9253, true) (9254, true)) (by simp [crossLevel2])
  have gate1 : bitValue assign 9253 + bitValue assign 9246 + bitValue assign 9244 = bitValue assign 9255 + 2 * bitValue assign 9256 := by
    exact all (.full (9253, true) (9246, true) (9244, true) (9255, true) (9256, true)) (by simp [crossLevel2])
  have gate2 : bitValue assign 9255 + bitValue assign 9242 + bitValue assign 9240 = bitValue assign 9257 + 2 * bitValue assign 9258 := by
    exact all (.full (9255, true) (9242, true) (9240, true) (9257, true) (9258, true)) (by simp [crossLevel2])
  have gate3 : bitValue assign 9257 + bitValue assign 9238 + bitValue assign 9236 = bitValue assign 9259 + 2 * bitValue assign 9260 := by
    exact all (.full (9257, true) (9238, true) (9236, true) (9259, true) (9260, true)) (by simp [crossLevel2])
  have gate4 : bitValue assign 9259 + bitValue assign 9234 + bitValue assign 9232 = bitValue assign 9261 + 2 * bitValue assign 9262 := by
    exact all (.full (9259, true) (9234, true) (9232, true) (9261, true) (9262, true)) (by simp [crossLevel2])
  have gate5 : bitValue assign 9261 + bitValue assign 9230 + bitValue assign 9228 = bitValue assign 9263 + 2 * bitValue assign 9264 := by
    exact all (.full (9261, true) (9230, true) (9228, true) (9263, true) (9264, true)) (by simp [crossLevel2])
  have gate6 : bitValue assign 9263 + bitValue assign 9226 + bitValue assign 9224 = bitValue assign 9265 + 2 * bitValue assign 9266 := by
    exact all (.full (9263, true) (9226, true) (9224, true) (9265, true) (9266, true)) (by simp [crossLevel2])
  have gate7 : bitValue assign 9265 + bitValue assign 9222 + bitValue assign 9220 = bitValue assign 9267 + 2 * bitValue assign 9268 := by
    exact all (.full (9265, true) (9222, true) (9220, true) (9267, true) (9268, true)) (by simp [crossLevel2])
  simp only [crossInput2, crossInput3]
  omega

theorem cross_level_3_conservation (assign : ℕ → Bool)
    (all : ∀ gate ∈ crossLevel3, gate.arithmetic assign) :
    crossInput3 assign = bitValue assign 9275 + 2 * crossInput4 assign := by
  have gate0 : bitValue assign 9268 + bitValue assign 9266 + bitValue assign 9264 = bitValue assign 9269 + 2 * bitValue assign 9270 := by
    exact all (.full (9268, true) (9266, true) (9264, true) (9269, true) (9270, true)) (by simp [crossLevel3])
  have gate1 : bitValue assign 9269 + bitValue assign 9262 + bitValue assign 9260 = bitValue assign 9271 + 2 * bitValue assign 9272 := by
    exact all (.full (9269, true) (9262, true) (9260, true) (9271, true) (9272, true)) (by simp [crossLevel3])
  have gate2 : bitValue assign 9271 + bitValue assign 9258 + bitValue assign 9256 = bitValue assign 9273 + 2 * bitValue assign 9274 := by
    exact all (.full (9271, true) (9258, true) (9256, true) (9273, true) (9274, true)) (by simp [crossLevel3])
  have gate3 : bitValue assign 9254 + bitValue assign 9273 = bitValue assign 9275 + 2 * bitValue assign 9276 := by
    exact all (.half (9254, true) (9273, true) (9275, true) (9276, true)) (by simp [crossLevel3])
  simp only [crossInput3, crossInput4]
  omega

theorem cross_level_4_conservation (assign : ℕ → Bool)
    (all : ∀ gate ∈ crossLevel4, gate.arithmetic assign) :
    crossInput4 assign = bitValue assign 9279 + 2 * crossInput5 assign := by
  have gate0 : bitValue assign 9276 + bitValue assign 9274 + bitValue assign 9272 = bitValue assign 9277 + 2 * bitValue assign 9278 := by
    exact all (.full (9276, true) (9274, true) (9272, true) (9277, true) (9278, true)) (by simp [crossLevel4])
  have gate1 : bitValue assign 9270 + bitValue assign 9277 = bitValue assign 9279 + 2 * bitValue assign 9280 := by
    exact all (.half (9270, true) (9277, true) (9279, true) (9280, true)) (by simp [crossLevel4])
  simp only [crossInput4, crossInput5]
  omega

theorem cross_level_5_conservation (assign : ℕ → Bool)
    (all : ∀ gate ∈ crossLevel5, gate.arithmetic assign) :
    crossInput5 assign = bitValue assign 9281 + 2 * crossInput6 assign := by
  have gate0 : bitValue assign 9278 + bitValue assign 9280 = bitValue assign 9281 + 2 * bitValue assign 9282 := by
    exact all (.half (9278, true) (9280, true) (9281, true) (9282, true)) (by simp [crossLevel5])
  simp only [crossInput5, crossInput6]
  omega

/-- Concrete weighted composition of all 66 gate relations. -/
theorem cross_gates_conservation (assign : ℕ → Bool)
    (satisfied : (assemble crossGates).eval assign = true) :
    crossInput0 assign = crossOutputValue assign := by
  have all := assemble_arithmetic assign crossGates satisfied
  have level0 := cross_level_0_conservation assign (by
    intro gate member
    exact all gate (by simp [crossGates, member]))
  have level1 := cross_level_1_conservation assign (by
    intro gate member
    exact all gate (by simp [crossGates, member]))
  have level2 := cross_level_2_conservation assign (by
    intro gate member
    exact all gate (by simp [crossGates, member]))
  have level3 := cross_level_3_conservation assign (by
    intro gate member
    exact all gate (by simp [crossGates, member]))
  have level4 := cross_level_4_conservation assign (by
    intro gate member
    exact all gate (by simp [crossGates, member]))
  have level5 := cross_level_5_conservation assign (by
    intro gate member
    exact all gate (by simp [crossGates, member]))
  rw [level0, level1, level2, level3, level4, level5]
  simp only [crossInput6, crossOutputValue]
  omega

/-- Exact one-based base-CNF rows 61390 through 61396, target 3. -/
def crossUnits : CNF ℕ :=
  ⟨#[
    [(9217, true)],
    [(9251, true)],
    [(9267, false)],
    [(9275, false)],
    [(9279, false)],
    [(9281, false)],
    [(9282, false)]
  ]⟩

/-- Exact one-based base-CNF rows 60494 through 61396, without simplification. -/
def crossFormula : CNF ℕ :=
  ⟨#[
    [(1150, true), (1149, true), (1148, true), (9151, false)],
    [(1150, true), (1149, true), (1148, false), (9151, true)],
    [(1150, true), (1149, false), (1148, true), (9151, true)],
    [(1150, true), (1149, false), (1148, false), (9151, false)],
    [(1150, false), (1149, true), (1148, true), (9151, true)],
    [(1150, false), (1149, true), (1148, false), (9151, false)],
    [(1150, false), (1149, false), (1148, true), (9151, false)],
    [(1150, false), (1149, false), (1148, false), (9151, true)],
    [(1150, false), (1149, false), (9152, true)],
    [(1150, false), (1148, false), (9152, true)],
    [(1149, false), (1148, false), (9152, true)],
    [(1150, true), (1149, true), (9152, false)],
    [(1150, true), (1148, true), (9152, false)],
    [(1149, true), (1148, true), (9152, false)],
    [(9151, true), (1147, true), (1146, true), (9153, false)],
    [(9151, true), (1147, true), (1146, false), (9153, true)],
    [(9151, true), (1147, false), (1146, true), (9153, true)],
    [(9151, true), (1147, false), (1146, false), (9153, false)],
    [(9151, false), (1147, true), (1146, true), (9153, true)],
    [(9151, false), (1147, true), (1146, false), (9153, false)],
    [(9151, false), (1147, false), (1146, true), (9153, false)],
    [(9151, false), (1147, false), (1146, false), (9153, true)],
    [(9151, false), (1147, false), (9154, true)],
    [(9151, false), (1146, false), (9154, true)],
    [(1147, false), (1146, false), (9154, true)],
    [(9151, true), (1147, true), (9154, false)],
    [(9151, true), (1146, true), (9154, false)],
    [(1147, true), (1146, true), (9154, false)],
    [(9153, true), (1145, true), (1144, true), (9155, false)],
    [(9153, true), (1145, true), (1144, false), (9155, true)],
    [(9153, true), (1145, false), (1144, true), (9155, true)],
    [(9153, true), (1145, false), (1144, false), (9155, false)],
    [(9153, false), (1145, true), (1144, true), (9155, true)],
    [(9153, false), (1145, true), (1144, false), (9155, false)],
    [(9153, false), (1145, false), (1144, true), (9155, false)],
    [(9153, false), (1145, false), (1144, false), (9155, true)],
    [(9153, false), (1145, false), (9156, true)],
    [(9153, false), (1144, false), (9156, true)],
    [(1145, false), (1144, false), (9156, true)],
    [(9153, true), (1145, true), (9156, false)],
    [(9153, true), (1144, true), (9156, false)],
    [(1145, true), (1144, true), (9156, false)],
    [(9155, true), (1143, true), (1142, true), (9157, false)],
    [(9155, true), (1143, true), (1142, false), (9157, true)],
    [(9155, true), (1143, false), (1142, true), (9157, true)],
    [(9155, true), (1143, false), (1142, false), (9157, false)],
    [(9155, false), (1143, true), (1142, true), (9157, true)],
    [(9155, false), (1143, true), (1142, false), (9157, false)],
    [(9155, false), (1143, false), (1142, true), (9157, false)],
    [(9155, false), (1143, false), (1142, false), (9157, true)],
    [(9155, false), (1143, false), (9158, true)],
    [(9155, false), (1142, false), (9158, true)],
    [(1143, false), (1142, false), (9158, true)],
    [(9155, true), (1143, true), (9158, false)],
    [(9155, true), (1142, true), (9158, false)],
    [(1143, true), (1142, true), (9158, false)],
    [(9157, true), (1141, true), (1140, true), (9159, false)],
    [(9157, true), (1141, true), (1140, false), (9159, true)],
    [(9157, true), (1141, false), (1140, true), (9159, true)],
    [(9157, true), (1141, false), (1140, false), (9159, false)],
    [(9157, false), (1141, true), (1140, true), (9159, true)],
    [(9157, false), (1141, true), (1140, false), (9159, false)],
    [(9157, false), (1141, false), (1140, true), (9159, false)],
    [(9157, false), (1141, false), (1140, false), (9159, true)],
    [(9157, false), (1141, false), (9160, true)],
    [(9157, false), (1140, false), (9160, true)],
    [(1141, false), (1140, false), (9160, true)],
    [(9157, true), (1141, true), (9160, false)],
    [(9157, true), (1140, true), (9160, false)],
    [(1141, true), (1140, true), (9160, false)],
    [(9159, true), (1139, true), (1138, true), (9161, false)],
    [(9159, true), (1139, true), (1138, false), (9161, true)],
    [(9159, true), (1139, false), (1138, true), (9161, true)],
    [(9159, true), (1139, false), (1138, false), (9161, false)],
    [(9159, false), (1139, true), (1138, true), (9161, true)],
    [(9159, false), (1139, true), (1138, false), (9161, false)],
    [(9159, false), (1139, false), (1138, true), (9161, false)],
    [(9159, false), (1139, false), (1138, false), (9161, true)],
    [(9159, false), (1139, false), (9162, true)],
    [(9159, false), (1138, false), (9162, true)],
    [(1139, false), (1138, false), (9162, true)],
    [(9159, true), (1139, true), (9162, false)],
    [(9159, true), (1138, true), (9162, false)],
    [(1139, true), (1138, true), (9162, false)],
    [(9161, true), (1137, true), (1136, true), (9163, false)],
    [(9161, true), (1137, true), (1136, false), (9163, true)],
    [(9161, true), (1137, false), (1136, true), (9163, true)],
    [(9161, true), (1137, false), (1136, false), (9163, false)],
    [(9161, false), (1137, true), (1136, true), (9163, true)],
    [(9161, false), (1137, true), (1136, false), (9163, false)],
    [(9161, false), (1137, false), (1136, true), (9163, false)],
    [(9161, false), (1137, false), (1136, false), (9163, true)],
    [(9161, false), (1137, false), (9164, true)],
    [(9161, false), (1136, false), (9164, true)],
    [(1137, false), (1136, false), (9164, true)],
    [(9161, true), (1137, true), (9164, false)],
    [(9161, true), (1136, true), (9164, false)],
    [(1137, true), (1136, true), (9164, false)],
    [(9163, true), (1135, true), (1134, true), (9165, false)],
    [(9163, true), (1135, true), (1134, false), (9165, true)],
    [(9163, true), (1135, false), (1134, true), (9165, true)],
    [(9163, true), (1135, false), (1134, false), (9165, false)],
    [(9163, false), (1135, true), (1134, true), (9165, true)],
    [(9163, false), (1135, true), (1134, false), (9165, false)],
    [(9163, false), (1135, false), (1134, true), (9165, false)],
    [(9163, false), (1135, false), (1134, false), (9165, true)],
    [(9163, false), (1135, false), (9166, true)],
    [(9163, false), (1134, false), (9166, true)],
    [(1135, false), (1134, false), (9166, true)],
    [(9163, true), (1135, true), (9166, false)],
    [(9163, true), (1134, true), (9166, false)],
    [(1135, true), (1134, true), (9166, false)],
    [(9165, true), (1133, true), (1132, true), (9167, false)],
    [(9165, true), (1133, true), (1132, false), (9167, true)],
    [(9165, true), (1133, false), (1132, true), (9167, true)],
    [(9165, true), (1133, false), (1132, false), (9167, false)],
    [(9165, false), (1133, true), (1132, true), (9167, true)],
    [(9165, false), (1133, true), (1132, false), (9167, false)],
    [(9165, false), (1133, false), (1132, true), (9167, false)],
    [(9165, false), (1133, false), (1132, false), (9167, true)],
    [(9165, false), (1133, false), (9168, true)],
    [(9165, false), (1132, false), (9168, true)],
    [(1133, false), (1132, false), (9168, true)],
    [(9165, true), (1133, true), (9168, false)],
    [(9165, true), (1132, true), (9168, false)],
    [(1133, true), (1132, true), (9168, false)],
    [(9167, true), (1131, true), (1130, true), (9169, false)],
    [(9167, true), (1131, true), (1130, false), (9169, true)],
    [(9167, true), (1131, false), (1130, true), (9169, true)],
    [(9167, true), (1131, false), (1130, false), (9169, false)],
    [(9167, false), (1131, true), (1130, true), (9169, true)],
    [(9167, false), (1131, true), (1130, false), (9169, false)],
    [(9167, false), (1131, false), (1130, true), (9169, false)],
    [(9167, false), (1131, false), (1130, false), (9169, true)],
    [(9167, false), (1131, false), (9170, true)],
    [(9167, false), (1130, false), (9170, true)],
    [(1131, false), (1130, false), (9170, true)],
    [(9167, true), (1131, true), (9170, false)],
    [(9167, true), (1130, true), (9170, false)],
    [(1131, true), (1130, true), (9170, false)],
    [(9169, true), (1129, true), (1128, true), (9171, false)],
    [(9169, true), (1129, true), (1128, false), (9171, true)],
    [(9169, true), (1129, false), (1128, true), (9171, true)],
    [(9169, true), (1129, false), (1128, false), (9171, false)],
    [(9169, false), (1129, true), (1128, true), (9171, true)],
    [(9169, false), (1129, true), (1128, false), (9171, false)],
    [(9169, false), (1129, false), (1128, true), (9171, false)],
    [(9169, false), (1129, false), (1128, false), (9171, true)],
    [(9169, false), (1129, false), (9172, true)],
    [(9169, false), (1128, false), (9172, true)],
    [(1129, false), (1128, false), (9172, true)],
    [(9169, true), (1129, true), (9172, false)],
    [(9169, true), (1128, true), (9172, false)],
    [(1129, true), (1128, true), (9172, false)],
    [(9171, true), (1127, true), (1126, true), (9173, false)],
    [(9171, true), (1127, true), (1126, false), (9173, true)],
    [(9171, true), (1127, false), (1126, true), (9173, true)],
    [(9171, true), (1127, false), (1126, false), (9173, false)],
    [(9171, false), (1127, true), (1126, true), (9173, true)],
    [(9171, false), (1127, true), (1126, false), (9173, false)],
    [(9171, false), (1127, false), (1126, true), (9173, false)],
    [(9171, false), (1127, false), (1126, false), (9173, true)],
    [(9171, false), (1127, false), (9174, true)],
    [(9171, false), (1126, false), (9174, true)],
    [(1127, false), (1126, false), (9174, true)],
    [(9171, true), (1127, true), (9174, false)],
    [(9171, true), (1126, true), (9174, false)],
    [(1127, true), (1126, true), (9174, false)],
    [(9173, true), (1125, true), (1124, true), (9175, false)],
    [(9173, true), (1125, true), (1124, false), (9175, true)],
    [(9173, true), (1125, false), (1124, true), (9175, true)],
    [(9173, true), (1125, false), (1124, false), (9175, false)],
    [(9173, false), (1125, true), (1124, true), (9175, true)],
    [(9173, false), (1125, true), (1124, false), (9175, false)],
    [(9173, false), (1125, false), (1124, true), (9175, false)],
    [(9173, false), (1125, false), (1124, false), (9175, true)],
    [(9173, false), (1125, false), (9176, true)],
    [(9173, false), (1124, false), (9176, true)],
    [(1125, false), (1124, false), (9176, true)],
    [(9173, true), (1125, true), (9176, false)],
    [(9173, true), (1124, true), (9176, false)],
    [(1125, true), (1124, true), (9176, false)],
    [(9175, true), (1123, true), (1122, true), (9177, false)],
    [(9175, true), (1123, true), (1122, false), (9177, true)],
    [(9175, true), (1123, false), (1122, true), (9177, true)],
    [(9175, true), (1123, false), (1122, false), (9177, false)],
    [(9175, false), (1123, true), (1122, true), (9177, true)],
    [(9175, false), (1123, true), (1122, false), (9177, false)],
    [(9175, false), (1123, false), (1122, true), (9177, false)],
    [(9175, false), (1123, false), (1122, false), (9177, true)],
    [(9175, false), (1123, false), (9178, true)],
    [(9175, false), (1122, false), (9178, true)],
    [(1123, false), (1122, false), (9178, true)],
    [(9175, true), (1123, true), (9178, false)],
    [(9175, true), (1122, true), (9178, false)],
    [(1123, true), (1122, true), (9178, false)],
    [(9177, true), (1121, true), (1120, true), (9179, false)],
    [(9177, true), (1121, true), (1120, false), (9179, true)],
    [(9177, true), (1121, false), (1120, true), (9179, true)],
    [(9177, true), (1121, false), (1120, false), (9179, false)],
    [(9177, false), (1121, true), (1120, true), (9179, true)],
    [(9177, false), (1121, true), (1120, false), (9179, false)],
    [(9177, false), (1121, false), (1120, true), (9179, false)],
    [(9177, false), (1121, false), (1120, false), (9179, true)],
    [(9177, false), (1121, false), (9180, true)],
    [(9177, false), (1120, false), (9180, true)],
    [(1121, false), (1120, false), (9180, true)],
    [(9177, true), (1121, true), (9180, false)],
    [(9177, true), (1120, true), (9180, false)],
    [(1121, true), (1120, true), (9180, false)],
    [(9179, true), (1119, true), (1118, true), (9181, false)],
    [(9179, true), (1119, true), (1118, false), (9181, true)],
    [(9179, true), (1119, false), (1118, true), (9181, true)],
    [(9179, true), (1119, false), (1118, false), (9181, false)],
    [(9179, false), (1119, true), (1118, true), (9181, true)],
    [(9179, false), (1119, true), (1118, false), (9181, false)],
    [(9179, false), (1119, false), (1118, true), (9181, false)],
    [(9179, false), (1119, false), (1118, false), (9181, true)],
    [(9179, false), (1119, false), (9182, true)],
    [(9179, false), (1118, false), (9182, true)],
    [(1119, false), (1118, false), (9182, true)],
    [(9179, true), (1119, true), (9182, false)],
    [(9179, true), (1118, true), (9182, false)],
    [(1119, true), (1118, true), (9182, false)],
    [(9181, true), (1117, true), (1116, true), (9183, false)],
    [(9181, true), (1117, true), (1116, false), (9183, true)],
    [(9181, true), (1117, false), (1116, true), (9183, true)],
    [(9181, true), (1117, false), (1116, false), (9183, false)],
    [(9181, false), (1117, true), (1116, true), (9183, true)],
    [(9181, false), (1117, true), (1116, false), (9183, false)],
    [(9181, false), (1117, false), (1116, true), (9183, false)],
    [(9181, false), (1117, false), (1116, false), (9183, true)],
    [(9181, false), (1117, false), (9184, true)],
    [(9181, false), (1116, false), (9184, true)],
    [(1117, false), (1116, false), (9184, true)],
    [(9181, true), (1117, true), (9184, false)],
    [(9181, true), (1116, true), (9184, false)],
    [(1117, true), (1116, true), (9184, false)],
    [(9183, true), (1115, true), (1114, true), (9185, false)],
    [(9183, true), (1115, true), (1114, false), (9185, true)],
    [(9183, true), (1115, false), (1114, true), (9185, true)],
    [(9183, true), (1115, false), (1114, false), (9185, false)],
    [(9183, false), (1115, true), (1114, true), (9185, true)],
    [(9183, false), (1115, true), (1114, false), (9185, false)],
    [(9183, false), (1115, false), (1114, true), (9185, false)],
    [(9183, false), (1115, false), (1114, false), (9185, true)],
    [(9183, false), (1115, false), (9186, true)],
    [(9183, false), (1114, false), (9186, true)],
    [(1115, false), (1114, false), (9186, true)],
    [(9183, true), (1115, true), (9186, false)],
    [(9183, true), (1114, true), (9186, false)],
    [(1115, true), (1114, true), (9186, false)],
    [(9185, true), (1113, true), (1112, true), (9187, false)],
    [(9185, true), (1113, true), (1112, false), (9187, true)],
    [(9185, true), (1113, false), (1112, true), (9187, true)],
    [(9185, true), (1113, false), (1112, false), (9187, false)],
    [(9185, false), (1113, true), (1112, true), (9187, true)],
    [(9185, false), (1113, true), (1112, false), (9187, false)],
    [(9185, false), (1113, false), (1112, true), (9187, false)],
    [(9185, false), (1113, false), (1112, false), (9187, true)],
    [(9185, false), (1113, false), (9188, true)],
    [(9185, false), (1112, false), (9188, true)],
    [(1113, false), (1112, false), (9188, true)],
    [(9185, true), (1113, true), (9188, false)],
    [(9185, true), (1112, true), (9188, false)],
    [(1113, true), (1112, true), (9188, false)],
    [(9187, true), (1111, true), (1110, true), (9189, false)],
    [(9187, true), (1111, true), (1110, false), (9189, true)],
    [(9187, true), (1111, false), (1110, true), (9189, true)],
    [(9187, true), (1111, false), (1110, false), (9189, false)],
    [(9187, false), (1111, true), (1110, true), (9189, true)],
    [(9187, false), (1111, true), (1110, false), (9189, false)],
    [(9187, false), (1111, false), (1110, true), (9189, false)],
    [(9187, false), (1111, false), (1110, false), (9189, true)],
    [(9187, false), (1111, false), (9190, true)],
    [(9187, false), (1110, false), (9190, true)],
    [(1111, false), (1110, false), (9190, true)],
    [(9187, true), (1111, true), (9190, false)],
    [(9187, true), (1110, true), (9190, false)],
    [(1111, true), (1110, true), (9190, false)],
    [(9189, true), (1109, true), (1108, true), (9191, false)],
    [(9189, true), (1109, true), (1108, false), (9191, true)],
    [(9189, true), (1109, false), (1108, true), (9191, true)],
    [(9189, true), (1109, false), (1108, false), (9191, false)],
    [(9189, false), (1109, true), (1108, true), (9191, true)],
    [(9189, false), (1109, true), (1108, false), (9191, false)],
    [(9189, false), (1109, false), (1108, true), (9191, false)],
    [(9189, false), (1109, false), (1108, false), (9191, true)],
    [(9189, false), (1109, false), (9192, true)],
    [(9189, false), (1108, false), (9192, true)],
    [(1109, false), (1108, false), (9192, true)],
    [(9189, true), (1109, true), (9192, false)],
    [(9189, true), (1108, true), (9192, false)],
    [(1109, true), (1108, true), (9192, false)],
    [(9191, true), (1107, true), (1106, true), (9193, false)],
    [(9191, true), (1107, true), (1106, false), (9193, true)],
    [(9191, true), (1107, false), (1106, true), (9193, true)],
    [(9191, true), (1107, false), (1106, false), (9193, false)],
    [(9191, false), (1107, true), (1106, true), (9193, true)],
    [(9191, false), (1107, true), (1106, false), (9193, false)],
    [(9191, false), (1107, false), (1106, true), (9193, false)],
    [(9191, false), (1107, false), (1106, false), (9193, true)],
    [(9191, false), (1107, false), (9194, true)],
    [(9191, false), (1106, false), (9194, true)],
    [(1107, false), (1106, false), (9194, true)],
    [(9191, true), (1107, true), (9194, false)],
    [(9191, true), (1106, true), (9194, false)],
    [(1107, true), (1106, true), (9194, false)],
    [(9193, true), (1105, true), (1104, true), (9195, false)],
    [(9193, true), (1105, true), (1104, false), (9195, true)],
    [(9193, true), (1105, false), (1104, true), (9195, true)],
    [(9193, true), (1105, false), (1104, false), (9195, false)],
    [(9193, false), (1105, true), (1104, true), (9195, true)],
    [(9193, false), (1105, true), (1104, false), (9195, false)],
    [(9193, false), (1105, false), (1104, true), (9195, false)],
    [(9193, false), (1105, false), (1104, false), (9195, true)],
    [(9193, false), (1105, false), (9196, true)],
    [(9193, false), (1104, false), (9196, true)],
    [(1105, false), (1104, false), (9196, true)],
    [(9193, true), (1105, true), (9196, false)],
    [(9193, true), (1104, true), (9196, false)],
    [(1105, true), (1104, true), (9196, false)],
    [(9195, true), (1103, true), (1102, true), (9197, false)],
    [(9195, true), (1103, true), (1102, false), (9197, true)],
    [(9195, true), (1103, false), (1102, true), (9197, true)],
    [(9195, true), (1103, false), (1102, false), (9197, false)],
    [(9195, false), (1103, true), (1102, true), (9197, true)],
    [(9195, false), (1103, true), (1102, false), (9197, false)],
    [(9195, false), (1103, false), (1102, true), (9197, false)],
    [(9195, false), (1103, false), (1102, false), (9197, true)],
    [(9195, false), (1103, false), (9198, true)],
    [(9195, false), (1102, false), (9198, true)],
    [(1103, false), (1102, false), (9198, true)],
    [(9195, true), (1103, true), (9198, false)],
    [(9195, true), (1102, true), (9198, false)],
    [(1103, true), (1102, true), (9198, false)],
    [(9197, true), (1101, true), (1100, true), (9199, false)],
    [(9197, true), (1101, true), (1100, false), (9199, true)],
    [(9197, true), (1101, false), (1100, true), (9199, true)],
    [(9197, true), (1101, false), (1100, false), (9199, false)],
    [(9197, false), (1101, true), (1100, true), (9199, true)],
    [(9197, false), (1101, true), (1100, false), (9199, false)],
    [(9197, false), (1101, false), (1100, true), (9199, false)],
    [(9197, false), (1101, false), (1100, false), (9199, true)],
    [(9197, false), (1101, false), (9200, true)],
    [(9197, false), (1100, false), (9200, true)],
    [(1101, false), (1100, false), (9200, true)],
    [(9197, true), (1101, true), (9200, false)],
    [(9197, true), (1100, true), (9200, false)],
    [(1101, true), (1100, true), (9200, false)],
    [(9199, true), (1099, true), (1098, true), (9201, false)],
    [(9199, true), (1099, true), (1098, false), (9201, true)],
    [(9199, true), (1099, false), (1098, true), (9201, true)],
    [(9199, true), (1099, false), (1098, false), (9201, false)],
    [(9199, false), (1099, true), (1098, true), (9201, true)],
    [(9199, false), (1099, true), (1098, false), (9201, false)],
    [(9199, false), (1099, false), (1098, true), (9201, false)],
    [(9199, false), (1099, false), (1098, false), (9201, true)],
    [(9199, false), (1099, false), (9202, true)],
    [(9199, false), (1098, false), (9202, true)],
    [(1099, false), (1098, false), (9202, true)],
    [(9199, true), (1099, true), (9202, false)],
    [(9199, true), (1098, true), (9202, false)],
    [(1099, true), (1098, true), (9202, false)],
    [(9201, true), (1097, true), (1096, true), (9203, false)],
    [(9201, true), (1097, true), (1096, false), (9203, true)],
    [(9201, true), (1097, false), (1096, true), (9203, true)],
    [(9201, true), (1097, false), (1096, false), (9203, false)],
    [(9201, false), (1097, true), (1096, true), (9203, true)],
    [(9201, false), (1097, true), (1096, false), (9203, false)],
    [(9201, false), (1097, false), (1096, true), (9203, false)],
    [(9201, false), (1097, false), (1096, false), (9203, true)],
    [(9201, false), (1097, false), (9204, true)],
    [(9201, false), (1096, false), (9204, true)],
    [(1097, false), (1096, false), (9204, true)],
    [(9201, true), (1097, true), (9204, false)],
    [(9201, true), (1096, true), (9204, false)],
    [(1097, true), (1096, true), (9204, false)],
    [(9203, true), (1095, true), (1094, true), (9205, false)],
    [(9203, true), (1095, true), (1094, false), (9205, true)],
    [(9203, true), (1095, false), (1094, true), (9205, true)],
    [(9203, true), (1095, false), (1094, false), (9205, false)],
    [(9203, false), (1095, true), (1094, true), (9205, true)],
    [(9203, false), (1095, true), (1094, false), (9205, false)],
    [(9203, false), (1095, false), (1094, true), (9205, false)],
    [(9203, false), (1095, false), (1094, false), (9205, true)],
    [(9203, false), (1095, false), (9206, true)],
    [(9203, false), (1094, false), (9206, true)],
    [(1095, false), (1094, false), (9206, true)],
    [(9203, true), (1095, true), (9206, false)],
    [(9203, true), (1094, true), (9206, false)],
    [(1095, true), (1094, true), (9206, false)],
    [(9205, true), (1093, true), (1092, true), (9207, false)],
    [(9205, true), (1093, true), (1092, false), (9207, true)],
    [(9205, true), (1093, false), (1092, true), (9207, true)],
    [(9205, true), (1093, false), (1092, false), (9207, false)],
    [(9205, false), (1093, true), (1092, true), (9207, true)],
    [(9205, false), (1093, true), (1092, false), (9207, false)],
    [(9205, false), (1093, false), (1092, true), (9207, false)],
    [(9205, false), (1093, false), (1092, false), (9207, true)],
    [(9205, false), (1093, false), (9208, true)],
    [(9205, false), (1092, false), (9208, true)],
    [(1093, false), (1092, false), (9208, true)],
    [(9205, true), (1093, true), (9208, false)],
    [(9205, true), (1092, true), (9208, false)],
    [(1093, true), (1092, true), (9208, false)],
    [(9207, true), (1091, true), (1090, true), (9209, false)],
    [(9207, true), (1091, true), (1090, false), (9209, true)],
    [(9207, true), (1091, false), (1090, true), (9209, true)],
    [(9207, true), (1091, false), (1090, false), (9209, false)],
    [(9207, false), (1091, true), (1090, true), (9209, true)],
    [(9207, false), (1091, true), (1090, false), (9209, false)],
    [(9207, false), (1091, false), (1090, true), (9209, false)],
    [(9207, false), (1091, false), (1090, false), (9209, true)],
    [(9207, false), (1091, false), (9210, true)],
    [(9207, false), (1090, false), (9210, true)],
    [(1091, false), (1090, false), (9210, true)],
    [(9207, true), (1091, true), (9210, false)],
    [(9207, true), (1090, true), (9210, false)],
    [(1091, true), (1090, true), (9210, false)],
    [(9209, true), (1089, true), (1088, true), (9211, false)],
    [(9209, true), (1089, true), (1088, false), (9211, true)],
    [(9209, true), (1089, false), (1088, true), (9211, true)],
    [(9209, true), (1089, false), (1088, false), (9211, false)],
    [(9209, false), (1089, true), (1088, true), (9211, true)],
    [(9209, false), (1089, true), (1088, false), (9211, false)],
    [(9209, false), (1089, false), (1088, true), (9211, false)],
    [(9209, false), (1089, false), (1088, false), (9211, true)],
    [(9209, false), (1089, false), (9212, true)],
    [(9209, false), (1088, false), (9212, true)],
    [(1089, false), (1088, false), (9212, true)],
    [(9209, true), (1089, true), (9212, false)],
    [(9209, true), (1088, true), (9212, false)],
    [(1089, true), (1088, true), (9212, false)],
    [(9211, true), (1087, true), (1086, true), (9213, false)],
    [(9211, true), (1087, true), (1086, false), (9213, true)],
    [(9211, true), (1087, false), (1086, true), (9213, true)],
    [(9211, true), (1087, false), (1086, false), (9213, false)],
    [(9211, false), (1087, true), (1086, true), (9213, true)],
    [(9211, false), (1087, true), (1086, false), (9213, false)],
    [(9211, false), (1087, false), (1086, true), (9213, false)],
    [(9211, false), (1087, false), (1086, false), (9213, true)],
    [(9211, false), (1087, false), (9214, true)],
    [(9211, false), (1086, false), (9214, true)],
    [(1087, false), (1086, false), (9214, true)],
    [(9211, true), (1087, true), (9214, false)],
    [(9211, true), (1086, true), (9214, false)],
    [(1087, true), (1086, true), (9214, false)],
    [(9213, true), (1085, true), (1084, true), (9215, false)],
    [(9213, true), (1085, true), (1084, false), (9215, true)],
    [(9213, true), (1085, false), (1084, true), (9215, true)],
    [(9213, true), (1085, false), (1084, false), (9215, false)],
    [(9213, false), (1085, true), (1084, true), (9215, true)],
    [(9213, false), (1085, true), (1084, false), (9215, false)],
    [(9213, false), (1085, false), (1084, true), (9215, false)],
    [(9213, false), (1085, false), (1084, false), (9215, true)],
    [(9213, false), (1085, false), (9216, true)],
    [(9213, false), (1084, false), (9216, true)],
    [(1085, false), (1084, false), (9216, true)],
    [(9213, true), (1085, true), (9216, false)],
    [(9213, true), (1084, true), (9216, false)],
    [(1085, true), (1084, true), (9216, false)],
    [(9215, true), (1083, true), (1082, true), (9217, false)],
    [(9215, true), (1083, true), (1082, false), (9217, true)],
    [(9215, true), (1083, false), (1082, true), (9217, true)],
    [(9215, true), (1083, false), (1082, false), (9217, false)],
    [(9215, false), (1083, true), (1082, true), (9217, true)],
    [(9215, false), (1083, true), (1082, false), (9217, false)],
    [(9215, false), (1083, false), (1082, true), (9217, false)],
    [(9215, false), (1083, false), (1082, false), (9217, true)],
    [(9215, false), (1083, false), (9218, true)],
    [(9215, false), (1082, false), (9218, true)],
    [(1083, false), (1082, false), (9218, true)],
    [(9215, true), (1083, true), (9218, false)],
    [(9215, true), (1082, true), (9218, false)],
    [(1083, true), (1082, true), (9218, false)],
    [(9218, true), (9216, true), (9214, true), (9219, false)],
    [(9218, true), (9216, true), (9214, false), (9219, true)],
    [(9218, true), (9216, false), (9214, true), (9219, true)],
    [(9218, true), (9216, false), (9214, false), (9219, false)],
    [(9218, false), (9216, true), (9214, true), (9219, true)],
    [(9218, false), (9216, true), (9214, false), (9219, false)],
    [(9218, false), (9216, false), (9214, true), (9219, false)],
    [(9218, false), (9216, false), (9214, false), (9219, true)],
    [(9218, false), (9216, false), (9220, true)],
    [(9218, false), (9214, false), (9220, true)],
    [(9216, false), (9214, false), (9220, true)],
    [(9218, true), (9216, true), (9220, false)],
    [(9218, true), (9214, true), (9220, false)],
    [(9216, true), (9214, true), (9220, false)],
    [(9219, true), (9212, true), (9210, true), (9221, false)],
    [(9219, true), (9212, true), (9210, false), (9221, true)],
    [(9219, true), (9212, false), (9210, true), (9221, true)],
    [(9219, true), (9212, false), (9210, false), (9221, false)],
    [(9219, false), (9212, true), (9210, true), (9221, true)],
    [(9219, false), (9212, true), (9210, false), (9221, false)],
    [(9219, false), (9212, false), (9210, true), (9221, false)],
    [(9219, false), (9212, false), (9210, false), (9221, true)],
    [(9219, false), (9212, false), (9222, true)],
    [(9219, false), (9210, false), (9222, true)],
    [(9212, false), (9210, false), (9222, true)],
    [(9219, true), (9212, true), (9222, false)],
    [(9219, true), (9210, true), (9222, false)],
    [(9212, true), (9210, true), (9222, false)],
    [(9221, true), (9208, true), (9206, true), (9223, false)],
    [(9221, true), (9208, true), (9206, false), (9223, true)],
    [(9221, true), (9208, false), (9206, true), (9223, true)],
    [(9221, true), (9208, false), (9206, false), (9223, false)],
    [(9221, false), (9208, true), (9206, true), (9223, true)],
    [(9221, false), (9208, true), (9206, false), (9223, false)],
    [(9221, false), (9208, false), (9206, true), (9223, false)],
    [(9221, false), (9208, false), (9206, false), (9223, true)],
    [(9221, false), (9208, false), (9224, true)],
    [(9221, false), (9206, false), (9224, true)],
    [(9208, false), (9206, false), (9224, true)],
    [(9221, true), (9208, true), (9224, false)],
    [(9221, true), (9206, true), (9224, false)],
    [(9208, true), (9206, true), (9224, false)],
    [(9223, true), (9204, true), (9202, true), (9225, false)],
    [(9223, true), (9204, true), (9202, false), (9225, true)],
    [(9223, true), (9204, false), (9202, true), (9225, true)],
    [(9223, true), (9204, false), (9202, false), (9225, false)],
    [(9223, false), (9204, true), (9202, true), (9225, true)],
    [(9223, false), (9204, true), (9202, false), (9225, false)],
    [(9223, false), (9204, false), (9202, true), (9225, false)],
    [(9223, false), (9204, false), (9202, false), (9225, true)],
    [(9223, false), (9204, false), (9226, true)],
    [(9223, false), (9202, false), (9226, true)],
    [(9204, false), (9202, false), (9226, true)],
    [(9223, true), (9204, true), (9226, false)],
    [(9223, true), (9202, true), (9226, false)],
    [(9204, true), (9202, true), (9226, false)],
    [(9225, true), (9200, true), (9198, true), (9227, false)],
    [(9225, true), (9200, true), (9198, false), (9227, true)],
    [(9225, true), (9200, false), (9198, true), (9227, true)],
    [(9225, true), (9200, false), (9198, false), (9227, false)],
    [(9225, false), (9200, true), (9198, true), (9227, true)],
    [(9225, false), (9200, true), (9198, false), (9227, false)],
    [(9225, false), (9200, false), (9198, true), (9227, false)],
    [(9225, false), (9200, false), (9198, false), (9227, true)],
    [(9225, false), (9200, false), (9228, true)],
    [(9225, false), (9198, false), (9228, true)],
    [(9200, false), (9198, false), (9228, true)],
    [(9225, true), (9200, true), (9228, false)],
    [(9225, true), (9198, true), (9228, false)],
    [(9200, true), (9198, true), (9228, false)],
    [(9227, true), (9196, true), (9194, true), (9229, false)],
    [(9227, true), (9196, true), (9194, false), (9229, true)],
    [(9227, true), (9196, false), (9194, true), (9229, true)],
    [(9227, true), (9196, false), (9194, false), (9229, false)],
    [(9227, false), (9196, true), (9194, true), (9229, true)],
    [(9227, false), (9196, true), (9194, false), (9229, false)],
    [(9227, false), (9196, false), (9194, true), (9229, false)],
    [(9227, false), (9196, false), (9194, false), (9229, true)],
    [(9227, false), (9196, false), (9230, true)],
    [(9227, false), (9194, false), (9230, true)],
    [(9196, false), (9194, false), (9230, true)],
    [(9227, true), (9196, true), (9230, false)],
    [(9227, true), (9194, true), (9230, false)],
    [(9196, true), (9194, true), (9230, false)],
    [(9229, true), (9192, true), (9190, true), (9231, false)],
    [(9229, true), (9192, true), (9190, false), (9231, true)],
    [(9229, true), (9192, false), (9190, true), (9231, true)],
    [(9229, true), (9192, false), (9190, false), (9231, false)],
    [(9229, false), (9192, true), (9190, true), (9231, true)],
    [(9229, false), (9192, true), (9190, false), (9231, false)],
    [(9229, false), (9192, false), (9190, true), (9231, false)],
    [(9229, false), (9192, false), (9190, false), (9231, true)],
    [(9229, false), (9192, false), (9232, true)],
    [(9229, false), (9190, false), (9232, true)],
    [(9192, false), (9190, false), (9232, true)],
    [(9229, true), (9192, true), (9232, false)],
    [(9229, true), (9190, true), (9232, false)],
    [(9192, true), (9190, true), (9232, false)],
    [(9231, true), (9188, true), (9186, true), (9233, false)],
    [(9231, true), (9188, true), (9186, false), (9233, true)],
    [(9231, true), (9188, false), (9186, true), (9233, true)],
    [(9231, true), (9188, false), (9186, false), (9233, false)],
    [(9231, false), (9188, true), (9186, true), (9233, true)],
    [(9231, false), (9188, true), (9186, false), (9233, false)],
    [(9231, false), (9188, false), (9186, true), (9233, false)],
    [(9231, false), (9188, false), (9186, false), (9233, true)],
    [(9231, false), (9188, false), (9234, true)],
    [(9231, false), (9186, false), (9234, true)],
    [(9188, false), (9186, false), (9234, true)],
    [(9231, true), (9188, true), (9234, false)],
    [(9231, true), (9186, true), (9234, false)],
    [(9188, true), (9186, true), (9234, false)],
    [(9233, true), (9184, true), (9182, true), (9235, false)],
    [(9233, true), (9184, true), (9182, false), (9235, true)],
    [(9233, true), (9184, false), (9182, true), (9235, true)],
    [(9233, true), (9184, false), (9182, false), (9235, false)],
    [(9233, false), (9184, true), (9182, true), (9235, true)],
    [(9233, false), (9184, true), (9182, false), (9235, false)],
    [(9233, false), (9184, false), (9182, true), (9235, false)],
    [(9233, false), (9184, false), (9182, false), (9235, true)],
    [(9233, false), (9184, false), (9236, true)],
    [(9233, false), (9182, false), (9236, true)],
    [(9184, false), (9182, false), (9236, true)],
    [(9233, true), (9184, true), (9236, false)],
    [(9233, true), (9182, true), (9236, false)],
    [(9184, true), (9182, true), (9236, false)],
    [(9235, true), (9180, true), (9178, true), (9237, false)],
    [(9235, true), (9180, true), (9178, false), (9237, true)],
    [(9235, true), (9180, false), (9178, true), (9237, true)],
    [(9235, true), (9180, false), (9178, false), (9237, false)],
    [(9235, false), (9180, true), (9178, true), (9237, true)],
    [(9235, false), (9180, true), (9178, false), (9237, false)],
    [(9235, false), (9180, false), (9178, true), (9237, false)],
    [(9235, false), (9180, false), (9178, false), (9237, true)],
    [(9235, false), (9180, false), (9238, true)],
    [(9235, false), (9178, false), (9238, true)],
    [(9180, false), (9178, false), (9238, true)],
    [(9235, true), (9180, true), (9238, false)],
    [(9235, true), (9178, true), (9238, false)],
    [(9180, true), (9178, true), (9238, false)],
    [(9237, true), (9176, true), (9174, true), (9239, false)],
    [(9237, true), (9176, true), (9174, false), (9239, true)],
    [(9237, true), (9176, false), (9174, true), (9239, true)],
    [(9237, true), (9176, false), (9174, false), (9239, false)],
    [(9237, false), (9176, true), (9174, true), (9239, true)],
    [(9237, false), (9176, true), (9174, false), (9239, false)],
    [(9237, false), (9176, false), (9174, true), (9239, false)],
    [(9237, false), (9176, false), (9174, false), (9239, true)],
    [(9237, false), (9176, false), (9240, true)],
    [(9237, false), (9174, false), (9240, true)],
    [(9176, false), (9174, false), (9240, true)],
    [(9237, true), (9176, true), (9240, false)],
    [(9237, true), (9174, true), (9240, false)],
    [(9176, true), (9174, true), (9240, false)],
    [(9239, true), (9172, true), (9170, true), (9241, false)],
    [(9239, true), (9172, true), (9170, false), (9241, true)],
    [(9239, true), (9172, false), (9170, true), (9241, true)],
    [(9239, true), (9172, false), (9170, false), (9241, false)],
    [(9239, false), (9172, true), (9170, true), (9241, true)],
    [(9239, false), (9172, true), (9170, false), (9241, false)],
    [(9239, false), (9172, false), (9170, true), (9241, false)],
    [(9239, false), (9172, false), (9170, false), (9241, true)],
    [(9239, false), (9172, false), (9242, true)],
    [(9239, false), (9170, false), (9242, true)],
    [(9172, false), (9170, false), (9242, true)],
    [(9239, true), (9172, true), (9242, false)],
    [(9239, true), (9170, true), (9242, false)],
    [(9172, true), (9170, true), (9242, false)],
    [(9241, true), (9168, true), (9166, true), (9243, false)],
    [(9241, true), (9168, true), (9166, false), (9243, true)],
    [(9241, true), (9168, false), (9166, true), (9243, true)],
    [(9241, true), (9168, false), (9166, false), (9243, false)],
    [(9241, false), (9168, true), (9166, true), (9243, true)],
    [(9241, false), (9168, true), (9166, false), (9243, false)],
    [(9241, false), (9168, false), (9166, true), (9243, false)],
    [(9241, false), (9168, false), (9166, false), (9243, true)],
    [(9241, false), (9168, false), (9244, true)],
    [(9241, false), (9166, false), (9244, true)],
    [(9168, false), (9166, false), (9244, true)],
    [(9241, true), (9168, true), (9244, false)],
    [(9241, true), (9166, true), (9244, false)],
    [(9168, true), (9166, true), (9244, false)],
    [(9243, true), (9164, true), (9162, true), (9245, false)],
    [(9243, true), (9164, true), (9162, false), (9245, true)],
    [(9243, true), (9164, false), (9162, true), (9245, true)],
    [(9243, true), (9164, false), (9162, false), (9245, false)],
    [(9243, false), (9164, true), (9162, true), (9245, true)],
    [(9243, false), (9164, true), (9162, false), (9245, false)],
    [(9243, false), (9164, false), (9162, true), (9245, false)],
    [(9243, false), (9164, false), (9162, false), (9245, true)],
    [(9243, false), (9164, false), (9246, true)],
    [(9243, false), (9162, false), (9246, true)],
    [(9164, false), (9162, false), (9246, true)],
    [(9243, true), (9164, true), (9246, false)],
    [(9243, true), (9162, true), (9246, false)],
    [(9164, true), (9162, true), (9246, false)],
    [(9245, true), (9160, true), (9158, true), (9247, false)],
    [(9245, true), (9160, true), (9158, false), (9247, true)],
    [(9245, true), (9160, false), (9158, true), (9247, true)],
    [(9245, true), (9160, false), (9158, false), (9247, false)],
    [(9245, false), (9160, true), (9158, true), (9247, true)],
    [(9245, false), (9160, true), (9158, false), (9247, false)],
    [(9245, false), (9160, false), (9158, true), (9247, false)],
    [(9245, false), (9160, false), (9158, false), (9247, true)],
    [(9245, false), (9160, false), (9248, true)],
    [(9245, false), (9158, false), (9248, true)],
    [(9160, false), (9158, false), (9248, true)],
    [(9245, true), (9160, true), (9248, false)],
    [(9245, true), (9158, true), (9248, false)],
    [(9160, true), (9158, true), (9248, false)],
    [(9247, true), (9156, true), (9154, true), (9249, false)],
    [(9247, true), (9156, true), (9154, false), (9249, true)],
    [(9247, true), (9156, false), (9154, true), (9249, true)],
    [(9247, true), (9156, false), (9154, false), (9249, false)],
    [(9247, false), (9156, true), (9154, true), (9249, true)],
    [(9247, false), (9156, true), (9154, false), (9249, false)],
    [(9247, false), (9156, false), (9154, true), (9249, false)],
    [(9247, false), (9156, false), (9154, false), (9249, true)],
    [(9247, false), (9156, false), (9250, true)],
    [(9247, false), (9154, false), (9250, true)],
    [(9156, false), (9154, false), (9250, true)],
    [(9247, true), (9156, true), (9250, false)],
    [(9247, true), (9154, true), (9250, false)],
    [(9156, true), (9154, true), (9250, false)],
    [(9152, true), (9249, true), (9251, false)],
    [(9152, false), (9249, false), (9251, false)],
    [(9152, true), (9249, false), (9251, true)],
    [(9152, false), (9249, true), (9251, true)],
    [(9152, false), (9249, false), (9252, true)],
    [(9152, true), (9252, false)],
    [(9249, true), (9252, false)],
    [(9252, true), (9250, true), (9248, true), (9253, false)],
    [(9252, true), (9250, true), (9248, false), (9253, true)],
    [(9252, true), (9250, false), (9248, true), (9253, true)],
    [(9252, true), (9250, false), (9248, false), (9253, false)],
    [(9252, false), (9250, true), (9248, true), (9253, true)],
    [(9252, false), (9250, true), (9248, false), (9253, false)],
    [(9252, false), (9250, false), (9248, true), (9253, false)],
    [(9252, false), (9250, false), (9248, false), (9253, true)],
    [(9252, false), (9250, false), (9254, true)],
    [(9252, false), (9248, false), (9254, true)],
    [(9250, false), (9248, false), (9254, true)],
    [(9252, true), (9250, true), (9254, false)],
    [(9252, true), (9248, true), (9254, false)],
    [(9250, true), (9248, true), (9254, false)],
    [(9253, true), (9246, true), (9244, true), (9255, false)],
    [(9253, true), (9246, true), (9244, false), (9255, true)],
    [(9253, true), (9246, false), (9244, true), (9255, true)],
    [(9253, true), (9246, false), (9244, false), (9255, false)],
    [(9253, false), (9246, true), (9244, true), (9255, true)],
    [(9253, false), (9246, true), (9244, false), (9255, false)],
    [(9253, false), (9246, false), (9244, true), (9255, false)],
    [(9253, false), (9246, false), (9244, false), (9255, true)],
    [(9253, false), (9246, false), (9256, true)],
    [(9253, false), (9244, false), (9256, true)],
    [(9246, false), (9244, false), (9256, true)],
    [(9253, true), (9246, true), (9256, false)],
    [(9253, true), (9244, true), (9256, false)],
    [(9246, true), (9244, true), (9256, false)],
    [(9255, true), (9242, true), (9240, true), (9257, false)],
    [(9255, true), (9242, true), (9240, false), (9257, true)],
    [(9255, true), (9242, false), (9240, true), (9257, true)],
    [(9255, true), (9242, false), (9240, false), (9257, false)],
    [(9255, false), (9242, true), (9240, true), (9257, true)],
    [(9255, false), (9242, true), (9240, false), (9257, false)],
    [(9255, false), (9242, false), (9240, true), (9257, false)],
    [(9255, false), (9242, false), (9240, false), (9257, true)],
    [(9255, false), (9242, false), (9258, true)],
    [(9255, false), (9240, false), (9258, true)],
    [(9242, false), (9240, false), (9258, true)],
    [(9255, true), (9242, true), (9258, false)],
    [(9255, true), (9240, true), (9258, false)],
    [(9242, true), (9240, true), (9258, false)],
    [(9257, true), (9238, true), (9236, true), (9259, false)],
    [(9257, true), (9238, true), (9236, false), (9259, true)],
    [(9257, true), (9238, false), (9236, true), (9259, true)],
    [(9257, true), (9238, false), (9236, false), (9259, false)],
    [(9257, false), (9238, true), (9236, true), (9259, true)],
    [(9257, false), (9238, true), (9236, false), (9259, false)],
    [(9257, false), (9238, false), (9236, true), (9259, false)],
    [(9257, false), (9238, false), (9236, false), (9259, true)],
    [(9257, false), (9238, false), (9260, true)],
    [(9257, false), (9236, false), (9260, true)],
    [(9238, false), (9236, false), (9260, true)],
    [(9257, true), (9238, true), (9260, false)],
    [(9257, true), (9236, true), (9260, false)],
    [(9238, true), (9236, true), (9260, false)],
    [(9259, true), (9234, true), (9232, true), (9261, false)],
    [(9259, true), (9234, true), (9232, false), (9261, true)],
    [(9259, true), (9234, false), (9232, true), (9261, true)],
    [(9259, true), (9234, false), (9232, false), (9261, false)],
    [(9259, false), (9234, true), (9232, true), (9261, true)],
    [(9259, false), (9234, true), (9232, false), (9261, false)],
    [(9259, false), (9234, false), (9232, true), (9261, false)],
    [(9259, false), (9234, false), (9232, false), (9261, true)],
    [(9259, false), (9234, false), (9262, true)],
    [(9259, false), (9232, false), (9262, true)],
    [(9234, false), (9232, false), (9262, true)],
    [(9259, true), (9234, true), (9262, false)],
    [(9259, true), (9232, true), (9262, false)],
    [(9234, true), (9232, true), (9262, false)],
    [(9261, true), (9230, true), (9228, true), (9263, false)],
    [(9261, true), (9230, true), (9228, false), (9263, true)],
    [(9261, true), (9230, false), (9228, true), (9263, true)],
    [(9261, true), (9230, false), (9228, false), (9263, false)],
    [(9261, false), (9230, true), (9228, true), (9263, true)],
    [(9261, false), (9230, true), (9228, false), (9263, false)],
    [(9261, false), (9230, false), (9228, true), (9263, false)],
    [(9261, false), (9230, false), (9228, false), (9263, true)],
    [(9261, false), (9230, false), (9264, true)],
    [(9261, false), (9228, false), (9264, true)],
    [(9230, false), (9228, false), (9264, true)],
    [(9261, true), (9230, true), (9264, false)],
    [(9261, true), (9228, true), (9264, false)],
    [(9230, true), (9228, true), (9264, false)],
    [(9263, true), (9226, true), (9224, true), (9265, false)],
    [(9263, true), (9226, true), (9224, false), (9265, true)],
    [(9263, true), (9226, false), (9224, true), (9265, true)],
    [(9263, true), (9226, false), (9224, false), (9265, false)],
    [(9263, false), (9226, true), (9224, true), (9265, true)],
    [(9263, false), (9226, true), (9224, false), (9265, false)],
    [(9263, false), (9226, false), (9224, true), (9265, false)],
    [(9263, false), (9226, false), (9224, false), (9265, true)],
    [(9263, false), (9226, false), (9266, true)],
    [(9263, false), (9224, false), (9266, true)],
    [(9226, false), (9224, false), (9266, true)],
    [(9263, true), (9226, true), (9266, false)],
    [(9263, true), (9224, true), (9266, false)],
    [(9226, true), (9224, true), (9266, false)],
    [(9265, true), (9222, true), (9220, true), (9267, false)],
    [(9265, true), (9222, true), (9220, false), (9267, true)],
    [(9265, true), (9222, false), (9220, true), (9267, true)],
    [(9265, true), (9222, false), (9220, false), (9267, false)],
    [(9265, false), (9222, true), (9220, true), (9267, true)],
    [(9265, false), (9222, true), (9220, false), (9267, false)],
    [(9265, false), (9222, false), (9220, true), (9267, false)],
    [(9265, false), (9222, false), (9220, false), (9267, true)],
    [(9265, false), (9222, false), (9268, true)],
    [(9265, false), (9220, false), (9268, true)],
    [(9222, false), (9220, false), (9268, true)],
    [(9265, true), (9222, true), (9268, false)],
    [(9265, true), (9220, true), (9268, false)],
    [(9222, true), (9220, true), (9268, false)],
    [(9268, true), (9266, true), (9264, true), (9269, false)],
    [(9268, true), (9266, true), (9264, false), (9269, true)],
    [(9268, true), (9266, false), (9264, true), (9269, true)],
    [(9268, true), (9266, false), (9264, false), (9269, false)],
    [(9268, false), (9266, true), (9264, true), (9269, true)],
    [(9268, false), (9266, true), (9264, false), (9269, false)],
    [(9268, false), (9266, false), (9264, true), (9269, false)],
    [(9268, false), (9266, false), (9264, false), (9269, true)],
    [(9268, false), (9266, false), (9270, true)],
    [(9268, false), (9264, false), (9270, true)],
    [(9266, false), (9264, false), (9270, true)],
    [(9268, true), (9266, true), (9270, false)],
    [(9268, true), (9264, true), (9270, false)],
    [(9266, true), (9264, true), (9270, false)],
    [(9269, true), (9262, true), (9260, true), (9271, false)],
    [(9269, true), (9262, true), (9260, false), (9271, true)],
    [(9269, true), (9262, false), (9260, true), (9271, true)],
    [(9269, true), (9262, false), (9260, false), (9271, false)],
    [(9269, false), (9262, true), (9260, true), (9271, true)],
    [(9269, false), (9262, true), (9260, false), (9271, false)],
    [(9269, false), (9262, false), (9260, true), (9271, false)],
    [(9269, false), (9262, false), (9260, false), (9271, true)],
    [(9269, false), (9262, false), (9272, true)],
    [(9269, false), (9260, false), (9272, true)],
    [(9262, false), (9260, false), (9272, true)],
    [(9269, true), (9262, true), (9272, false)],
    [(9269, true), (9260, true), (9272, false)],
    [(9262, true), (9260, true), (9272, false)],
    [(9271, true), (9258, true), (9256, true), (9273, false)],
    [(9271, true), (9258, true), (9256, false), (9273, true)],
    [(9271, true), (9258, false), (9256, true), (9273, true)],
    [(9271, true), (9258, false), (9256, false), (9273, false)],
    [(9271, false), (9258, true), (9256, true), (9273, true)],
    [(9271, false), (9258, true), (9256, false), (9273, false)],
    [(9271, false), (9258, false), (9256, true), (9273, false)],
    [(9271, false), (9258, false), (9256, false), (9273, true)],
    [(9271, false), (9258, false), (9274, true)],
    [(9271, false), (9256, false), (9274, true)],
    [(9258, false), (9256, false), (9274, true)],
    [(9271, true), (9258, true), (9274, false)],
    [(9271, true), (9256, true), (9274, false)],
    [(9258, true), (9256, true), (9274, false)],
    [(9254, true), (9273, true), (9275, false)],
    [(9254, false), (9273, false), (9275, false)],
    [(9254, true), (9273, false), (9275, true)],
    [(9254, false), (9273, true), (9275, true)],
    [(9254, false), (9273, false), (9276, true)],
    [(9254, true), (9276, false)],
    [(9273, true), (9276, false)],
    [(9276, true), (9274, true), (9272, true), (9277, false)],
    [(9276, true), (9274, true), (9272, false), (9277, true)],
    [(9276, true), (9274, false), (9272, true), (9277, true)],
    [(9276, true), (9274, false), (9272, false), (9277, false)],
    [(9276, false), (9274, true), (9272, true), (9277, true)],
    [(9276, false), (9274, true), (9272, false), (9277, false)],
    [(9276, false), (9274, false), (9272, true), (9277, false)],
    [(9276, false), (9274, false), (9272, false), (9277, true)],
    [(9276, false), (9274, false), (9278, true)],
    [(9276, false), (9272, false), (9278, true)],
    [(9274, false), (9272, false), (9278, true)],
    [(9276, true), (9274, true), (9278, false)],
    [(9276, true), (9272, true), (9278, false)],
    [(9274, true), (9272, true), (9278, false)],
    [(9270, true), (9277, true), (9279, false)],
    [(9270, false), (9277, false), (9279, false)],
    [(9270, true), (9277, false), (9279, true)],
    [(9270, false), (9277, true), (9279, true)],
    [(9270, false), (9277, false), (9280, true)],
    [(9270, true), (9280, false)],
    [(9277, true), (9280, false)],
    [(9278, true), (9280, true), (9281, false)],
    [(9278, false), (9280, false), (9281, false)],
    [(9278, true), (9280, false), (9281, true)],
    [(9278, false), (9280, true), (9281, true)],
    [(9278, false), (9280, false), (9282, true)],
    [(9278, true), (9282, false)],
    [(9280, true), (9282, false)],
    [(9217, true)],
    [(9251, true)],
    [(9267, false)],
    [(9275, false)],
    [(9279, false)],
    [(9281, false)],
    [(9282, false)]
  ]⟩

theorem cross_formula_eq :
    crossFormula = assemble crossGates ++ crossUnits := by
  have append_rows (left right : CNF ℕ) :
      (left ++ right).clauses.toList =
        left.clauses.toList ++ right.clauses.toList := by
    exact Array.toList_append
  have assemble_rows (gates : List (Gate ℕ)) :
      (assemble gates).clauses.toList =
        gates.foldr (fun gate rows => gate.formula.clauses.toList ++ rows) [] := by
    induction gates with
    | nil => rfl
    | cons gate rest ih =>
        change (gate.formula ++ assemble rest).clauses.toList =
          gate.formula.clauses.toList ++
            rest.foldr (fun other rows => other.formula.clauses.toList ++ rows) []
        rw [append_rows, ih]
  have rows : crossFormula.clauses.toList =
      (assemble crossGates ++ crossUnits).clauses.toList := by
    rw [append_rows, assemble_rows]
    simp only [crossGates, crossLevel0, crossLevel1, crossLevel2, crossLevel3,
      crossLevel4, crossLevel5, List.cons_append, List.nil_append] <;>
      simp only [List.foldr_cons, List.foldr_nil] <;>
        simp only [Gate.formula, halfInstance, fullInstance, substituteCNF,
          Array.toList_map] <;> rfl
  exact congrArg (fun clauses : Array (CNF.Clause ℕ) => (⟨clauses⟩ : CNF ℕ))
    (Array.toList_inj.mp rows)

theorem cross_units_iff (assign : ℕ → Bool) :
    crossUnits.eval assign = true ↔
      assign 9217 = true ∧ assign 9251 = true ∧ assign 9267 = false ∧
      assign 9275 = false ∧ assign 9279 = false ∧ assign 9281 = false ∧
      assign 9282 = false := by
  simp only [crossUnits, CNF.eval, ← Array.all_toList, List.all_cons, List.all_nil,
    CNF.Clause.eval_cons, CNF.Clause.eval_nil]
  cases (assign 9217) <;> cases (assign 9251) <;> cases (assign 9267) <;>
    cases (assign 9275) <;> cases (assign 9279) <;> cases (assign 9281) <;>
    cases (assign 9282) <;> decide

theorem cross_units_value (assign : ℕ → Bool)
    (satisfied : crossUnits.eval assign = true) : crossOutputValue assign = 3 := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6⟩ := (cross_units_iff assign).mp satisfied
  simp [crossOutputValue, bitValue, literalValue, CounterGatesReview.bit,
    h0, h1, h2, h3, h4, h5, h6]

/-- Satisfying this exact 903-clause block forces the 69 boundary bits to sum to 3. -/
theorem cross_exact_three (assign : ℕ → Bool)
    (satisfied : crossFormula.eval assign = true) : crossInput0 assign = 3 := by
  rw [cross_formula_eq, CNF.eval_append, Bool.and_eq_true] at satisfied
  exact (cross_gates_conservation assign satisfied.1).trans
    (cross_units_value assign satisfied.2)

#print axioms cross_level_0_conservation
#print axioms cross_level_1_conservation
#print axioms cross_level_2_conservation
#print axioms cross_level_3_conservation
#print axioms cross_level_4_conservation
#print axioms cross_level_5_conservation
#print axioms cross_gates_conservation
#print axioms cross_formula_eq
#print axioms cross_units_iff
#print axioms cross_units_value
#print axioms cross_exact_three

end Packing35.WeightedNetworkReview
