import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0001056 (j : Fin 96) (h : (1056+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(1056+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 1056 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 4229)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 1058 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 1059 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 1060 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 6367)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 1062 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 4253)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 1064 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 1065 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 1066 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 8537)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 1068 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 12829)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 1070 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 1071 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 1072 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 34337)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 1074 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 6451)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 1076 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 1077 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 1078 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 19423)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 1080 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 12973)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 1082 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 1083 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 1084 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 8681)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 1086 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 4349)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 1088 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 1089 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 1090 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 6547)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 1092 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 4373)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 1094 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 1095 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 1096 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 59239)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 1098 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 4397)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 1100 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 1101 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 1102 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 2207)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 1104 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 4421)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 1106 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 1107 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 1108 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 13309)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 1110 6) h)
  · exact ⟨5,1,(by norm_num1 : Nat.Prime 106657)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 1112 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 1113 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 1114 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 6691)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 1116 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 6703)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 1118 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 1119 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 1120 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 2243)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 1122 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 4493)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 1124 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 1125 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 1126 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 6763)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 1128 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 4517)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 1130 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 1131 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 1132 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 2267)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 1134 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 20431)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 1136 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 1137 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 1138 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 13669)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 1140 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 13693)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 1142 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 1143 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 1144 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 6871)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 1146 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 6883)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 1148 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 1149 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 1150 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 6907)⟩
end Erdos203Work.SmallBound
