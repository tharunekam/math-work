import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0001152 (j : Fin 96) (h : (1152+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(1152+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 1152 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 27673)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 1154 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 1155 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 1156 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 9257)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 1158 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 4637)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 1160 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 1161 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 1162 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 37217)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 1164 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 6991)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 1166 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 1167 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 1168 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 2339)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 1170 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 7027)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 1172 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 1173 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 1174 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 2351)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 1176 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 21187)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 1178 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 1179 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 1180 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 14173)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 1182 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 4733)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 1184 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 1185 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 1186 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 9497)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 1188 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 28537)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 1190 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 1191 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 1192 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 7159)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 1194 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 14341)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 1196 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 1197 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 1198 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 2399)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 1200 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 7207)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 1202 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 1203 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 1204 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 2411)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 1206 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 7243)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 1208 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 1209 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 1210 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 2423)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 1212 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 14557)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 1214 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 1215 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 1216 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 29209)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 1218 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 4877)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 1220 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 1221 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 1222 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 2447)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 1224 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 7351)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 1226 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 1227 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 1228 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 2459)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 1230 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 19697)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 1232 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 1233 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 1234 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 7411)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 1236 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 19793)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 1238 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 1239 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 1240 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 9929)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 1242 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 4973)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 1244 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 1245 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 1246 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 22447)⟩
end Erdos203Work.SmallBound
