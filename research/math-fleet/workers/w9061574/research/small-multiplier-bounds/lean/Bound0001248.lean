import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0001248 (j : Fin 96) (h : (1248+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(1248+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 1248 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 22483)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 1250 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 1251 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 1252 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 90217)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 1254 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 5021)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 1256 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 1257 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 1258 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 40289)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 1260 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 20177)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 1262 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 1263 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 1264 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 2531)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 1266 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 7603)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 1268 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 1269 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 1270 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 2543)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 1272 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 7639)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 1274 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 1275 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 1276 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 30649)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 1278 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 15349)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 1280 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 1281 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 1282 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 7699)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 1284 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 23131)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 1286 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 1287 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 1288 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 2579)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 1290 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 15493)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 1292 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 1293 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 1294 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 2591)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 1296 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 5189)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 1298 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 1299 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 1300 6) h)
  · exact ⟨5,1,(by norm_num1 : Nat.Prime 124897)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 1302 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 20849)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 1304 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 1305 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 1306 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 10457)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 1308 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 5237)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 1310 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 1311 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 1312 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 7879)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 1314 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 5261)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 1316 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 1317 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 1318 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 23743)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 1320 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 7927)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 1322 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 1323 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 1324 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 7951)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 1326 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 5309)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 1328 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 1329 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 1330 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 2663)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 1332 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 5333)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 1334 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 1335 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 1336 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 32089)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 1338 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 16069)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 1340 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 1341 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 1342 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 2687)⟩
end Erdos203Work.SmallBound
