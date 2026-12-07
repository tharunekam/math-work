import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0001344 (j : Fin 96) (h : (1344+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(1344+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 1344 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 5381)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 1346 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 1347 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 1348 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 2699)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 1350 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 21617)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 1352 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 1353 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 1354 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 2711)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 1356 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 21713)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 1358 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 1359 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 1360 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 8167)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 1362 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 8179)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 1364 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 1365 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 1366 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 10937)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 1368 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 5477)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 1370 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 1371 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 1372 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 16477)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 1374 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 5501)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 1376 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 1377 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 1378 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 44129)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 1380 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 8287)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 1382 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 1383 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 1384 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 8311)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 1386 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 22193)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 1388 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 1389 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 1390 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 16693)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 1392 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 5573)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 1394 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 1395 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 1396 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 11177)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 1398 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 25183)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 1400 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 1401 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 1402 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 8419)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 1404 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 8431)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 1406 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 1407 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 1408 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 2819)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 1410 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 8467)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 1412 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 1413 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 1414 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 11321)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 1416 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 5669)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 1418 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 1419 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 1420 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 2843)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 1422 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 5693)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 1424 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 1425 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 1426 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 8563)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 1428 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 5717)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 1430 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 1431 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 1432 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 8599)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 1434 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 5741)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 1436 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 1437 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 1438 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 2879)⟩
end Erdos203Work.SmallBound
