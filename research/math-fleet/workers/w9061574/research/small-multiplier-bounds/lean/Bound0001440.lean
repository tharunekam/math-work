import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0001440 (j : Fin 96) (h : (1440+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(1440+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 1440 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 8647)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 1442 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 1443 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 1444 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 17341)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 1446 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 34729)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 1448 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 1449 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 1450 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 2903)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 1452 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 5813)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 1454 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 1455 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 1456 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 11657)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 1458 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 17509)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 1460 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 1461 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 1462 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 2927)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 1464 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 5861)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 1466 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 1467 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 1468 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 2939)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 1470 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 23537)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 1472 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 1473 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 1474 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 11801)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 1476 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 8863)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 1478 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 1479 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 1480 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 2963)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 1482 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 35593)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 1484 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 1485 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 1486 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 8923)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 1488 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 71473)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 1490 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 1491 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 1492 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 47777)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 1494 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 5981)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 1496 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 1497 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 1498 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 2999)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 1500 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 9007)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 1502 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 1503 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 1504 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 3011)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 1506 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 6029)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 1508 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 1509 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 1510 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 3023)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 1512 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 6053)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 1514 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 1515 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 1516 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 9103)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 1518 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 18229)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 1520 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 1521 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 1522 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 54829)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 1524 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 6101)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 1526 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 1527 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 1528 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 36697)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 1530 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 9187)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 1532 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 1533 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 1534 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 12281)⟩
end Erdos203Work.SmallBound
