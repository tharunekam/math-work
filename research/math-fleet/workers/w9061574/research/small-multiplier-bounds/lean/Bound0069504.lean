import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0069504 (j : Fin 96) (h : (69504+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(69504+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 69504 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1112081)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 69506 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 69507 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 69508 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 2224289)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 69510 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 834133)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 69512 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 69513 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 69514 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 834181)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 69516 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1112273)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 69518 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 69519 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 69520 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 417127)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 69522 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 834277)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 69524 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 69525 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 69526 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1668649)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 69528 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 3337393)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 69530 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 69531 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 69532 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 139067)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 69534 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1112561)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 69536 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 69537 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 69538 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 139079)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 69540 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 2503477)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 69542 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 69543 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 69544 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 139091)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 69546 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 417283)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 69548 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 69549 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 69550 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1251919)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 69552 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 2503909)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 69554 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 69555 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 69556 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 3756079)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 69558 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 278237)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 69560 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 69561 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 69562 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 417379)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 69564 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 278261)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 69566 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 69567 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 69568 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 834829)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 69570 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1113137)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 69572 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 69573 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 69574 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 417451)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 69576 6) h)
  · exact ⟨3,3,(by norm_num1 : Nat.Prime 15028633)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 69578 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 69579 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 69580 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 2226593)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 69582 6) h)
  · exact ⟨1,4,(by norm_num1 : Nat.Prime 11272447)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 69584 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 69585 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 69586 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 417523)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 69588 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 3757807)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 69590 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 69591 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 69592 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 139187)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 69594 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 835141)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 69596 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 69597 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 69598 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 139199)⟩
end Erdos203Work.SmallBound
