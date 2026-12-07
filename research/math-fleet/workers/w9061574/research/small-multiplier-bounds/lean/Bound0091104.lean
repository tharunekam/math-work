import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0091104 (j : Fin 96) (h : (91104+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(91104+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 91104 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 546631)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 91106 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 91107 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 91108 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 728873)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 91110 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1639999)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 91112 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 91113 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 91114 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 546691)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 91116 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1457873)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 91118 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 91119 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 91120 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 182243)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 91122 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 546739)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 91124 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 91125 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 91126 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 2187049)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 91128 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1640323)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 91130 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 91131 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 91132 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 2187193)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 91134 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 364541)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 91136 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 91137 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 91138 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 182279)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 91140 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1458257)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 91142 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 91143 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 91144 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 4374961)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 91146 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 2187529)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 91148 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 91149 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 91150 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 4375249)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 91152 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 546919)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 91154 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 91155 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 91156 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 546943)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 91158 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 2187817)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 91160 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 91161 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 91162 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1093957)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 91164 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1458641)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 91166 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 91167 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 91168 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 182339)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 91170 6) h)
  · exact ⟨5,1,(by norm_num1 : Nat.Prime 8752417)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 91172 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 91173 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 91174 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1094101)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 91176 6) h)
  · exact ⟨6,0,(by norm_num1 : Nat.Prime 5835329)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 91178 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 91179 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 91180 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 547087)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 91182 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 4923883)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 91184 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 91185 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 91186 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 729497)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 91188 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1641403)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 91190 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 91191 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 91192 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 182387)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 91194 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 547171)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 91196 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 91197 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 91198 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1641583)⟩
end Erdos203Work.SmallBound
