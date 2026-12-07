import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0031104 (j : Fin 96) (h : (31104+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(31104+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 31104 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 2239561)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 31106 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 31107 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 31108 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 62219)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 31110 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 1493329)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 31112 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 31113 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 31114 6) h)
  · exact ⟨7,0,(by norm_num1 : Nat.Prime 3982721)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 31116 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 497873)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 31118 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 31119 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 31120 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 186727)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 31122 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 124493)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 31124 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 31125 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 31126 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 186763)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 31128 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 1680967)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 31130 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 31131 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 31132 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 186799)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 31134 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 124541)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 31136 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 31137 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 31138 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 373669)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 31140 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 373693)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 31142 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 31143 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 31144 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 186871)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 31146 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 186883)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 31148 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 31149 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 31150 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 62303)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 31152 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 373837)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 31154 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 31155 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 31156 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 249257)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 31158 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 373909)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 31160 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 31161 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 31162 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 62327)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 31164 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 373981)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 31166 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 31167 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 31168 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 374029)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 31170 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 187027)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 31172 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 31173 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 31174 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 62351)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 31176 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 498833)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 31178 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 31179 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 31180 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 249449)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 31182 6) h)
  · exact ⟨6,0,(by norm_num1 : Nat.Prime 1995713)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 31184 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 31185 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 31186 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 187123)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 31188 6) h)
  · exact ⟨6,0,(by norm_num1 : Nat.Prime 1996097)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 31190 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 31191 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 31192 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 374317)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 31194 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 124781)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 31196 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 31197 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 31198 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 249593)⟩
end Erdos203Work.SmallBound
