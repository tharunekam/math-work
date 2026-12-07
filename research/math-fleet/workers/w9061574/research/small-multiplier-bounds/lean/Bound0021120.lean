import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0021120 (j : Fin 96) (h : (21120+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(21120+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 21120 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 380179)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 21122 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 21123 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 21124 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 126751)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 21126 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 84509)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 21128 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 21129 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 21130 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 169049)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 21132 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 84533)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 21134 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 21135 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 21136 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 126823)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 21138 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 380503)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 21140 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 21141 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 21142 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 126859)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 21144 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 253741)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 21146 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 21147 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 21148 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 42299)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 21150 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 761437)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 21152 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 21153 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 21154 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 169241)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 21156 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 84629)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 21158 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 21159 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 21160 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 42323)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 21162 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 84653)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 21164 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 21165 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 21166 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 508009)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 21168 6) h)
  · exact ⟨4,2,(by norm_num1 : Nat.Prime 3048337)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 21170 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 21171 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 21172 6) h)
  · exact ⟨1,4,(by norm_num1 : Nat.Prime 3430027)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 21174 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 84701)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 21176 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 21177 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 21178 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 42359)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 21180 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 1016689)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 21182 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 21183 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 21184 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 1016881)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 21186 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 127123)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 21188 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 21189 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 21190 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 381439)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 21192 6) h)
  · exact ⟨1,5,(by norm_num1 : Nat.Prime 10299799)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 21194 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 21195 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 21196 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 763093)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 21198 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 254389)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 21200 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 21201 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 21202 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 42407)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 21204 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 254461)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 21206 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 21207 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 21208 6) h)
  · exact ⟨2,3,(by norm_num1 : Nat.Prime 2290573)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 21210 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 763597)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 21212 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 21213 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 21214 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 127291)⟩
end Erdos203Work.SmallBound
