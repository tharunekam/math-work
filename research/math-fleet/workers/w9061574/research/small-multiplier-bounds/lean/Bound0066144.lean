import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0066144 (j : Fin 96) (h : (66144+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(66144+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 66144 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 264581)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 66146 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 66147 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 66148 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 132299)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 66150 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 793813)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 66152 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 66153 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 66154 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 396931)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 66156 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 396943)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 66158 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 66159 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 66160 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1190899)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 66162 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 793957)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 66164 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 66165 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 66166 6) h)
  · exact ⟨7,1,(by norm_num1 : Nat.Prime 25408129)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 66168 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 3176113)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 66170 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 66171 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 66172 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 132347)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 66174 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 397051)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 66176 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 66177 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 66178 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 794149)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 66180 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 794173)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 66182 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 66183 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 66184 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 132371)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 66186 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 264749)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 66188 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 66189 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 66190 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 132383)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 66192 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 3574423)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 66194 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 66195 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 66196 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 397183)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 66198 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 794389)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 66200 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 66201 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 66202 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 2118497)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 66204 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1191691)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 66206 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 66207 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 66208 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 529673)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 66210 6) h)
  · exact ⟨2,3,(by norm_num1 : Nat.Prime 7150789)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 66212 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 66213 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 66214 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 3178321)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 66216 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 397303)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 66218 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 66219 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 66220 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 794653)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 66222 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 264893)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 66224 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 66225 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 66226 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 3178897)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 66228 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 794749)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 66230 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 66231 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 66232 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 3576583)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 66234 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1589641)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 66236 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 66237 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 66238 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 3576907)⟩
end Erdos203Work.SmallBound
