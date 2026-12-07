import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0040128 (j : Fin 96) (h : (40128+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(40128+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 40128 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 481549)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 40130 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 40131 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 40132 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 1444789)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 40134 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 160541)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 40136 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 40137 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 40138 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 80279)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 40140 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 481693)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 40142 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 40143 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 40144 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 722611)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 40146 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 240883)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 40148 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 40149 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 40150 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 481813)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 40152 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 481837)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 40154 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 40155 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 40156 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 240943)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 40158 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 160637)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 40160 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 40161 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 40162 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 963913)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 40164 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 722971)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 40166 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 40167 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 40168 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 482029)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 40170 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 241027)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 40172 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 40173 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 40174 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 241051)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 40176 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 160709)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 40178 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 40179 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 40180 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 80363)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 40182 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 2169883)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 40184 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 40185 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 40186 6) h)
  · exact ⟨2,3,(by norm_num1 : Nat.Prime 4340197)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 40188 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 160757)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 40190 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 40191 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 40192 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 80387)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 40194 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 160781)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 40196 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 40197 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 40198 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 321593)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 40200 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 241207)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 40202 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 40203 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 40204 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 1286561)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 40206 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 160829)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 40208 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 40209 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 40210 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 723799)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 40212 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 965113)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 40214 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 40215 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 40216 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 241303)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 40218 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 160877)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 40220 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 40221 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 40222 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 80447)⟩
end Erdos203Work.SmallBound
