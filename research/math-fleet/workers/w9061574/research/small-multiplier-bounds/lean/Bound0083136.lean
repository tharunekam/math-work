import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0083136 (j : Fin 96) (h : (83136+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(83136+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 83136 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1995289)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 83138 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 83139 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 83140 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 997693)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 83142 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 332573)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 83144 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 83145 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 83146 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 665177)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 83148 6) h)
  · exact ⟨2,3,(by norm_num1 : Nat.Prime 8980093)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 83150 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 83151 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 83152 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 4490263)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 83154 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 498931)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 83156 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 83157 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 83158 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 166319)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 83160 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 997933)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 83162 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 83163 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 83164 6) h)
  · exact ⟨5,1,(by norm_num1 : Nat.Prime 7983841)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 83166 6) h)
  · exact ⟨2,3,(by norm_num1 : Nat.Prime 8982037)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 83168 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 83169 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 83170 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 499027)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 83172 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 499039)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 83174 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 83175 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 83176 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 499063)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 83178 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1996297)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 83180 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 83181 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 83182 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 499099)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 83184 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1330961)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 83186 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 83187 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 83188 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 5989609)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 83190 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1497439)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 83192 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 83193 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 83194 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1497511)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 83196 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 499183)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 83198 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 83199 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 83200 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 166403)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 83202 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1331249)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 83204 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 83205 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 83206 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 4493179)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 83208 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 332837)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 83210 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 83211 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 83212 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 2995669)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 83214 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1997161)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 83216 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 83217 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 83218 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 998629)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 83220 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 499327)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 83222 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 83223 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 83224 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 665801)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 83226 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 499363)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 83228 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 83229 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 83230 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 2663393)⟩
end Erdos203Work.SmallBound
