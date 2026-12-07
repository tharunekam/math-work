import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0060192 (j : Fin 96) (h : (60192+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(60192+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 60192 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 361159)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 60194 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 60195 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 60196 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 361183)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 60198 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 240797)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 60200 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 60201 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 60202 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 361219)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 60204 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 2889841)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 60206 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 60207 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 60208 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 481673)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 60210 6) h)
  · exact ⟨3,4,(by norm_num1 : Nat.Prime 39016729)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 60212 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 60213 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 60214 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 120431)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 60216 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 240869)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 60218 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 60219 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 60220 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 361327)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 60222 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 240893)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 60224 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 60225 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 60226 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 361363)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 60228 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 722749)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 60230 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 60231 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 60232 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 722797)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 60234 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 361411)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 60236 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 60237 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 60238 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 4337209)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 60240 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 361447)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 60242 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 60243 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 60244 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 2891761)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 60246 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1445929)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 60248 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 60249 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 60250 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 120503)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 60252 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 241013)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 60254 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 60255 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 60256 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1084627)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 60258 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 241037)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 60260 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 60261 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 60262 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 723157)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 60264 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 241061)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 60266 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 60267 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 60268 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 120539)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 60270 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 2169757)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 60272 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 60273 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 60274 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 120551)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 60276 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 361663)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 60278 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 60279 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 60280 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 120563)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 60282 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 3255283)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 60284 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 60285 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 60286 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 361723)⟩
end Erdos203Work.SmallBound
