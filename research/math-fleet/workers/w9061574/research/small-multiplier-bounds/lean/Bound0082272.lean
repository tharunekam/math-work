import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0082272 (j : Fin 96) (h : (82272+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(82272+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 82272 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 4442743)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 82274 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 82275 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 82276 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1974649)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 82278 6) h)
  · exact ⟨2,3,(by norm_num1 : Nat.Prime 8886133)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 82280 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 82281 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 82282 6) h)
  · exact ⟨1,4,(by norm_num1 : Nat.Prime 13329847)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 82284 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 493711)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 82286 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 82287 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 82288 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1974937)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 82290 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 493747)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 82292 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 82293 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 82294 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 987541)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 82296 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 2962693)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 82298 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 82299 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 82300 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 493807)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 82302 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 5925817)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 82304 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 82305 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 82306 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1481527)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 82308 6) h)
  · exact ⟨7,1,(by norm_num1 : Nat.Prime 31606657)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 82310 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 82311 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 82312 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 164627)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 82314 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1481671)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 82316 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 82317 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 82318 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1481743)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 82320 6) h)
  · exact ⟨2,3,(by norm_num1 : Nat.Prime 8890669)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 82322 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 82323 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 82324 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 658601)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 82326 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 329309)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 82328 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 82329 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 82330 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 164663)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 82332 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 329333)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 82334 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 82335 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 82336 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 494023)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 82338 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 988069)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 82340 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 82341 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 82342 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 2964349)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 82344 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1317521)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 82346 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 82347 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 82348 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 5929129)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 82350 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 494107)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 82352 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 82353 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 82354 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 658841)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 82356 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1317713)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 82358 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 82359 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 82360 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 494167)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 82362 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 988357)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 82364 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 82365 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 82366 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1976809)⟩
end Erdos203Work.SmallBound
