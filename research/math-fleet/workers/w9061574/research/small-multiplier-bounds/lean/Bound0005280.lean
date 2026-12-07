import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0005280 (j : Fin 96) (h : (5280+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(5280+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 5280 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 31687)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 5282 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 5283 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 5284 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 42281)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 5286 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 21149)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 5288 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 5289 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 5290 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 63493)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 5292 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 127033)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 5294 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 5295 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 5296 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 254257)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 5298 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 63589)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 5300 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 5301 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 5302 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 10607)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 5304 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 21221)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 5306 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 5307 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 5308 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 42473)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 5310 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 84977)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 5312 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 5313 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 5314 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 10631)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 5316 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 21269)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 5318 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 5319 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 5320 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 42569)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 5322 6) h)
  · exact ⟨6,1,(by norm_num1 : Nat.Prime 1022017)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 5324 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 5325 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 5326 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 31963)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 5328 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 21317)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 5330 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 5331 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 5332 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 10667)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 5334 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 21341)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 5336 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 5337 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 5338 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 288307)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 5340 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 256369)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 5342 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 5343 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 5344 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 10691)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 5346 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 32083)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 5348 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 5349 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 5350 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 171233)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 5352 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 32119)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 5354 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 5355 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 5356 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 32143)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 5358 6) h)
  · exact ⟨4,2,(by norm_num1 : Nat.Prime 771697)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 5360 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 5361 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 5362 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 171617)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 5364 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 32191)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 5366 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 5367 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 5368 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 10739)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 5370 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 64453)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 5372 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 5373 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 5374 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 32251)⟩
end Erdos203Work.SmallBound
