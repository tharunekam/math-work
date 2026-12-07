import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0084288 (j : Fin 96) (h : (84288+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(84288+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 84288 6) h)
  · exact ⟨6,0,(by norm_num1 : Nat.Prime 5394497)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 84290 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 84291 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 84292 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 505759)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 84294 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1517311)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 84296 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 84297 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 84298 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 168599)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 84300 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 6069673)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 84302 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 84303 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 84304 6) h)
  · exact ⟨6,1,(by norm_num1 : Nat.Prime 16186561)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 84306 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1348913)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 84308 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 84309 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 84310 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 505867)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 84312 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 4552903)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 84314 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 84315 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 84316 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 674537)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 84318 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 337277)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 84320 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 84321 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 84322 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 2023753)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 84324 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 337301)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 84326 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 84327 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 84328 6) h)
  · exact ⟨4,3,(by norm_num1 : Nat.Prime 36430129)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 84330 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1011973)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 84332 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 84333 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 84334 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 2698721)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 84336 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 337349)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 84338 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 84339 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 84340 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 506047)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 84342 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 3036349)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 84344 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 84345 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 84346 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 506083)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 84348 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 337397)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 84350 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 84351 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 84352 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 506119)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 84354 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 506131)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 84356 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 84357 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 84358 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 168719)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 84360 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 4049329)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 84362 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 84363 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 84364 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 168731)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 84366 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 3037213)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 84368 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 84369 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 84370 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 168743)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 84372 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 3037429)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 84374 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 84375 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 84376 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 506263)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 84378 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 337517)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 84380 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 84381 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 84382 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1012597)⟩
end Erdos203Work.SmallBound
