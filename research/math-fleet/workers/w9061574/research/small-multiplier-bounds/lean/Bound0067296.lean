import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0067296 (j : Fin 96) (h : (67296+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(67296+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 67296 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 269189)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 67298 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 67299 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 67300 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 807613)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 67302 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 807637)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 67304 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 67305 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 67306 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 538457)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 67308 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 269237)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 67310 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 67311 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 67312 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 807757)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 67314 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 3635011)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 67316 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 67317 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 67318 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 134639)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 67320 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1211779)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 67322 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 67323 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 67324 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 403951)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 67326 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1077233)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 67328 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 67329 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 67330 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 538649)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 67332 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 269333)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 67334 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 67335 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 67336 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 538697)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 67338 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1212103)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 67340 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 67341 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 67342 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 2424349)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 67344 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1616281)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 67346 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 67347 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 67348 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 134699)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 67350 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1212319)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 67352 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 67353 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 67354 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 538841)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 67356 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 269429)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 67358 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 67359 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 67360 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 404167)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 67362 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 2425069)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 67364 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 67365 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 67366 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1616809)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 67368 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 3637927)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 67370 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 67371 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 67372 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 2425429)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 67374 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 404251)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 67376 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 67377 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 67378 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 3234193)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 67380 6) h)
  · exact ⟨5,1,(by norm_num1 : Nat.Prime 6468577)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 67382 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 67383 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 67384 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1212931)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 67386 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 404323)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 67388 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 67389 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 67390 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 539129)⟩
end Erdos203Work.SmallBound
