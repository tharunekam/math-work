import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0053280 (j : Fin 96) (h : (53280+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(53280+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 53280 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 319687)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 53282 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 53283 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 53284 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 959131)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 53286 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 213149)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 53288 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 53289 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 53290 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 319747)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 53292 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 213173)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 53294 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 53295 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 53296 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 2878039)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 53298 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 639589)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 53300 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 53301 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 53302 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 319819)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 53304 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 319831)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 53306 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 53307 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 53308 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 106619)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 53310 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 2558929)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 53312 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 53313 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 53314 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1279561)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 53316 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1279609)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 53318 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 53319 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 53320 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 319927)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 53322 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1279753)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 53324 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 53325 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 53326 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 959887)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 53328 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 639949)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 53330 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 53331 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 53332 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 639997)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 53334 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 320011)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 53336 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 53337 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 53338 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 640069)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 53340 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 960139)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 53342 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 53343 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 53344 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 426761)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 53346 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 320083)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 53348 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 53349 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 53350 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 106703)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 53352 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 320119)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 53354 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 53355 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 53356 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 320143)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 53358 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 2561233)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 53360 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 53361 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 53362 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 106727)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 53364 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 213461)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 53366 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 53367 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 53368 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 106739)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 53370 6) h)
  · exact ⟨1,4,(by norm_num1 : Nat.Prime 8646103)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 53372 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 53373 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 53374 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 106751)⟩
end Erdos203Work.SmallBound
