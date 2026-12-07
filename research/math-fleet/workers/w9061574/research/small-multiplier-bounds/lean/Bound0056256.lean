import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0056256 (j : Fin 96) (h : (56256+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(56256+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 56256 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 337543)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 56258 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 56259 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 56260 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 675133)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 56262 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1350313)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 56264 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 56265 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 56266 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 450137)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 56268 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 225077)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 56270 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 56271 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 56272 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 337639)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 56274 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 337651)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 56276 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 56277 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 56278 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 112559)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 56280 6) h)
  · exact ⟨5,1,(by norm_num1 : Nat.Prime 5402977)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 56282 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 56283 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 56284 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 112571)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 56286 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 225149)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 56288 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 56289 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 56290 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 112583)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 56292 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 337759)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 56294 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 56295 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 56296 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 450377)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 56298 6) h)
  · exact ⟨5,2,(by norm_num1 : Nat.Prime 16214113)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 56300 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 56301 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 56302 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 2026909)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 56304 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 225221)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 56306 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 56307 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 56308 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 450473)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 56310 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 337867)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 56312 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 56313 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 56314 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 337891)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 56316 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 337903)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 56318 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 56319 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 56320 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 112643)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 56322 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 675877)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 56324 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 56325 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 56326 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 450617)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 56328 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1013923)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 56330 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 56331 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 56332 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 337999)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 56334 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 225341)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 56336 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 56337 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 56338 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 676069)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 56340 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 901457)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 56342 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 56343 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 56344 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 112691)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 56346 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 2028493)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 56348 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 56349 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 56350 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 450809)⟩
end Erdos203Work.SmallBound
