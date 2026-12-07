import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0020256 (j : Fin 96) (h : (20256+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(20256+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 20256 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 324113)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 20258 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 20259 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 20260 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 364699)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 20262 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 121579)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 20264 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 20265 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 20266 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 729613)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 20268 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 81077)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 20270 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 20271 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 20272 6) h)
  · exact ⟨5,1,(by norm_num1 : Nat.Prime 1946209)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 20274 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 81101)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 20276 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 20277 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 20278 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 40559)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 20280 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 121687)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 20282 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 20283 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 20284 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 121711)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 20286 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 324593)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 20288 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 20289 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 20290 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 40583)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 20292 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 81173)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 20294 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 20295 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 20296 6) h)
  · exact ⟨2,3,(by norm_num1 : Nat.Prime 2192077)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 20298 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 81197)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 20300 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 20301 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 20302 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 649697)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 20304 6) h)
  · exact ⟨2,3,(by norm_num1 : Nat.Prime 2192941)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 20306 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 20307 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 20308 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 162473)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 20310 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 121867)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 20312 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 20313 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 20314 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 243781)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 20316 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 731413)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 20318 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 20319 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 20320 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 365779)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 20322 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 81293)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 20324 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 20325 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 20326 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 121963)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 20328 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 487897)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 20330 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 20331 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 20332 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 1097983)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 20334 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 122011)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 20336 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 20337 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 20338 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 162713)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 20340 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 366139)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 20342 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 20343 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 20344 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 244141)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 20346 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 488329)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 20348 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 20349 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 20350 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 976849)⟩
end Erdos203Work.SmallBound
