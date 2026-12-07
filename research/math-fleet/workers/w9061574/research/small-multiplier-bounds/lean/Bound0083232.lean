import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0083232 (j : Fin 96) (h : (83232+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(83232+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 83232 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 332933)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 83234 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 83235 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 83236 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 499423)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 83238 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1498303)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 83240 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 83241 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 83242 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 166487)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 83244 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 998941)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 83246 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 83247 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 83248 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 665993)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 83250 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 499507)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 83252 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 83253 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 83254 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 666041)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 83256 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 333029)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 83258 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 83259 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 83260 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 666089)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 83262 6) h)
  · exact ⟨6,0,(by norm_num1 : Nat.Prime 5328833)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 83264 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 83265 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 83266 6) h)
  · exact ⟨4,2,(by norm_num1 : Nat.Prime 11990449)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 83268 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1498843)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 83270 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 83271 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 83272 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 2997829)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 83274 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 333101)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 83276 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 83277 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 83278 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 666233)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 83280 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 499687)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 83282 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 83283 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 83284 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 166571)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 83286 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1499167)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 83288 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 83289 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 83290 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 499747)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 83292 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1999033)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 83294 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 83295 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 83296 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 2998693)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 83298 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 333197)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 83300 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 83301 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 83302 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 499819)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 83304 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 2998981)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 83306 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 83307 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 83308 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 166619)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 83310 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 5998393)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 83312 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 83313 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 83314 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 166631)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 83316 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 333269)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 83318 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 83319 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 83320 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 166643)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 83322 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1333169)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 83324 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 83325 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 83326 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 4499659)⟩
end Erdos203Work.SmallBound
