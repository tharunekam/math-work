import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0047232 (j : Fin 96) (h : (47232+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(47232+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 47232 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 188933)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 47234 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 47235 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 47236 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1133689)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 47238 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 188957)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 47240 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 47241 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 47242 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 1700749)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 47244 6) h)
  · exact ⟨6,0,(by norm_num1 : Nat.Prime 3023681)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 47246 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 47247 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 47248 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 3401929)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 47250 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 567013)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 47252 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 47253 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 47254 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 378041)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 47256 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1134169)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 47258 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 47259 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 47260 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 378089)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 47262 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 283579)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 47264 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 47265 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 47266 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 378137)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 47268 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 2552527)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 47270 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 47271 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 47272 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 94547)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 47274 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 850951)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 47276 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 47277 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 47278 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 94559)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 47280 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 283687)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 47282 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 47283 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 47284 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 851131)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 47286 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 189149)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 47288 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 47289 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 47290 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 94583)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 47292 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 756689)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 47294 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 47295 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 47296 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1135129)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 47298 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 3405529)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 47300 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 47301 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 47302 6) h)
  · exact ⟨1,4,(by norm_num1 : Nat.Prime 7663087)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 47304 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 283831)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 47306 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 47307 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 47308 6) h)
  · exact ⟨7,1,(by norm_num1 : Nat.Prime 18166657)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 47310 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 2270929)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 47312 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 47313 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 47314 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 851671)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 47316 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 1703413)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 47318 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 47319 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 47320 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 378569)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 47322 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 567877)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 47324 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 47325 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 47326 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 1703773)⟩
end Erdos203Work.SmallBound
