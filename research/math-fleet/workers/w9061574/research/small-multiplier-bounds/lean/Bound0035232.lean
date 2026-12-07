import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0035232 (j : Fin 96) (h : (35232+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(35232+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 35232 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 422797)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 35234 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 35235 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 35236 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 634267)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 35238 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 422869)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 35240 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 35241 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 35242 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 70487)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 35244 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 845881)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 35246 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 35247 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 35248 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 281993)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 35250 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 211507)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 35252 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 35253 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 35254 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 423061)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 35256 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 211543)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 35258 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 35259 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 35260 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 282089)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 35262 6) h)
  · exact ⟨4,2,(by norm_num1 : Nat.Prime 5077873)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 35264 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 35265 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 35266 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 634807)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 35268 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 423229)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 35270 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 35271 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 35272 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 211639)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 35274 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 141101)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 35276 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 35277 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 35278 6) h)
  · exact ⟨2,3,(by norm_num1 : Nat.Prime 3810133)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 35280 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 564497)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 35282 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 35283 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 35284 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 70571)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 35286 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 211723)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 35288 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 35289 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 35290 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 70583)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 35292 6) h)
  · exact ⟨4,2,(by norm_num1 : Nat.Prime 5082193)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 35294 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 35295 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 35296 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 282377)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 35298 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 1694353)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 35300 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 35301 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 35302 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 70607)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 35304 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 141221)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 35306 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 35307 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 35308 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 70619)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 35310 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 211867)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 35312 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 35313 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 35314 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 211891)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 35316 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 141269)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 35318 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 35319 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 35320 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 211927)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 35322 6) h)
  · exact ⟨6,0,(by norm_num1 : Nat.Prime 2260673)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 35324 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 35325 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 35326 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 282617)⟩
end Erdos203Work.SmallBound
