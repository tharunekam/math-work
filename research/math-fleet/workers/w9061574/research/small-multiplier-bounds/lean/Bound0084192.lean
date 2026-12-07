import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0084192 (j : Fin 96) (h : (84192+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(84192+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 84192 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 336773)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 84194 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 84195 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 84196 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 2020729)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 84198 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1515583)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 84200 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 84201 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 84202 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 4546963)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 84204 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 505231)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 84206 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 84207 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 84208 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1010509)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 84210 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1347377)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 84212 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 84213 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 84214 6) h)
  · exact ⟨5,1,(by norm_num1 : Nat.Prime 8084641)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 84216 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1347473)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 84218 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 84219 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 84220 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 505327)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 84222 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 505339)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 84224 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 84225 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 84226 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 673817)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 84228 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1010749)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 84230 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 84231 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 84232 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 505399)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 84234 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 505411)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 84236 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 84237 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 84238 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 2021737)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 84240 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 505447)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 84242 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 84243 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 84244 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 168491)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 84246 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 336989)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 84248 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 84249 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 84250 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1011013)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 84252 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 337013)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 84254 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 84255 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 84256 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 674057)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 84258 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1516663)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 84260 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 84261 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 84262 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 168527)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 84264 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1516771)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 84266 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 84267 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 84268 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1011229)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 84270 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 3033757)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 84272 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 84273 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 84274 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1516951)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 84276 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 505663)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 84278 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 84279 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 84280 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 674249)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 84282 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1011397)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 84284 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 84285 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 84286 6) h)
  · exact ⟨5,1,(by norm_num1 : Nat.Prime 8091553)⟩
end Erdos203Work.SmallBound
