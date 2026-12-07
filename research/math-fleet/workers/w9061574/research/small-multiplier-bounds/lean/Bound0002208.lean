import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0002208 (j : Fin 96) (h : (2208+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(2208+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 2208 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 8837)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 2210 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 2211 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 2212 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 26557)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 2214 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 8861)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 2216 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 2217 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 2218 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 119827)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 2220 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 13327)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 2222 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 2223 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 2224 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 4451)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 2226 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 40087)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 2228 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 2229 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 2230 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 4463)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 2232 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 8933)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 2234 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 2235 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 2236 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 107377)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 2238 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 107473)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 2240 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 2241 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 2242 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 71777)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 2244 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 53881)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 2246 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 2247 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 2248 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 40483)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 2250 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 36017)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 2252 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 2253 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 2254 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 18041)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 2256 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 9029)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 2258 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 2259 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 2260 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 4523)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 2262 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 36209)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 2264 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 2265 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 2266 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 54409)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 2268 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 122527)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 2270 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 2271 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 2272 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 4547)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 2274 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 54601)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 2276 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 2277 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 2278 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 18233)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 2280 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 13687)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 2282 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 2283 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 2284 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 13711)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 2286 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 13723)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 2288 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 2289 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 2290 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 4583)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 2292 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 9173)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 2294 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 2295 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 2296 6) h)
  · exact ⟨5,1,(by norm_num1 : Nat.Prime 220513)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 2298 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 124147)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 2300 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 2301 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 2302 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 124363)⟩
end Erdos203Work.SmallBound
