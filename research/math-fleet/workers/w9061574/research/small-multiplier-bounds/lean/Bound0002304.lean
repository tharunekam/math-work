import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0002304 (j : Fin 96) (h : (2304+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(2304+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 2304 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 9221)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 2306 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 2307 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 2308 6) h)
  · exact ⟨7,0,(by norm_num1 : Nat.Prime 295553)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 2310 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 27733)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 2312 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 2313 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 2314 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 18521)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 2316 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 13903)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 2318 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 2319 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 2320 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 4643)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 2322 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 9293)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 2324 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 2325 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 2326 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 13963)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 2328 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 55897)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 2330 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 2331 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 2332 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 13999)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 2334 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 9341)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 2336 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 2337 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 2338 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 4679)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 2340 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 42139)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 2342 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 2343 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 2344 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 4691)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 2346 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 14083)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 2348 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 2349 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 2350 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 4703)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 2352 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 9413)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 2354 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 2355 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 2356 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 14143)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 2358 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 9437)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 2360 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 2361 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 2362 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 56713)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 2364 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 9461)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 2366 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 2367 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 2368 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 28429)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 2370 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 113809)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 2372 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 2373 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 2374 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 4751)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 2376 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 42787)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 2378 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 2379 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 2380 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 28573)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 2382 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 9533)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 2384 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 2385 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 2386 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 14323)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 2388 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 28669)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 2390 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 2391 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 2392 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 4787)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 2394 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 38321)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 2396 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 2397 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 2398 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 4799)⟩
end Erdos203Work.SmallBound
