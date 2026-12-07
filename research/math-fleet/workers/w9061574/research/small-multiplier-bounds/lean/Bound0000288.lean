import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0000288 (j : Fin 96) (h : (288+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(288+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 288 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 3469)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 290 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 291 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 292 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 587)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 294 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 1181)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 296 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 297 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 298 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 599)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 300 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 3613)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 302 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 303 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 304 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 1831)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 306 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 1229)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 308 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 309 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 310 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 1867)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 312 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 1879)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 314 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 315 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 316 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 15217)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 318 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 1277)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 320 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 321 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 322 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 647)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 324 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 1301)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 326 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 327 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 328 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 659)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 330 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 1987)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 332 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 333 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 334 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 2011)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 336 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 5393)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 338 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 339 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 340 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 683)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 342 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 1373)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 344 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 345 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 346 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 2083)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 348 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 8377)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 350 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 351 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 352 6) h)
  · exact ⟨5,1,(by norm_num1 : Nat.Prime 33889)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 354 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 2131)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 356 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 357 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 358 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 719)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 360 6) h)
  · exact ⟨6,1,(by norm_num1 : Nat.Prime 69313)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 362 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 363 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 364 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 6571)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 366 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 2203)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 368 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 369 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 370 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 743)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 372 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 1493)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 374 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 375 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 376 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 9049)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 378 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 4549)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 380 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 381 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 382 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 4597)⟩
end Erdos203Work.SmallBound
