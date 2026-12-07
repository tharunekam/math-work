import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0027264 (j : Fin 96) (h : (27264+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(27264+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 27264 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 490771)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 27266 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 27267 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 27268 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 54539)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 27270 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 163627)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 27272 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 27273 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 27274 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 490951)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 27276 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 1472959)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 27278 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 27279 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 27280 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 54563)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 27282 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 109133)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 27284 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 27285 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 27286 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 491167)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 27288 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 327469)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 27290 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 27291 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 27292 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 327517)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 27294 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 163771)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 27296 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 27297 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 27298 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 873569)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 27300 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 1965673)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 27302 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 27303 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 27304 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 327661)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 27306 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 109229)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 27308 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 27309 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 27310 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 54623)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 27312 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 109253)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 27314 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 27315 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 27316 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 491707)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 27318 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 327829)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 27320 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 27321 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 27322 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 54647)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 27324 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 437201)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 27326 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 27327 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 27328 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 491923)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 27330 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 163987)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 27332 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 27333 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 27334 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 164011)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 27336 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 164023)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 27338 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 27339 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 27340 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 328093)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 27342 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 984349)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 27344 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 27345 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 27346 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 656329)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 27348 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 109397)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 27350 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 27351 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 27352 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 875297)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 27354 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 437681)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 27356 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 27357 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 27358 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 218873)⟩
end Erdos203Work.SmallBound
