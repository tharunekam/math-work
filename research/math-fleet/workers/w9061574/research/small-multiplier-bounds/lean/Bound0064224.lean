import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0064224 (j : Fin 96) (h : (64224+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(64224+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 64224 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 256901)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 64226 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 64227 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 64228 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1541497)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 64230 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 3083089)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 64232 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 64233 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 64234 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 513881)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 64236 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1541689)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 64238 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 64239 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 64240 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 128483)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 64242 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 2312749)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 64244 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 64245 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 64246 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 513977)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 64248 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1156483)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 64250 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 64251 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 64252 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 385519)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 64254 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 385531)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 64256 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 64257 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 64258 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 128519)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 64260 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1156699)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 64262 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 64263 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 64264 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 385591)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 64266 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 257069)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 64268 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 64269 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 64270 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 3085009)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 64272 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 257093)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 64274 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 64275 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 64276 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 385663)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 64278 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 771349)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 64280 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 64281 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 64282 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 3471283)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 64284 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 257141)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 64286 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 64287 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 64288 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 514313)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 64290 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 3085969)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 64292 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 64293 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 64294 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 128591)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 64296 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 257189)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 64298 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 64299 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 64300 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 128603)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 64302 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 771637)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 64304 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 64305 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 64306 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 385843)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 64308 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1543417)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 64310 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 64311 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 64312 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1543513)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 64314 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 771781)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 64316 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 64317 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 64318 6) h)
  · exact ⟨5,3,(by norm_num1 : Nat.Prime 55571617)⟩
end Erdos203Work.SmallBound
