import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0096192 (j : Fin 96) (h : (96192+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(96192+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 96192 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 384773)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 96194 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 96195 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 96196 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 769577)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 96198 6) h)
  · exact ⟨2,3,(by norm_num1 : Nat.Prime 10389493)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 96200 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 96201 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 96202 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 192407)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 96204 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 384821)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 96206 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 96207 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 96208 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 769673)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 96210 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 4618129)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 96212 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 96213 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 96214 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 192431)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 96216 6) h)
  · exact ⟨4,2,(by norm_num1 : Nat.Prime 13855249)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 96218 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 96219 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 96220 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 577327)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 96222 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1539569)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 96224 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 96225 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 96226 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 577363)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 96228 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 2309497)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 96230 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 96231 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 96232 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 577399)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 96234 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 384941)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 96236 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 96237 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 96238 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 2309737)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 96240 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1154893)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 96242 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 96243 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 96244 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 577471)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 96246 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 577483)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 96248 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 96249 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 96250 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1732519)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 96252 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 385013)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 96254 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 96255 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 96256 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 770057)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 96258 6) h)
  · exact ⟨5,2,(by norm_num1 : Nat.Prime 27722593)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 96260 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 96261 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 96262 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 5198203)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 96264 6) h)
  · exact ⟨6,0,(by norm_num1 : Nat.Prime 6160961)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 96266 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 96267 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 96268 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 192539)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 96270 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 577627)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 96272 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 96273 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 96274 6) h)
  · exact ⟨6,2,(by norm_num1 : Nat.Prime 55454401)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 96276 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 385109)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 96278 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 96279 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 96280 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1155373)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 96282 6) h)
  · exact ⟨6,0,(by norm_num1 : Nat.Prime 6162113)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 96284 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 96285 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 96286 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 4621777)⟩
end Erdos203Work.SmallBound
