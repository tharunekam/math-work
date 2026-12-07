import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0018144 (j : Fin 96) (h : (18144+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(18144+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 18144 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 326611)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 18146 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 18147 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 18148 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 36299)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 18150 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 108907)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 18152 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 18153 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 18154 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 1307161)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 18156 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 108943)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 18158 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 18159 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 18160 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 108967)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 18162 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 435913)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 18164 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 18165 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 18166 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 327007)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 18168 6) h)
  · exact ⟨6,1,(by norm_num1 : Nat.Prime 3488449)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 18170 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 18171 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 18172 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 218077)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 18174 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 72701)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 18176 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 18177 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 18178 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 145433)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 18180 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 290897)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 18182 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 18183 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 18184 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 109111)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 18186 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 290993)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 18188 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 18189 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 18190 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 36383)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 18192 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 109159)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 18194 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 18195 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 18196 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 145577)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 18198 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 72797)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 18200 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 18201 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 18202 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 218437)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 18204 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 218461)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 18206 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 18207 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 18208 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 218509)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 18210 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 109267)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 18212 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 18213 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 18214 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 145721)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 18216 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 72869)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 18218 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 18219 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 18220 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 327979)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 18222 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 72893)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 18224 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 18225 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 18226 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 109363)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 18228 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 218749)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 18230 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 18231 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 18232 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 36467)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 18234 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 437641)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 18236 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 18237 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 18238 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 36479)⟩
end Erdos203Work.SmallBound
