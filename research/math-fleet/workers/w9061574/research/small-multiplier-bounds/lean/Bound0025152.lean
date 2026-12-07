import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0025152 (j : Fin 96) (h : (25152+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(25152+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 25152 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 100613)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 25154 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 25155 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 25156 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 603769)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 25158 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 603817)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 25160 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 25161 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 25162 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 150979)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 25164 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 150991)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 25166 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 25167 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 25168 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 604057)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 25170 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 151027)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 25172 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 25173 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 25174 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 151051)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 25176 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 604249)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 25178 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 25179 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 25180 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 50363)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 25182 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 100733)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 25184 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 25185 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 25186 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 201497)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 25188 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 1209073)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 25190 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 25191 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 25192 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 50387)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 25194 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 151171)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 25196 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 25197 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 25198 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 806369)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 25200 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 907237)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 25202 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 25203 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 25204 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 50411)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 25206 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 100829)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 25208 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 25209 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 25210 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 50423)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 25212 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 100853)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 25214 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 25215 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 25216 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 151303)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 25218 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 302629)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 25220 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 25221 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 25222 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 151339)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 25224 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 605401)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 25226 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 25227 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 25228 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 50459)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 25230 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 454159)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 25232 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 25233 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 25234 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 201881)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 25236 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 151423)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 25238 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 25239 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 25240 6) h)
  · exact ⟨5,1,(by norm_num1 : Nat.Prime 2423137)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 25242 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 403889)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 25244 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 25245 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 25246 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 151483)⟩
end Erdos203Work.SmallBound
