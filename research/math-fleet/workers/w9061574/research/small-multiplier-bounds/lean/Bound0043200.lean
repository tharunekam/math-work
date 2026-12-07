import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0043200 (j : Fin 96) (h : (43200+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(43200+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 43200 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 777619)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 43202 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 43203 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 43204 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1036921)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 43206 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 172829)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 43208 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 43209 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 43210 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 86423)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 43212 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 172853)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 43214 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 43215 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 43216 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 2074417)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 43218 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 172877)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 43220 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 43221 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 43222 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 259339)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 43224 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 778051)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 43226 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 43227 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 43228 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 778123)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 43230 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 259387)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 43232 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 43233 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 43234 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 259411)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 43236 6) h)
  · exact ⟨5,1,(by norm_num1 : Nat.Prime 4150753)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 43238 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 43239 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 43240 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 518893)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 43242 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 172973)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 43244 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 43245 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 43246 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1037929)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 43248 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 518989)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 43250 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 43251 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 43252 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 519037)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 43254 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 173021)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 43256 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 43257 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 43258 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 778663)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 43260 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 778699)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 43262 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 43263 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 43264 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 86531)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 43266 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 259603)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 43268 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 43269 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 43270 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 259627)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 43272 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 259639)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 43274 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 43275 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 43276 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 346217)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 43278 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 519349)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 43280 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 43281 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 43282 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 1385057)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 43284 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 173141)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 43286 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 43287 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 43288 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 86579)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 43290 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 779239)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 43292 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 43293 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 43294 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 259771)⟩
end Erdos203Work.SmallBound
