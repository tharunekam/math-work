import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0049152 (j : Fin 96) (h : (49152+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(49152+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 49152 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 196613)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 49154 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 49155 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 49156 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 393257)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 49158 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 2359633)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 49160 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 49161 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 49162 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 98327)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 49164 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 196661)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 49166 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 49167 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 49168 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1180057)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 49170 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 1770157)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 49172 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 49173 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 49174 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 393401)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 49176 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 196709)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 49178 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 49179 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 49180 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 3541033)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 49182 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 1770589)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 49184 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 49185 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 49186 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 295123)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 49188 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 590269)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 49190 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 49191 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 49192 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 98387)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 49194 6) h)
  · exact ⟨5,1,(by norm_num1 : Nat.Prime 4722721)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 49196 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 49197 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 49198 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 393593)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 49200 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 787217)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 49202 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 49203 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 49204 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 98411)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 49206 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 885727)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 49208 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 49209 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 49210 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 3543193)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 49212 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 196853)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 49214 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 49215 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 49216 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1181209)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 49218 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 885943)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 49220 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 49221 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 49222 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 1575137)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 49224 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 196901)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 49226 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 49227 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 49228 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 98459)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 49230 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 295387)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 49232 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 49233 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 49234 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 295411)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 49236 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 787793)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 49238 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 49239 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 49240 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 393929)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 49242 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 295459)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 49244 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 49245 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 49246 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 393977)⟩
end Erdos203Work.SmallBound
