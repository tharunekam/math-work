import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0010176 (j : Fin 96) (h : (10176+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(10176+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 10176 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 40709)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 10178 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 10179 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 10180 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 122173)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 10182 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 61099)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 10184 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 10185 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 10186 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 366733)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 10188 6) h)
  · exact ⟨4,2,(by norm_num1 : Nat.Prime 1467217)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 10190 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 10191 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 10192 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 244633)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 10194 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 183511)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 10196 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 10197 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 10198 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 20399)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 10200 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 734473)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 10202 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 10203 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 10204 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 20411)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 10206 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 40829)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 10208 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 10209 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 10210 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 81689)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 10212 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 40853)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 10214 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 10215 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 10216 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 81737)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 10218 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 183943)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 10220 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 10221 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 10222 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 61339)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 10224 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 122701)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 10226 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 10227 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 10228 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 490993)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 10230 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 163697)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 10232 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 10233 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 10234 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 184231)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 10236 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 40949)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 10238 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 10239 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 10240 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 20483)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 10242 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 40973)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 10244 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 10245 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 10246 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 61483)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 10248 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 245977)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 10250 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 10251 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 10252 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 20507)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 10254 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 246121)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 10256 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 10257 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 10258 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 82073)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 10260 6) h)
  · exact ⟨5,1,(by norm_num1 : Nat.Prime 985057)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 10262 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 10263 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 10264 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 246361)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 10266 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 61603)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 10268 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 10269 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 10270 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 20543)⟩
end Erdos203Work.SmallBound
