import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0020160 (j : Fin 96) (h : (20160+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(20160+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 20160 6) h)
  · exact ⟨2,3,(by norm_num1 : Nat.Prime 2177389)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 20162 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 20163 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 20164 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 241981)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 20166 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 80669)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 20168 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 20169 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 20170 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 40343)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 20172 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 121039)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 20174 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 20175 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 20176 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 121063)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 20178 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 968593)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 20180 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 20181 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 20182 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 242197)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 20184 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 1453321)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 20186 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 20187 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 20188 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 363403)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 20190 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 363439)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 20192 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 20193 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 20194 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 121171)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 20196 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 80789)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 20198 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 20199 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 20200 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 242413)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 20202 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 323249)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 20204 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 20205 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 20206 6) h)
  · exact ⟨7,0,(by norm_num1 : Nat.Prime 2586497)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 20208 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 242509)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 20210 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 20211 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 20212 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 40427)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 20214 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 121291)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 20216 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 20217 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 20218 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 161753)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 20220 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 121327)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 20222 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 20223 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 20224 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 121351)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 20226 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 80909)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 20228 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 20229 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 20230 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 242773)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 20232 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 80933)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 20234 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 20235 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 20236 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 364267)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 20238 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 364303)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 20240 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 20241 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 20242 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 40487)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 20244 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 364411)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 20246 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 20247 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 20248 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 40499)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 20250 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 121507)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 20252 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 20253 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 20254 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 121531)⟩
end Erdos203Work.SmallBound
