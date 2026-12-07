import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0006144 (j : Fin 96) (h : (6144+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(6144+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 6144 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 36871)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 6146 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 6147 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 6148 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 49193)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 6150 6) h)
  · exact ⟨3,3,(by norm_num1 : Nat.Prime 1328617)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 6152 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 6153 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 6154 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 36931)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 6156 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 36943)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 6158 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 6159 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 6160 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 12323)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 6162 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 36979)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 6164 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 6165 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 6166 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 37003)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 6168 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 24677)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 6170 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 6171 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 6172 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 12347)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 6174 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 74101)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 6176 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 6177 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 6178 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 49433)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 6180 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 37087)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 6182 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 6183 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 6184 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 49481)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 6186 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 24749)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 6188 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 6189 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 6190 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 49529)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 6192 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 37159)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 6194 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 6195 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 6196 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 297457)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 6198 6) h)
  · exact ⟨4,2,(by norm_num1 : Nat.Prime 892657)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 6200 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 6201 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 6202 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 148873)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 6204 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 24821)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 6206 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 6207 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 6208 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 74509)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 6210 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 99377)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 6212 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 6213 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 6214 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 111871)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 6216 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 335719)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 6218 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 6219 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 6220 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 74653)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 6222 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 37339)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 6224 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 6225 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 6226 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 37363)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 6228 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 24917)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 6230 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 6231 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 6232 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 74797)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 6234 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 74821)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 6236 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 6237 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 6238 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 12479)⟩
end Erdos203Work.SmallBound
