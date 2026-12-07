import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0009120 (j : Fin 96) (h : (9120+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(9120+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 9120 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 54727)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 9122 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 9123 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 9124 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 18251)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 9126 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 146033)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 9128 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 9129 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 9130 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 54787)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 9132 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 54799)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 9134 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 9135 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 9136 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 493399)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 9138 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 164503)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 9140 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 9141 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 9142 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 18287)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 9144 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 109741)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 9146 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 9147 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 9148 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 109789)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 9150 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 54907)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 9152 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 9153 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 9154 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 18311)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 9156 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 36629)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 9158 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 9159 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 9160 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 439729)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 9162 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 36653)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 9164 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 9165 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 9166 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 220009)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 9168 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 36677)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 9170 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 9171 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 9172 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 330229)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 9174 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 55051)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 9176 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 9177 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 9178 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 73433)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 9180 6) h)
  · exact ⟨3,3,(by norm_num1 : Nat.Prime 1983097)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 9182 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 9183 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 9184 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 18371)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 9186 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 36749)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 9188 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 9189 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 9190 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 55147)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 9192 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 147089)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 9194 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 9195 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 9196 6) h)
  · exact ⟨5,1,(by norm_num1 : Nat.Prime 882913)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 9198 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 496747)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 9200 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 9201 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 9202 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 55219)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 9204 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 36821)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 9206 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 9207 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 9208 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 73673)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 9210 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 110533)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 9212 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 9213 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 9214 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 55291)⟩
end Erdos203Work.SmallBound
