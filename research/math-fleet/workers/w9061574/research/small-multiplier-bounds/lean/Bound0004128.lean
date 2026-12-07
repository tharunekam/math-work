import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0004128 (j : Fin 96) (h : (4128+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(4128+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 4128 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 49549)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 4130 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 4131 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 4132 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 24799)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 4134 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 66161)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 4136 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 4137 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 4138 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 33113)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 4140 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 24847)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 4142 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 4143 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 4144 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 8291)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 4146 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 99529)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 4148 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 4149 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 4150 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 24907)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 4152 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 24919)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 4154 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 4155 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 4156 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 24943)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 4158 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 99817)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 4160 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 4161 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 4162 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 24979)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 4164 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 16661)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 4166 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 4167 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 4168 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 33353)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 4170 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 50053)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 4172 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 4173 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 4174 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 50101)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 4176 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 150373)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 4178 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 4179 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 4180 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 8363)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 4182 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 100393)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 4184 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 4185 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 4186 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 75367)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 4188 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 75403)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 4190 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 4191 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 4192 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 8387)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 4194 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 25171)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 4196 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 4197 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 4198 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 75583)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 4200 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 67217)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 4202 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 4203 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 4204 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 33641)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 4206 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 16829)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 4208 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 4209 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 4210 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 8423)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 4212 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 67409)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 4214 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 4215 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 4216 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 25303)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 4218 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 227827)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 4220 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 4221 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 4222 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 8447)⟩
end Erdos203Work.SmallBound
