import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0088128 (j : Fin 96) (h : (88128+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(88128+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 88128 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 2115097)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 88130 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 88131 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 88132 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 528799)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 88134 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 528811)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 88136 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 88137 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 88138 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 705113)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 88140 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1410257)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 88142 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 88143 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 88144 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 705161)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 88146 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 352589)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 88148 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 88149 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 88150 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 176303)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 88152 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1410449)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 88154 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 88155 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 88156 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 4231537)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 88158 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 352637)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 88160 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 88161 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 88162 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 176327)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 88164 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 352661)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 88166 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 88167 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 88168 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 4232113)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 88170 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 529027)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 88172 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 88173 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 88174 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 529051)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 88176 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1410833)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 88178 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 88179 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 88180 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 3174517)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 88182 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 2116393)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 88184 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 88185 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 88186 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 4762099)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 88188 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 352757)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 88190 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 88191 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 88192 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 2116633)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 88194 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1058341)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 88196 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 88197 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 88198 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1058389)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 88200 6) h)
  · exact ⟨5,1,(by norm_num1 : Nat.Prime 8467297)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 88202 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 88203 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 88204 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1058461)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 88206 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1411313)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 88208 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 88209 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 88210 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 705689)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 88212 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 352853)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 88214 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 88215 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 88216 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 705737)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 88218 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 6351769)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 88220 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 88221 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 88222 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1058677)⟩
end Erdos203Work.SmallBound
