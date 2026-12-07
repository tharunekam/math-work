import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0087072 (j : Fin 96) (h : (87072+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(87072+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 87072 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 522439)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 87074 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 87075 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 87076 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 696617)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 87078 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 2089897)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 87080 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 87081 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 87082 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1044997)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 87084 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1045021)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 87086 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 87087 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 87088 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1567603)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 87090 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 4180369)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 87092 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 87093 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 87094 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 2090281)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 87096 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 348389)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 87098 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 87099 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 87100 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 696809)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 87102 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1045237)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 87104 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 87105 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 87106 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 4181137)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 87108 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 348437)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 87110 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 87111 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 87112 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 522679)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 87114 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 348461)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 87116 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 87117 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 87118 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1568143)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 87120 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1393937)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 87122 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 87123 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 87124 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1568251)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 87126 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 522763)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 87128 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 87129 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 87130 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 174263)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 87132 6) h)
  · exact ⟨4,2,(by norm_num1 : Nat.Prime 12547153)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 87134 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 87135 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 87136 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 3136933)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 87138 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1568503)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 87140 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 87141 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 87142 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 6274297)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 87144 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 522871)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 87146 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 87147 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 87148 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 174299)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 87150 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1394417)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 87152 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 87153 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 87154 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 174311)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 87156 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 348629)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 87158 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 87159 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 87160 6) h)
  · exact ⟨2,3,(by norm_num1 : Nat.Prime 9413389)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 87162 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 2091913)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 87164 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 87165 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 87166 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 4184017)⟩
end Erdos203Work.SmallBound
