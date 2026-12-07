import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0096096 (j : Fin 96) (h : (96096+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(96096+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 96096 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1729747)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 96098 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 96099 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 96100 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 4612849)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 96102 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1153237)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 96104 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 96105 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 96106 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 768857)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 96108 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 384437)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 96110 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 96111 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 96112 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 3075617)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 96114 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 2306761)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 96116 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 96117 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 96118 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 192239)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 96120 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 576727)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 96122 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 96123 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 96124 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 192251)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 96126 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 384509)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 96128 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 96129 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 96130 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 192263)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 96132 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 384533)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 96134 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 96135 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 96136 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 2307289)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 96138 6) h)
  · exact ⟨5,2,(by norm_num1 : Nat.Prime 27688033)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 96140 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 96141 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 96142 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 5191723)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 96144 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 384581)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 96146 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 96147 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 96148 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1730683)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 96150 6) h)
  · exact ⟨6,1,(by norm_num1 : Nat.Prime 18460993)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 96152 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 96153 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 96154 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1730791)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 96156 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 576943)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 96158 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 96159 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 96160 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 192323)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 96162 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1538609)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 96164 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 96165 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 96166 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1731007)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 96168 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1154029)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 96170 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 96171 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 96172 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 192347)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 96174 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 384701)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 96176 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 96177 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 96178 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 2308297)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 96180 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1154173)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 96182 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 96183 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 96184 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 577111)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 96186 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 577123)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 96188 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 96189 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 96190 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 192383)⟩
end Erdos203Work.SmallBound
