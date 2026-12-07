import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0098112 (j : Fin 96) (h : (98112+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(98112+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 98112 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 5298103)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 98114 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 98115 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 98116 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 588703)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 98118 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 392477)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 98120 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 98121 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 98122 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 196247)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 98124 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1766251)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 98126 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 98127 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 98128 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 785033)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 98130 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1570097)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 98132 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 98133 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 98134 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 196271)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 98136 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 392549)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 98138 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 98139 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 98140 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 785129)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 98142 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1177717)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 98144 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 98145 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 98146 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 3533293)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 98148 6) h)
  · exact ⟨6,0,(by norm_num1 : Nat.Prime 6281537)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 98150 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 98151 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 98152 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 196307)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 98154 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 3533581)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 98156 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 98157 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 98158 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 5300587)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 98160 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1177933)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 98162 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 98163 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 98164 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 196331)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 98166 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 392669)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 98168 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 98169 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 98170 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 589027)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 98172 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1570769)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 98174 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 98175 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 98176 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 589063)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 98178 6) h)
  · exact ⟨6,0,(by norm_num1 : Nat.Prime 6283457)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 98180 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 98181 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 98182 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1178197)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 98184 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 392741)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 98186 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 98187 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 98188 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 196379)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 98190 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 4713169)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 98192 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 98193 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 98194 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 2356681)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 98196 6) h)
  · exact ⟨6,0,(by norm_num1 : Nat.Prime 6284609)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 98198 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 98199 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 98200 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 589207)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 98202 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 589219)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 98204 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 98205 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 98206 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 589243)⟩
end Erdos203Work.SmallBound
