import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0069120 (j : Fin 96) (h : (69120+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(69120+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 69120 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 829453)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 69122 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 69123 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 69124 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 138251)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 69126 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 414763)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 69128 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 69129 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 69130 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1244359)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 69132 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1106129)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 69134 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 69135 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 69136 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 553097)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 69138 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 276557)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 69140 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 69141 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 69142 6) h)
  · exact ⟨4,2,(by norm_num1 : Nat.Prime 9956593)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 69144 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 276581)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 69146 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 69147 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 69148 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 553193)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 69150 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 829813)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 69152 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 69153 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 69154 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 138311)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 69156 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 276629)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 69158 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 69159 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 69160 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 138323)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 69162 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1659913)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 69164 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 69165 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 69166 6) h)
  · exact ⟨9,1,(by norm_num1 : Nat.Prime 106240513)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 69168 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 4980169)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 69170 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 69171 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 69172 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 415039)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 69174 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1106801)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 69176 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 69177 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 69178 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 553433)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 69180 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 415087)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 69182 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 69183 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 69184 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 138371)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 69186 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1106993)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 69188 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 69189 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 69190 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 415147)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 69192 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 415159)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 69194 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 69195 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 69196 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 3736639)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 69198 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 3321553)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 69200 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 69201 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 69202 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 138407)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 69204 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 276821)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 69206 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 69207 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 69208 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1245763)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 69210 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1245799)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 69212 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 69213 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 69214 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1661161)⟩
end Erdos203Work.SmallBound
