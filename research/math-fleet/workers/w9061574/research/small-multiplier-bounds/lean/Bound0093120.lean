import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0093120 (j : Fin 96) (h : (93120+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(93120+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 93120 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1489937)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 93122 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 93123 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 93124 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 745001)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 93126 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 2235049)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 93128 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 93129 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 93130 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 558787)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 93132 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1490129)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 93134 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 93135 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 93136 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 4470577)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 93138 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 6706009)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 93140 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 93141 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 93142 6) h)
  · exact ⟨1,4,(by norm_num1 : Nat.Prime 15089167)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 93144 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1117741)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 93146 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 93147 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 93148 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 186299)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 93150 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1117813)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 93152 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 93153 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 93154 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 186311)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 93156 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 372629)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 93158 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 93159 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 93160 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1117933)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 93162 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 372653)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 93164 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 93165 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 93166 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 745337)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 93168 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 372677)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 93170 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 93171 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 93172 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 2236153)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 93174 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 559051)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 93176 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 93177 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 93178 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1118149)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 93180 6) h)
  · exact ⟨2,3,(by norm_num1 : Nat.Prime 10063549)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 93182 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 93183 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 93184 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 5031991)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 93186 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 559123)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 93188 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 93189 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 93190 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 745529)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 93192 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 372773)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 93194 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 93195 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 93196 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 559183)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 93198 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 372797)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 93200 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 93201 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 93202 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 559219)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 93204 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 559231)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 93206 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 93207 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 93208 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 186419)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 93210 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1491377)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 93212 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 93213 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 93214 6) h)
  · exact ⟨2,3,(by norm_num1 : Nat.Prime 10067221)⟩
end Erdos203Work.SmallBound
