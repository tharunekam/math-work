import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0060096 (j : Fin 96) (h : (60096+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(60096+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 60096 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 2884657)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 60098 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 60099 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 60100 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 721213)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 60102 6) h)
  · exact ⟨6,0,(by norm_num1 : Nat.Prime 3846593)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 60104 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 60105 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 60106 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 3245779)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 60108 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 240437)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 60110 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 60111 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 60112 6) h)
  · exact ⟨4,2,(by norm_num1 : Nat.Prime 8656273)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 60114 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 721381)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 60116 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 60117 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 60118 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1082143)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 60120 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 961937)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 60122 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 60123 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 60124 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 481001)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 60126 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 240509)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 60128 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 60129 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 60130 6) h)
  · exact ⟨6,1,(by norm_num1 : Nat.Prime 11545153)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 60132 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 721597)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 60134 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 60135 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 60136 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 360823)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 60138 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 2886673)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 60140 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 60141 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 60142 6) h)
  · exact ⟨2,4,(by norm_num1 : Nat.Prime 19486333)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 60144 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 3247831)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 60146 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 60147 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 60148 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 120299)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 60150 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 360907)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 60152 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 60153 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 60154 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 2887441)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 60156 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 2887537)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 60158 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 60159 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 60160 6) h)
  · exact ⟨5,1,(by norm_num1 : Nat.Prime 5775457)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 60162 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 360979)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 60164 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 60165 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 60166 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 361003)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 60168 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 240677)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 60170 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 60171 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 60172 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 722077)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 60174 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 240701)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 60176 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 60177 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 60178 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 481433)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 60180 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 722173)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 60182 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 60183 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 60184 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 120371)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 60186 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 962993)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 60188 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 60189 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 60190 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 120383)⟩
end Erdos203Work.SmallBound
