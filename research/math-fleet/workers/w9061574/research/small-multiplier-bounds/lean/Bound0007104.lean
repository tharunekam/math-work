import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0007104 (j : Fin 96) (h : (7104+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(7104+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 7104 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 341041)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 7106 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 7107 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 7108 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 56873)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 7110 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 42667)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 7112 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 7113 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 7114 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 56921)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 7116 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 42703)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 7118 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 7119 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 7120 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 14243)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 7122 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 28493)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 7124 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 7125 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 7126 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 128287)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 7128 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 28517)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 7130 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 7131 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 7132 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 85597)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 7134 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 28541)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 7136 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 7137 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 7138 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 85669)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 7140 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 257077)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 7142 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 7143 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 7144 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 171481)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 7146 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 171529)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 7148 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 7149 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 7150 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 14303)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 7152 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 85837)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 7154 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 7155 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 7156 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 42943)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 7158 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 85909)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 7160 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 7161 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 7162 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 14327)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 7164 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 28661)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 7166 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 7167 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 7168 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 86029)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 7170 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 258157)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 7172 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 7173 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 7174 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 43051)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 7176 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 43063)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 7178 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 7179 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 7180 6) h)
  · exact ⟨7,0,(by norm_num1 : Nat.Prime 919169)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 7182 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 86197)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 7184 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 7185 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 7186 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 172489)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 7188 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 86269)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 7190 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 7191 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 7192 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 14387)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 7194 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 86341)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 7196 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 7197 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 7198 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 57593)⟩
end Erdos203Work.SmallBound
