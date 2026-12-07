import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0076992 (j : Fin 96) (h : (76992+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(76992+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 76992 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 923917)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 76994 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 76995 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 76996 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 461983)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 76998 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 4157947)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 77000 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 77001 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 77002 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 924037)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 77004 6) h)
  · exact ⟨6,0,(by norm_num1 : Nat.Prime 4928321)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 77006 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 77007 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 77008 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 616073)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 77010 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 462067)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 77012 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 77013 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 77014 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1386271)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 77016 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 462103)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 77018 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 77019 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 77020 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 154043)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 77022 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 308093)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 77024 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 77025 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 77026 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 4159459)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 77028 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 308117)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 77030 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 77031 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 77032 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 154067)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 77034 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 308141)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 77036 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 77037 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 77038 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 154079)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 77040 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 924493)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 77042 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 77043 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 77044 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 462271)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 77046 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 3698257)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 77048 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 77049 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 77050 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 462307)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 77052 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 308213)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 77054 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 77055 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 77056 6) h)
  · exact ⟨5,1,(by norm_num1 : Nat.Prime 7397473)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 77058 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 924709)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 77060 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 77061 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 77062 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 154127)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 77064 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 3699121)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 77066 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 77067 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 77068 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 924829)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 77070 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 2774557)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 77072 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 77073 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 77074 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 3699601)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 77076 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 308309)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 77078 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 77079 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 77080 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 2774917)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 77082 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 308333)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 77084 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 77085 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 77086 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1850089)⟩
end Erdos203Work.SmallBound
