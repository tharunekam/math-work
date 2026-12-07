import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0091968 (j : Fin 96) (h : (91968+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(91968+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 91968 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1103629)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 91970 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 91971 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 91972 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 2943137)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 91974 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1655551)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 91976 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 91977 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 91978 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 183959)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 91980 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1471697)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 91982 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 91983 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 91984 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 183971)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 91986 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 367949)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 91988 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 91989 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 91990 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 2943713)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 91992 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 551959)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 91994 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 91995 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 91996 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1655947)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 91998 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1103989)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 92000 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 92001 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 92002 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 184007)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 92004 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 368021)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 92006 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 92007 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 92008 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1656163)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 92010 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1656199)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 92012 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 92013 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 92014 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 184031)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 92016 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 552103)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 92018 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 92019 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 92020 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 184043)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 92022 6) h)
  · exact ⟨5,1,(by norm_num1 : Nat.Prime 8834209)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 92024 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 92025 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 92026 6) h)
  · exact ⟨7,0,(by norm_num1 : Nat.Prime 11779457)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 92028 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 368117)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 92030 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 92031 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 92032 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 6626377)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 92034 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 368141)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 92036 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 92037 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 92038 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 2945249)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 92040 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1472657)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 92042 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 92043 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 92044 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 552271)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 92046 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 368189)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 92048 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 92049 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 92050 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 736409)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 92052 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 4970863)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 92054 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 92055 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 92056 6) h)
  · exact ⟨7,0,(by norm_num1 : Nat.Prime 11783297)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 92058 6) h)
  · exact ⟨2,4,(by norm_num1 : Nat.Prime 29827117)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 92060 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 92061 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 92062 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 552379)⟩
end Erdos203Work.SmallBound
