import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0045984 (j : Fin 96) (h : (45984+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(45984+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 45984 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 275911)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 45986 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 45987 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 45988 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 827803)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 45990 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 1655677)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 45992 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 45993 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 45994 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 1655821)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 45996 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 735953)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 45998 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 45999 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 46000 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 92003)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 46002 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 184013)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 46004 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 46005 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 46006 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 276043)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 46008 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1104217)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 46010 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 46011 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 46012 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 276079)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 46014 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 276091)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 46016 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 46017 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 46018 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 368153)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 46020 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 828379)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 46022 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 46023 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 46024 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 92051)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 46026 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 736433)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 46028 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 46029 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 46030 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 276187)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 46032 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 184133)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 46034 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 46035 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 46036 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1104889)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 46038 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 184157)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 46040 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 46041 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 46042 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1105033)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 46044 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 184181)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 46046 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 46047 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 46048 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 552589)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 46050 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 736817)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 46052 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 46053 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 46054 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 92111)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 46056 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 276343)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 46058 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 46059 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 46060 6) h)
  · exact ⟨7,0,(by norm_num1 : Nat.Prime 5895809)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 46062 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 552757)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 46064 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 46065 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 46066 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1105609)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 46068 6) h)
  · exact ⟨5,2,(by norm_num1 : Nat.Prime 13267873)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 46070 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 46071 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 46072 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 276439)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 46074 6) h)
  · exact ⟨5,1,(by norm_num1 : Nat.Prime 4423201)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 46076 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 46077 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 46078 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 368633)⟩
end Erdos203Work.SmallBound
