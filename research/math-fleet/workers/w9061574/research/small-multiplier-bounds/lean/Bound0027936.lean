import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0027936 (j : Fin 96) (h : (27936+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(27936+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 27936 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 167623)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 27938 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 27939 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 27940 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 223529)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 27942 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 111773)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 27944 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 27945 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 27946 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 167683)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 27948 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 670777)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 27950 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 27951 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 27952 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 1006309)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 27954 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 111821)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 27956 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 27957 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 27958 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 671017)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 27960 6) h)
  · exact ⟨5,1,(by norm_num1 : Nat.Prime 2684257)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 27962 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 27963 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 27964 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 55931)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 27966 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 111869)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 27968 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 27969 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 27970 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 335653)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 27972 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 111893)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 27974 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 27975 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 27976 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 167863)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 27978 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 503623)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 27980 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 27981 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 27982 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 55967)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 27984 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 167911)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 27986 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 27987 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 27988 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 503803)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 27990 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 335893)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 27992 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 27993 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 27994 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 167971)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 27996 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 503947)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 27998 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 27999 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 28000 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 56003)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 28002 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 672073)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 28004 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 28005 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 28006 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 168043)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 28008 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 336109)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 28010 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 28011 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 28012 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 336157)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 28014 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 112061)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 28016 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 28017 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 28018 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 56039)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 28020 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 168127)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 28022 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 28023 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 28024 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 168151)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 28026 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 1345297)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 28028 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 28029 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 28030 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 336373)⟩
end Erdos203Work.SmallBound
