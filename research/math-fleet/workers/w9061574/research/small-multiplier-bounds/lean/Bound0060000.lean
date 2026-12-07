import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0060000 (j : Fin 96) (h : (60000+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(60000+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 60000 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 360007)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 60002 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 60003 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 60004 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 120011)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 60006 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 2160253)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 60008 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 60009 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 60010 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 720133)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 60012 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 2160469)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 60014 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 60015 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 60016 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1080307)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 60018 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 720229)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 60020 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 60021 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 60022 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 120047)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 60024 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 240101)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 60026 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 60027 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 60028 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1080523)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 60030 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 360187)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 60032 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 60033 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 60034 6) h)
  · exact ⟨5,1,(by norm_num1 : Nat.Prime 5763361)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 60036 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 360223)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 60038 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 60039 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 60040 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 480329)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 60042 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 240173)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 60044 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 60045 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 60046 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1080847)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 60048 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 240197)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 60050 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 60051 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 60052 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 4323817)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 60054 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 720661)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 60056 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 60057 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 60058 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 1921889)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 60060 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 960977)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 60062 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 60063 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 60064 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 360391)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 60066 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 961073)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 60068 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 60069 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 60070 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 480569)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 60072 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 360439)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 60074 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 60075 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 60076 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1441849)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 60078 6) h)
  · exact ⟨6,0,(by norm_num1 : Nat.Prime 3845057)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 60080 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 60081 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 60082 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 120167)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 60084 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 240341)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 60086 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 60087 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 60088 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 480713)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 60090 6) h)
  · exact ⟨6,1,(by norm_num1 : Nat.Prime 11537473)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 60092 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 60093 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 60094 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 480761)⟩
end Erdos203Work.SmallBound
