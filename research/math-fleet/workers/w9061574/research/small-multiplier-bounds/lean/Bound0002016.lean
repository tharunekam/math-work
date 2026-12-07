import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0002016 (j : Fin 96) (h : (2016+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(2016+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 2016 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 8069)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 2018 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 2019 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 2020 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 145513)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 2022 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 8093)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 2024 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 2025 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 2026 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 12163)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 2028 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 8117)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 2030 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 2031 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 2032 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 73189)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 2034 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 12211)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 2036 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 2037 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 2038 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 4079)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 2040 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 36739)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 2042 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 2043 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 2044 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 4091)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 2046 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 36847)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 2048 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 2049 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 2050 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 36919)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 2052 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 110863)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 2054 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 2055 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 2056 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 12343)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 2058 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 8237)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 2060 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 2061 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 2062 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 4127)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 2064 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 12391)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 2066 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 2067 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 2068 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 4139)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 2070 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 99409)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 2072 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 2073 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 2074 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 12451)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 2076 6) h)
  · exact ⟨6,0,(by norm_num1 : Nat.Prime 132929)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 2078 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 2079 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 2080 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 12487)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 2082 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 33329)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 2084 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 2085 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 2086 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 37567)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 2088 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 112807)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 2090 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 2091 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 2092 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 25117)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 2094 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 33521)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 2096 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 2097 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 2098 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 25189)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 2100 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 33617)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 2102 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 2103 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 2104 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 4211)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 2106 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 8429)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 2108 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 2109 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 2110 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 16889)⟩
end Erdos203Work.SmallBound
