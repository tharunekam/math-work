import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0002112 (j : Fin 96) (h : (2112+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(2112+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 2112 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 25357)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 2114 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 2115 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 2116 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 12703)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 2118 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 50857)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 2120 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 2121 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 2122 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 12739)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 2124 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 8501)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 2126 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 2127 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 2128 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 4259)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 2130 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 76717)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 2132 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 2133 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 2134 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 4271)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 2136 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 12823)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 2138 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 2139 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 2140 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 4283)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 2142 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 8573)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 2144 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 2145 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 2146 6) h)
  · exact ⟨2,3,(by norm_num1 : Nat.Prime 231877)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 2148 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 8597)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 2150 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 2151 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 2152 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 12919)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 2154 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 38791)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 2156 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 2157 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 2158 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 51817)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 2160 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 12967)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 2162 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 2163 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 2164 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 17321)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 2166 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 8669)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 2168 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 2169 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 2170 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 26053)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 2172 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 8693)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 2174 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 2175 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 2176 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 13063)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 2178 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 104593)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 2180 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 2181 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 2182 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 13099)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 2184 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 8741)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 2186 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 2187 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 2188 6) h)
  · exact ⟨1,4,(by norm_num1 : Nat.Prime 354619)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 2190 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 13147)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 2192 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 2193 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 2194 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 4391)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 2196 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 13183)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 2198 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 2199 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 2200 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 17609)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 2202 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 13219)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 2204 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 2205 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 2206 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 17657)⟩
end Erdos203Work.SmallBound
