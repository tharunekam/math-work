module
prelude
import all lemmas.SunPrimitiveOffsetBound
public import lemmas.SunPrimitiveOffsetSharp
import all lemmas.SunPrimitiveOffsetSharp
import Init.Data.Nat.Lemmas
import Init.Omega

public section

namespace SunStrictOffsetBound
open SunPrimitiveOffsetBound SunPrimitiveOffsetSharp

private theorem combine {n X Y : Nat} (hn : 2≤n) (hxy : 41*n < 100*(X+Y))
    (hx : X≤n-1) (hy : Y≤n-1) (h1 : PrimitiveOffset (X+1))
    (h2 : PrimitiveOffset (1+Y)) (h3 : PrimitiveOffset (X+Y)) :
    ∃ S, PrimitiveOffset S ∧ S≤n ∧ 41*n<100*S := by
  by_cases h : 41*n<100*(X+1)
  · exact ⟨X+1,h1,by omega,h⟩
  by_cases k : 41*n<100*(1+Y)
  · exact ⟨1+Y,h2,by omega,k⟩
  exact ⟨X+Y,h3,by omega,hxy⟩

private theorem twentyfive_odd (d : Nat) : 25^d%2=1 := by
  rw [Nat.pow_mod]
  simp

/-- Every n≥2 has a feasible primitive offset strictly greater than 41n/100. -/
theorem exists_large_offset (n : Nat) (hn : 2≤n) :
    ∃ S, PrimitiveOffset S ∧ S≤n ∧ 41*n<100*S := by
  have ht : n-2+1=n-1 := by omega
  obtain ⟨b,hb,hB⟩ := SunPrimitiveOffsetBound.band (q:=9) (by decide) (n-2)
  obtain ⟨d,hd,hD⟩ := SunPrimitiveOffsetBound.band (q:=25) (by decide) (n-2)
  rw [ht] at hb hB hd hD
  by_cases h4b : 4*9^b≤n-1
  · exact ⟨4*9^b+1,⟨b,0,Or.inr (Or.inl rfl)⟩,by omega,by omega⟩
  have h1 : PrimitiveOffset (9^b+1) := ⟨b,0,Or.inl rfl⟩
  by_cases h4d : 4*25^d≤n-1
  · have distinct : 4*9^b ≠ 25^d*25 := by
      have := twentyfive_odd d
      omega
    exact combine hn (by omega) hb h4d h1 ⟨0,d,Or.inr (Or.inr rfl)⟩
      ⟨b,d,Or.inr (Or.inr rfl)⟩
  · exact combine hn (by omega) hb hd h1 ⟨0,d,Or.inl rfl⟩ ⟨b,d,Or.inl rfl⟩

/-- The geometric minimum slack fraction is strictly below 59/100 at every input. -/
theorem strict_upper {n M : Nat} (hn : 2≤n) (hm : IsMaximum n M) :
    100*(n-M)<59*n := by
  obtain ⟨S,hS,hfit,hlarge⟩ := exists_large_offset n hn
  have := hm.2.2 S hS hfit
  have := hm.2.1
  omega

#print axioms exists_large_offset
#print axioms strict_upper
end SunStrictOffsetBound
