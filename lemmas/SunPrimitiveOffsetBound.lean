module
prelude
public import Init.Data.Nat.Lemmas
import Init.Omega
import Init.ByCases
import Init.RCases

/-! A uniform lower bound for the largest feasible primitive restricted offset. -/
public section

namespace SunPrimitiveOffsetBound

/-- Exactly the three restricted-square sums permitted in the seven-mod-eight stratum. -/
def PrimitiveOffset (S : Nat) : Prop :=
  ∃ b d : Nat, S=9^b+25^d ∨ S=4*9^b+25^d ∨ S=9^b+4*25^d

private theorem band {q : Nat} (hq : 2 ≤ q) (t : Nat) :
    ∃ e : Nat, q^e ≤ t+1 ∧ t+1 < (q^e)*q := by
  induction t with
  | zero => exact ⟨0,by simp,by simpa using (show 1<q by omega)⟩
  | succ t ih =>
    obtain ⟨e,he,hu⟩ := ih
    by_cases h : t+2 < q^e*q
    · exact ⟨e, by omega, h⟩
    · have heq : t+2=q^(e+1) := by rw [Nat.pow_succ]; omega
      have hp : 0<q^(e+1) := Nat.pow_pos (by omega)
      have hlt := Nat.mul_lt_mul_of_pos_left (by omega : 1<q) hp
      exact ⟨e+1,by omega,by simpa only [heq,Nat.mul_one] using hlt⟩

private theorem combine {n X Y : Nat} (hn : 2 ≤ n)
    (hx : 25*(n-1) < 100*X) (hy : 16*(n-1) < 100*Y)
    (hxn : X ≤ n-1) (hyn : Y ≤ n-1)
    (h1 : PrimitiveOffset (X+1)) (h2 : PrimitiveOffset (1+Y))
    (hxy : PrimitiveOffset (X+Y)) :
    ∃ S : Nat, PrimitiveOffset S ∧ S≤n ∧ 41*(n-1)<100*S := by
  by_cases h : 41*(n-1)<100*(X+1)
  · exact ⟨X+1,h1,by omega,h⟩
  by_cases k : 41*(n-1)<100*(1+Y)
  · exact ⟨1+Y,h2,by omega,k⟩
  exact ⟨X+Y,hxy,by omega,by omega⟩

/-- Every input n ≥ 2 admits a feasible primitive offset exceeding 41(n−1)/100. -/
theorem exists_large_offset (n : Nat) (hn : 2 ≤ n) :
    ∃ S : Nat, PrimitiveOffset S ∧ S≤n ∧ 41*(n-1)<100*S := by
  have ht : n-2+1 = n-1 := by omega
  obtain ⟨b,hb,hB⟩ := band (q:=9) (by decide) (n-2)
  obtain ⟨d,hd,hD⟩ := band (q:=25) (by decide) (n-2)
  rw [ht] at hb hB hd hD
  by_cases h4b : 4*9^b ≤ n-1
  · exact ⟨4*9^b+1,⟨b,0,Or.inr (Or.inl rfl)⟩,by omega,by omega⟩
  have h1 : PrimitiveOffset (9^b+1) := ⟨b,0,Or.inl rfl⟩
  by_cases h4d : 4*25^d ≤ n-1
  · exact combine hn (by omega) (by omega) hb h4d h1 ⟨0,d,Or.inr (Or.inr rfl)⟩
      ⟨b,d,Or.inr (Or.inr rfl)⟩
  · exact combine hn (by omega) (by omega) hb hd h1 ⟨0,d,Or.inl rfl⟩ ⟨b,d,Or.inl rfl⟩

/-- In particular, the maximum over the feasible primitive offsets exceeds this bound. -/
theorem maximum_lower_bound {n M : Nat} (hn : 2 ≤ n)
    (hmax : ∀ S, PrimitiveOffset S → S ≤ n → S ≤ M) : 41*(n-1)<100*M := by
  obtain ⟨S,hs,hle,hstrict⟩ := exists_large_offset n hn
  have := hmax S hs hle
  omega

end SunPrimitiveOffsetBound
