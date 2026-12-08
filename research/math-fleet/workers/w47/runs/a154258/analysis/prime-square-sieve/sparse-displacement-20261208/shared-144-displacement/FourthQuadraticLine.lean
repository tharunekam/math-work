import SharedQuadraticResidual

namespace A154258.SharedQuadraticResidual

private theorem odd_square_mod {u : ℕ} (hu : u % 2 = 1) : u^2 % 2 = 1 := by
  rw [pow_two, Nat.mul_mod, hu]

private theorem even_square_mod {u : ℕ} (hu : u % 2 = 0) : u^2 % 2 = 0 := by
  rw [pow_two, Nat.mul_mod, hu]

theorem fourth_line {m : ℕ} (hp : Nat.Prime (m^2+144)) (j : ℕ) (hj : 1<j)
    (elig : Nat.fib (j+2)%2=1) :
    OriginalWitness (m^2+Nat.fib 12+Nat.fib (j+2)^2) (m^2+144) (2*j+2) j := by
  have parity : Nat.fib (2*j+2)%2=1 ∨ Nat.fib j%2=1 := by
    rcases Nat.mod_two_eq_zero_or_one (Nat.fib (2*j+2)) with hs|hs
    · rcases Nat.mod_two_eq_zero_or_one (Nat.fib j) with ht|ht
      · have zero : (Nat.fib j^2 + Nat.fib (2*j+2))%2=0 := by
          rw [Nat.add_mod, even_square_mod ht, hs]
        rw [← squared_gap j, odd_square_mod elig] at zero
        omega
      · exact Or.inr ht
    · exact Or.inl hs
  have odd : (m^2+144)%2=1 := hp.mod_two_eq_one_iff_ne_two.mpr (by omega)
  refine ⟨hp, odd, by omega, hj, parity, ?_⟩
  have f12 : Nat.fib 12 = 144 := by decide +kernel
  rw [f12,squared_gap j]
  omega

theorem two_exceptional_offsets {m : ℕ} (hp : Nat.Prime (m^2+144)) :
    OriginalWitness (m^2+Nat.fib 11+Nat.fib 8^2) (m^2+144) 14 4 ∧
    OriginalWitness (m^2+Nat.fib 15+Nat.fib 4^2) (m^2+144) 9 8 := by
  have odd : (m^2+144)%2=1 := hp.mod_two_eq_one_iff_ne_two.mpr (by omega)
  constructor
  · refine ⟨hp,odd,by decide,by decide,Or.inl (by decide +kernel),?_⟩
    have f11 : Nat.fib 11=89 := by decide +kernel
    have f8 : Nat.fib 8^2=441 := by decide +kernel
    have f14 : Nat.fib 14=377 := by decide +kernel
    have f4 : Nat.fib 4^2=9 := by decide +kernel
    rw [f11,f8,f14,f4]
    omega
  · refine ⟨hp,odd,by decide,by decide,Or.inr (by decide +kernel),?_⟩
    have f15 : Nat.fib 15=610 := by decide +kernel
    have f4 : Nat.fib 4^2=9 := by decide +kernel
    have f9 : Nat.fib 9=34 := by decide +kernel
    have f8 : Nat.fib 8^2=441 := by decide +kernel
    rw [f15,f4,f9,f8]
    omega

theorem full_four_lines_at_999763 :
    Nat.Prime 999763 ∧ Nat.Prime 999526056313 ∧
    (∀ j, 1<j → OriginalWitness (999763^2+Nat.fib 13+Nat.fib j^2) 999526056313 11 j) ∧
    (∀ j, 1<j → OriginalWitness (999763^2+Nat.fib 14+Nat.fib j^2) 999526056313 13 j) ∧
    (∀ i, 1<i → OriginalWitness (999763^2+Nat.fib i+Nat.fib 7^2) 999526056313 i 5) ∧
    (∀ j, 1<j → Nat.fib (j+2)%2=1 →
      OriginalWitness (999763^2+Nat.fib 12+Nat.fib (j+2)^2) 999526056313 (2*j+2) j) ∧
    OriginalWitness (999763^2+Nat.fib 11+Nat.fib 8^2) 999526056313 14 4 ∧
    OriginalWitness (999763^2+Nat.fib 15+Nat.fib 4^2) 999526056313 9 8 := by
  have hp := A154258.Cross999763Residual.certified
  obtain ⟨a,b,c⟩ := complete_lines (m:=999763) hp
  exact ⟨A154258.Cross999763Root.certified,hp,a,b,c,
    fun j h e => fourth_line (m:=999763) hp j h e,two_exceptional_offsets (m:=999763) hp⟩

#print axioms fourth_line
#print axioms two_exceptional_offsets
#print axioms full_four_lines_at_999763
end A154258.SharedQuadraticResidual
