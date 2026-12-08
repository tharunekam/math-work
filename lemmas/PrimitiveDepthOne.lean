import lemmas.PrimitiveChannelRows

namespace PrimitiveSelector

private theorem prime_of_test {q : Nat} (hq : 1 < q)
    (test : ∀ a : Fin (q+1), a.val ∣ q → a.val=1 ∨ a.val=q) : PrimeByDivisors q := by
  refine ⟨hq, ?_⟩
  intro a ha
  have le := Nat.le_of_dvd (by omega : 0 < q) ha
  exact test ⟨a, by omega⟩ ha

private theorem initial_seven {R : Nat} (h : R%49=8) : ChannelStep 3 7 R 0 3 := by
  refine ⟨by decide, prime_of_test (by decide) (by decide), by decide, by decide,
    0, 2232, by decide, by decide, ?_⟩
  change 25^3*R%49 = 1
  rw [Nat.mul_mod, h]

private theorem initial_thirty_one {R : Nat} (h : R%961=286) : ChannelStep 3 31 R 1 2 := by
  refine ⟨by decide, prime_of_test (by decide) (by decide), by decide, by decide,
    0, 504, by decide, by decide, ?_⟩
  change 25^2*R%961 = 4
  rw [Nat.mul_mod, h]

/-- Throughout this residue class below 25^18 the selected branch fails for
all natural exponents and both free coordinates. -/
theorem depth_one_progression {R : Nat} (residue : R%423801000=266989150)
    (small : R < 25^18) :
    ∀ c d u v : Nat, R ≠ 4^c*25^d+u^2+v^2 := by
  have r8 : R%8=6 := by omega
  have r9 : R%9=1 := by omega
  have r49 : R%49=8 := by omega
  have r961 : R%961=286 := by omega
  apply excludes_of_channel_rows (qs₀:=[7]) (qs₁:=[31]) r8 r9 small
  · decide
  · decide
  · exact ⟨initial_seven r49, trivial⟩
  · exact ⟨initial_thirty_one r961, trivial⟩

/-- An explicit represented input at maximal depth one for which the
first-root-one branch is impossible without any bound on the variables. -/
theorem primitive_depth_one_obstruction :
    let n : Nat := 4928800151
    n%8=7 ∧ 9^10 ≤ n ∧ n < 9^250 ∧ (n-1)%125=25 ∧
    n = (2^0*3^1)^2 + (2^0*5^0)^2 + 66610^2 + 22179^2 ∧
    ∀ c d u v : Nat, n ≠ 1+(2^c*5^d)^2+u^2+v^2 := by
  dsimp only
  refine ⟨by decide, by decide, by decide, by decide, by decide, ?_⟩
  intro c d u v hr
  have square (p e : Nat) : (p^e)^2 = (p^2)^e := by
    rw [← Nat.pow_mul, ← Nat.pow_mul, Nat.mul_comm e 2]
  simp only [Nat.mul_pow, square] at hr
  change 4928800151 = 1 + 4^c*25^d + u^2+v^2 at hr
  exact depth_one_progression (R:=4928800150) (by decide) (by decide) c d u v (by omega)

#print axioms depth_one_progression
#print axioms primitive_depth_one_obstruction

end PrimitiveSelector
