import ShellCoverDefs

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace A154258.TwelvePrimes

private theorem cover20_2 : ∃ p s t : ℕ, AtHit (m^2+Nat.fib 20+Nat.fib 2^2) p s t ∧
    (A154258.AxisObstruction.Axis (gap p) ∨ p∈designated) := by
  refine ⟨367993877,14,2,⟨prime367993877,by decide +kernel⟩,?_⟩
  exact Or.inl ⟨20,14,by decide,by decide,Or.inl (by decide +kernel)⟩

private theorem cover20_3 : ∃ p s t : ℕ, AtHit (m^2+Nat.fib 20+Nat.fib 3^2) p s t ∧
    (A154258.AxisObstruction.Axis (gap p) ∨ p∈designated) := by
  refine ⟨367993877,14,3,⟨prime367993877,by decide +kernel⟩,?_⟩
  exact Or.inl ⟨20,14,by decide,by decide,Or.inl (by decide +kernel)⟩

private theorem cover20_4 : ∃ p s t : ℕ, AtHit (m^2+Nat.fib 20+Nat.fib 4^2) p s t ∧
    (A154258.AxisObstruction.Axis (gap p) ∨ p∈designated) := by
  refine ⟨367993877,14,4,⟨prime367993877,by decide +kernel⟩,?_⟩
  exact Or.inl ⟨20,14,by decide,by decide,Or.inl (by decide +kernel)⟩

private theorem cover20_5 : ∃ p s t : ℕ, AtHit (m^2+Nat.fib 20+Nat.fib 5^2) p s t ∧
    (A154258.AxisObstruction.Axis (gap p) ∨ p∈designated) := by
  refine ⟨367993877,14,5,⟨prime367993877,by decide +kernel⟩,?_⟩
  exact Or.inl ⟨20,14,by decide,by decide,Or.inl (by decide +kernel)⟩

private theorem cover20_6 : ∃ p s t : ℕ, AtHit (m^2+Nat.fib 20+Nat.fib 6^2) p s t ∧
    (A154258.AxisObstruction.Axis (gap p) ∨ p∈designated) := by
  refine ⟨367993877,14,6,⟨prime367993877,by decide +kernel⟩,?_⟩
  exact Or.inl ⟨20,14,by decide,by decide,Or.inl (by decide +kernel)⟩

private theorem cover20_7 : ∃ p s t : ℕ, AtHit (m^2+Nat.fib 20+Nat.fib 7^2) p s t ∧
    (A154258.AxisObstruction.Axis (gap p) ∨ p∈designated) := by
  refine ⟨367993877,14,7,⟨prime367993877,by decide +kernel⟩,?_⟩
  exact Or.inl ⟨20,14,by decide,by decide,Or.inl (by decide +kernel)⟩

private theorem cover20_8 : ∃ p s t : ℕ, AtHit (m^2+Nat.fib 20+Nat.fib 8^2) p s t ∧
    (A154258.AxisObstruction.Axis (gap p) ∨ p∈designated) := by
  refine ⟨367993877,14,8,⟨prime367993877,by decide +kernel⟩,?_⟩
  exact Or.inl ⟨20,14,by decide,by decide,Or.inl (by decide +kernel)⟩

private theorem cover20_9 : ∃ p s t : ℕ, AtHit (m^2+Nat.fib 20+Nat.fib 9^2) p s t ∧
    (A154258.AxisObstruction.Axis (gap p) ∨ p∈designated) := by
  refine ⟨367995317,11,3,⟨prime367995317,by decide +kernel⟩,?_⟩
  exact Or.inr (by decide +kernel)

private theorem cover20_10 : ∃ p s t : ℕ, AtHit (m^2+Nat.fib 20+Nat.fib 10^2) p s t ∧
    (A154258.AxisObstruction.Axis (gap p) ∨ p∈designated) := by
  refine ⟨367993877,14,10,⟨prime367993877,by decide +kernel⟩,?_⟩
  exact Or.inl ⟨20,14,by decide,by decide,Or.inl (by decide +kernel)⟩

private theorem cover20_11 : ∃ p s t : ℕ, AtHit (m^2+Nat.fib 20+Nat.fib 11^2) p s t ∧
    (A154258.AxisObstruction.Axis (gap p) ∨ p∈designated) := by
  refine ⟨367993877,14,11,⟨prime367993877,by decide +kernel⟩,?_⟩
  exact Or.inl ⟨20,14,by decide,by decide,Or.inl (by decide +kernel)⟩

private theorem cover20_12 : ∃ p s t : ℕ, AtHit (m^2+Nat.fib 20+Nat.fib 12^2) p s t ∧
    (A154258.AxisObstruction.Axis (gap p) ∨ p∈designated) := by
  refine ⟨367993877,14,12,⟨prime367993877,by decide +kernel⟩,?_⟩
  exact Or.inl ⟨20,14,by decide,by decide,Or.inl (by decide +kernel)⟩

theorem coverColumn20 (j : ℕ) (lo : 1<j) (hi : j<13)
    (par : Nat.fib 20%2=1 ∨ Nat.fib j%2=1) (cap : m^2+Nat.fib 20+Nat.fib j^2<(m+1)^2) :
    ∃ p s t : ℕ, AtHit (m^2+Nat.fib 20+Nat.fib j^2) p s t ∧
      (A154258.AxisObstruction.Axis (gap p) ∨ p∈designated) := by
  by_cases eq2 : j=2
  · subst j
    exact cover20_2
  by_cases eq3 : j=3
  · subst j
    exact cover20_3
  by_cases eq4 : j=4
  · subst j
    exact cover20_4
  by_cases eq5 : j=5
  · subst j
    exact cover20_5
  by_cases eq6 : j=6
  · subst j
    exact cover20_6
  by_cases eq7 : j=7
  · subst j
    exact cover20_7
  by_cases eq8 : j=8
  · subst j
    exact cover20_8
  by_cases eq9 : j=9
  · subst j
    exact cover20_9
  by_cases eq10 : j=10
  · subst j
    exact cover20_10
  by_cases eq11 : j=11
  · subst j
    exact cover20_11
  by_cases eq12 : j=12
  · subst j
    exact cover20_12
  omega


private theorem cover21_2 : ∃ p s t : ℕ, AtHit (m^2+Nat.fib 21+Nat.fib 2^2) p s t ∧
    (A154258.AxisObstruction.Axis (gap p) ∨ p∈designated) := by
  refine ⟨367995851,18,2,⟨prime367995851,by decide +kernel⟩,?_⟩
  exact Or.inl ⟨21,18,by decide,by decide,Or.inl (by decide +kernel)⟩

private theorem cover21_4 : ∃ p s t : ℕ, AtHit (m^2+Nat.fib 21+Nat.fib 4^2) p s t ∧
    (A154258.AxisObstruction.Axis (gap p) ∨ p∈designated) := by
  refine ⟨367995851,18,4,⟨prime367995851,by decide +kernel⟩,?_⟩
  exact Or.inl ⟨21,18,by decide,by decide,Or.inl (by decide +kernel)⟩

private theorem cover21_5 : ∃ p s t : ℕ, AtHit (m^2+Nat.fib 21+Nat.fib 5^2) p s t ∧
    (A154258.AxisObstruction.Axis (gap p) ∨ p∈designated) := by
  refine ⟨367995851,18,5,⟨prime367995851,by decide +kernel⟩,?_⟩
  exact Or.inl ⟨21,18,by decide,by decide,Or.inl (by decide +kernel)⟩

private theorem cover21_7 : ∃ p s t : ℕ, AtHit (m^2+Nat.fib 21+Nat.fib 7^2) p s t ∧
    (A154258.AxisObstruction.Axis (gap p) ∨ p∈designated) := by
  refine ⟨367995851,18,7,⟨prime367995851,by decide +kernel⟩,?_⟩
  exact Or.inl ⟨21,18,by decide,by decide,Or.inl (by decide +kernel)⟩

private theorem cover21_8 : ∃ p s t : ℕ, AtHit (m^2+Nat.fib 21+Nat.fib 8^2) p s t ∧
    (A154258.AxisObstruction.Axis (gap p) ∨ p∈designated) := by
  refine ⟨367995851,18,8,⟨prime367995851,by decide +kernel⟩,?_⟩
  exact Or.inl ⟨21,18,by decide,by decide,Or.inl (by decide +kernel)⟩

private theorem cover21_10 : ∃ p s t : ℕ, AtHit (m^2+Nat.fib 21+Nat.fib 10^2) p s t ∧
    (A154258.AxisObstruction.Axis (gap p) ∨ p∈designated) := by
  refine ⟨368001019,14,6,⟨prime368001019,by decide +kernel⟩,?_⟩
  exact Or.inl ⟨22,19,by decide,by decide,Or.inl (by decide +kernel)⟩

private theorem cover21_11 : ∃ p s t : ℕ, AtHit (m^2+Nat.fib 21+Nat.fib 11^2) p s t ∧
    (A154258.AxisObstruction.Axis (gap p) ∨ p∈designated) := by
  refine ⟨367995851,18,11,⟨prime367995851,by decide +kernel⟩,?_⟩
  exact Or.inl ⟨21,18,by decide,by decide,Or.inl (by decide +kernel)⟩

theorem coverColumn21 (j : ℕ) (lo : 1<j) (hi : j<13)
    (par : Nat.fib 21%2=1 ∨ Nat.fib j%2=1) (cap : m^2+Nat.fib 21+Nat.fib j^2<(m+1)^2) :
    ∃ p s t : ℕ, AtHit (m^2+Nat.fib 21+Nat.fib j^2) p s t ∧
      (A154258.AxisObstruction.Axis (gap p) ∨ p∈designated) := by
  by_cases eq2 : j=2
  · subst j
    exact cover21_2
  by_cases eq3 : j=3
  · subst j
    exact False.elim ((by decide +kernel : ¬(Nat.fib 21%2=1 ∨ Nat.fib 3%2=1)) par)
  by_cases eq4 : j=4
  · subst j
    exact cover21_4
  by_cases eq5 : j=5
  · subst j
    exact cover21_5
  by_cases eq6 : j=6
  · subst j
    exact False.elim ((by decide +kernel : ¬(Nat.fib 21%2=1 ∨ Nat.fib 6%2=1)) par)
  by_cases eq7 : j=7
  · subst j
    exact cover21_7
  by_cases eq8 : j=8
  · subst j
    exact cover21_8
  by_cases eq9 : j=9
  · subst j
    exact False.elim ((by decide +kernel : ¬(Nat.fib 21%2=1 ∨ Nat.fib 9%2=1)) par)
  by_cases eq10 : j=10
  · subst j
    exact cover21_10
  by_cases eq11 : j=11
  · subst j
    exact cover21_11
  by_cases eq12 : j=12
  · subst j
    exact False.elim ((by decide +kernel : ¬(Nat.fib 21%2=1 ∨ Nat.fib 12%2=1)) par)
  omega


private theorem cover22_2 : ∃ p s t : ℕ, AtHit (m^2+Nat.fib 22+Nat.fib 2^2) p s t ∧
    (A154258.AxisObstruction.Axis (gap p) ∨ p∈designated) := by
  refine ⟨368001019,19,2,⟨prime368001019,by decide +kernel⟩,?_⟩
  exact Or.inl ⟨22,19,by decide,by decide,Or.inl (by decide +kernel)⟩

private theorem cover22_3 : ∃ p s t : ℕ, AtHit (m^2+Nat.fib 22+Nat.fib 3^2) p s t ∧
    (A154258.AxisObstruction.Axis (gap p) ∨ p∈designated) := by
  refine ⟨368001019,19,3,⟨prime368001019,by decide +kernel⟩,?_⟩
  exact Or.inl ⟨22,19,by decide,by decide,Or.inl (by decide +kernel)⟩

private theorem cover22_4 : ∃ p s t : ℕ, AtHit (m^2+Nat.fib 22+Nat.fib 4^2) p s t ∧
    (A154258.AxisObstruction.Axis (gap p) ∨ p∈designated) := by
  refine ⟨368001019,19,4,⟨prime368001019,by decide +kernel⟩,?_⟩
  exact Or.inl ⟨22,19,by decide,by decide,Or.inl (by decide +kernel)⟩

private theorem cover22_5 : ∃ p s t : ℕ, AtHit (m^2+Nat.fib 22+Nat.fib 5^2) p s t ∧
    (A154258.AxisObstruction.Axis (gap p) ∨ p∈designated) := by
  refine ⟨368001019,19,5,⟨prime368001019,by decide +kernel⟩,?_⟩
  exact Or.inl ⟨22,19,by decide,by decide,Or.inl (by decide +kernel)⟩

private theorem cover22_6 : ∃ p s t : ℕ, AtHit (m^2+Nat.fib 22+Nat.fib 6^2) p s t ∧
    (A154258.AxisObstruction.Axis (gap p) ∨ p∈designated) := by
  refine ⟨368001019,19,6,⟨prime368001019,by decide +kernel⟩,?_⟩
  exact Or.inl ⟨22,19,by decide,by decide,Or.inl (by decide +kernel)⟩

private theorem cover22_7 : ∃ p s t : ℕ, AtHit (m^2+Nat.fib 22+Nat.fib 7^2) p s t ∧
    (A154258.AxisObstruction.Axis (gap p) ∨ p∈designated) := by
  refine ⟨367995851,17,11,⟨prime367995851,by decide +kernel⟩,?_⟩
  exact Or.inl ⟨21,18,by decide,by decide,Or.inl (by decide +kernel)⟩

private theorem cover22_8 : ∃ p s t : ℕ, AtHit (m^2+Nat.fib 22+Nat.fib 8^2) p s t ∧
    (A154258.AxisObstruction.Axis (gap p) ∨ p∈designated) := by
  refine ⟨368001019,19,8,⟨prime368001019,by decide +kernel⟩,?_⟩
  exact Or.inl ⟨22,19,by decide,by decide,Or.inl (by decide +kernel)⟩

private theorem cover22_9 : ∃ p s t : ℕ, AtHit (m^2+Nat.fib 22+Nat.fib 9^2) p s t ∧
    (A154258.AxisObstruction.Axis (gap p) ∨ p∈designated) := by
  refine ⟨367995851,18,11,⟨prime367995851,by decide +kernel⟩,?_⟩
  exact Or.inl ⟨21,18,by decide,by decide,Or.inl (by decide +kernel)⟩

private theorem cover22_10 : ∃ p s t : ℕ, AtHit (m^2+Nat.fib 22+Nat.fib 10^2) p s t ∧
    (A154258.AxisObstruction.Axis (gap p) ∨ p∈designated) := by
  refine ⟨368001019,20,8,⟨prime368001019,by decide +kernel⟩,?_⟩
  exact Or.inl ⟨22,19,by decide,by decide,Or.inl (by decide +kernel)⟩

private theorem cover22_11 : ∃ p s t : ℕ, AtHit (m^2+Nat.fib 22+Nat.fib 11^2) p s t ∧
    (A154258.AxisObstruction.Axis (gap p) ∨ p∈designated) := by
  refine ⟨368001019,19,11,⟨prime368001019,by decide +kernel⟩,?_⟩
  exact Or.inl ⟨22,19,by decide,by decide,Or.inl (by decide +kernel)⟩

theorem coverColumn22 (j : ℕ) (lo : 1<j) (hi : j<13)
    (par : Nat.fib 22%2=1 ∨ Nat.fib j%2=1) (cap : m^2+Nat.fib 22+Nat.fib j^2<(m+1)^2) :
    ∃ p s t : ℕ, AtHit (m^2+Nat.fib 22+Nat.fib j^2) p s t ∧
      (A154258.AxisObstruction.Axis (gap p) ∨ p∈designated) := by
  by_cases eq2 : j=2
  · subst j
    exact cover22_2
  by_cases eq3 : j=3
  · subst j
    exact cover22_3
  by_cases eq4 : j=4
  · subst j
    exact cover22_4
  by_cases eq5 : j=5
  · subst j
    exact cover22_5
  by_cases eq6 : j=6
  · subst j
    exact cover22_6
  by_cases eq7 : j=7
  · subst j
    exact cover22_7
  by_cases eq8 : j=8
  · subst j
    exact cover22_8
  by_cases eq9 : j=9
  · subst j
    exact cover22_9
  by_cases eq10 : j=10
  · subst j
    exact cover22_10
  by_cases eq11 : j=11
  · subst j
    exact cover22_11
  by_cases eq12 : j=12
  · subst j
    exact False.elim ((by decide +kernel : ¬(m^2+Nat.fib 22+Nat.fib 12^2<(m+1)^2)) cap)
  omega


end A154258.TwelvePrimes
