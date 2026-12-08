import ShellCoverDefs

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace A154258.TwelvePrimes

private theorem cover11_2 : ∃ p s t : ℕ, AtHit (m^2+Nat.fib 11+Nat.fib 2^2) p s t ∧
    (A154258.AxisObstruction.Axis (gap p) ∨ p∈designated) := by
  refine ⟨367987481,11,4,⟨prime367987481,by decide +kernel⟩,?_⟩
  exact Or.inl ⟨4,2,by decide,by decide,Or.inr (by decide +kernel)⟩

private theorem cover11_3 : ∃ p s t : ℕ, AtHit (m^2+Nat.fib 11+Nat.fib 3^2) p s t ∧
    (A154258.AxisObstruction.Axis (gap p) ∨ p∈designated) := by
  refine ⟨367987513,5,6,⟨prime367987513,by decide +kernel⟩,?_⟩
  exact Or.inl ⟨5,2,by decide,by decide,Or.inr (by decide +kernel)⟩

private theorem cover11_4 : ∃ p s t : ℕ, AtHit (m^2+Nat.fib 11+Nat.fib 4^2) p s t ∧
    (A154258.AxisObstruction.Axis (gap p) ∨ p∈designated) := by
  refine ⟨367987091,10,8,⟨prime367987091,by decide +kernel⟩,?_⟩
  exact Or.inr (by decide +kernel)

private theorem cover11_5 : ∃ p s t : ℕ, AtHit (m^2+Nat.fib 11+Nat.fib 5^2) p s t ∧
    (A154258.AxisObstruction.Axis (gap p) ∨ p∈designated) := by
  refine ⟨367987589,7,2,⟨prime367987589,by decide +kernel⟩,?_⟩
  exact Or.inr (by decide +kernel)

private theorem cover11_6 : ∃ p s t : ℕ, AtHit (m^2+Nat.fib 11+Nat.fib 6^2) p s t ∧
    (A154258.AxisObstruction.Axis (gap p) ∨ p∈designated) := by
  refine ⟨367987471,3,7,⟨prime367987471,by decide +kernel⟩,?_⟩
  exact Or.inl ⟨8,4,by decide,by decide,Or.inl (by decide +kernel)⟩

private theorem cover11_7 : ∃ p s t : ℕ, AtHit (m^2+Nat.fib 11+Nat.fib 7^2) p s t ∧
    (A154258.AxisObstruction.Axis (gap p) ∨ p∈designated) := by
  refine ⟨367987513,13,2,⟨prime367987513,by decide +kernel⟩,?_⟩
  exact Or.inl ⟨5,2,by decide,by decide,Or.inr (by decide +kernel)⟩

private theorem cover11_8 : ∃ p s t : ℕ, AtHit (m^2+Nat.fib 11+Nat.fib 8^2) p s t ∧
    (A154258.AxisObstruction.Axis (gap p) ∨ p∈designated) := by
  refine ⟨328899409,38,8,⟨prime328899409,by decide +kernel⟩,?_⟩
  exact Or.inl ⟨38,11,by decide,by decide,Or.inl (by decide +kernel)⟩

private theorem cover11_9 : ∃ p s t : ℕ, AtHit (m^2+Nat.fib 11+Nat.fib 9^2) p s t ∧
    (A154258.AxisObstruction.Axis (gap p) ∨ p∈designated) := by
  refine ⟨367988581,12,4,⟨prime367988581,by decide +kernel⟩,?_⟩
  exact Or.inl ⟨9,6,by decide,by decide,Or.inr (by decide +kernel)⟩

private theorem cover11_10 : ∃ p s t : ℕ, AtHit (m^2+Nat.fib 11+Nat.fib 10^2) p s t ∧
    (A154258.AxisObstruction.Axis (gap p) ∨ p∈designated) := by
  refine ⟨328899409,38,10,⟨prime328899409,by decide +kernel⟩,?_⟩
  exact Or.inl ⟨38,11,by decide,by decide,Or.inl (by decide +kernel)⟩

private theorem cover11_11 : ∃ p s t : ℕ, AtHit (m^2+Nat.fib 11+Nat.fib 11^2) p s t ∧
    (A154258.AxisObstruction.Axis (gap p) ∨ p∈designated) := by
  refine ⟨367995317,7,7,⟨prime367995317,by decide +kernel⟩,?_⟩
  exact Or.inr (by decide +kernel)

private theorem cover11_12 : ∃ p s t : ℕ, AtHit (m^2+Nat.fib 11+Nat.fib 12^2) p s t ∧
    (A154258.AxisObstruction.Axis (gap p) ∨ p∈designated) := by
  refine ⟨328899409,38,12,⟨prime328899409,by decide +kernel⟩,?_⟩
  exact Or.inl ⟨38,11,by decide,by decide,Or.inl (by decide +kernel)⟩

theorem coverColumn11 (j : ℕ) (lo : 1<j) (hi : j<13)
    (par : Nat.fib 11%2=1 ∨ Nat.fib j%2=1) (cap : m^2+Nat.fib 11+Nat.fib j^2<(m+1)^2) :
    ∃ p s t : ℕ, AtHit (m^2+Nat.fib 11+Nat.fib j^2) p s t ∧
      (A154258.AxisObstruction.Axis (gap p) ∨ p∈designated) := by
  by_cases eq2 : j=2
  · subst j
    exact cover11_2
  by_cases eq3 : j=3
  · subst j
    exact cover11_3
  by_cases eq4 : j=4
  · subst j
    exact cover11_4
  by_cases eq5 : j=5
  · subst j
    exact cover11_5
  by_cases eq6 : j=6
  · subst j
    exact cover11_6
  by_cases eq7 : j=7
  · subst j
    exact cover11_7
  by_cases eq8 : j=8
  · subst j
    exact cover11_8
  by_cases eq9 : j=9
  · subst j
    exact cover11_9
  by_cases eq10 : j=10
  · subst j
    exact cover11_10
  by_cases eq11 : j=11
  · subst j
    exact cover11_11
  by_cases eq12 : j=12
  · subst j
    exact cover11_12
  omega


private theorem cover12_2 : ∃ p s t : ℕ, AtHit (m^2+Nat.fib 12+Nat.fib 2^2) p s t ∧
    (A154258.AxisObstruction.Axis (gap p) ∨ p∈designated) := by
  refine ⟨367987481,12,4,⟨prime367987481,by decide +kernel⟩,?_⟩
  exact Or.inl ⟨4,2,by decide,by decide,Or.inr (by decide +kernel)⟩

private theorem cover12_4 : ∃ p s t : ℕ, AtHit (m^2+Nat.fib 12+Nat.fib 4^2) p s t ∧
    (A154258.AxisObstruction.Axis (gap p) ∨ p∈designated) := by
  refine ⟨367987471,3,7,⟨prime367987471,by decide +kernel⟩,?_⟩
  exact Or.inl ⟨8,4,by decide,by decide,Or.inl (by decide +kernel)⟩

private theorem cover12_5 : ∃ p s t : ℕ, AtHit (m^2+Nat.fib 12+Nat.fib 5^2) p s t ∧
    (A154258.AxisObstruction.Axis (gap p) ∨ p∈designated) := by
  refine ⟨367987589,5,6,⟨prime367987589,by decide +kernel⟩,?_⟩
  exact Or.inr (by decide +kernel)

private theorem cover12_7 : ∃ p s t : ℕ, AtHit (m^2+Nat.fib 12+Nat.fib 7^2) p s t ∧
    (A154258.AxisObstruction.Axis (gap p) ∨ p∈designated) := by
  refine ⟨367986557,11,9,⟨prime367986557,by decide +kernel⟩,?_⟩
  exact Or.inl ⟨16,10,by decide,by decide,Or.inl (by decide +kernel)⟩

private theorem cover12_8 : ∃ p s t : ℕ, AtHit (m^2+Nat.fib 12+Nat.fib 8^2) p s t ∧
    (A154258.AxisObstruction.Axis (gap p) ∨ p∈designated) := by
  refine ⟨367987871,9,7,⟨prime367987871,by decide +kernel⟩,?_⟩
  exact Or.inr (by decide +kernel)

private theorem cover12_10 : ∃ p s t : ℕ, AtHit (m^2+Nat.fib 12+Nat.fib 10^2) p s t ∧
    (A154258.AxisObstruction.Axis (gap p) ∨ p∈designated) := by
  refine ⟨367990039,15,4,⟨prime367990039,by decide +kernel⟩,?_⟩
  exact Or.inl ⟨18,9,by decide,by decide,Or.inl (by decide +kernel)⟩

private theorem cover12_11 : ∃ p s t : ℕ, AtHit (m^2+Nat.fib 12+Nat.fib 11^2) p s t ∧
    (A154258.AxisObstruction.Axis (gap p) ∨ p∈designated) := by
  refine ⟨367995317,13,3,⟨prime367995317,by decide +kernel⟩,?_⟩
  exact Or.inr (by decide +kernel)

theorem coverColumn12 (j : ℕ) (lo : 1<j) (hi : j<13)
    (par : Nat.fib 12%2=1 ∨ Nat.fib j%2=1) (cap : m^2+Nat.fib 12+Nat.fib j^2<(m+1)^2) :
    ∃ p s t : ℕ, AtHit (m^2+Nat.fib 12+Nat.fib j^2) p s t ∧
      (A154258.AxisObstruction.Axis (gap p) ∨ p∈designated) := by
  by_cases eq2 : j=2
  · subst j
    exact cover12_2
  by_cases eq3 : j=3
  · subst j
    exact False.elim ((by decide +kernel : ¬(Nat.fib 12%2=1 ∨ Nat.fib 3%2=1)) par)
  by_cases eq4 : j=4
  · subst j
    exact cover12_4
  by_cases eq5 : j=5
  · subst j
    exact cover12_5
  by_cases eq6 : j=6
  · subst j
    exact False.elim ((by decide +kernel : ¬(Nat.fib 12%2=1 ∨ Nat.fib 6%2=1)) par)
  by_cases eq7 : j=7
  · subst j
    exact cover12_7
  by_cases eq8 : j=8
  · subst j
    exact cover12_8
  by_cases eq9 : j=9
  · subst j
    exact False.elim ((by decide +kernel : ¬(Nat.fib 12%2=1 ∨ Nat.fib 9%2=1)) par)
  by_cases eq10 : j=10
  · subst j
    exact cover12_10
  by_cases eq11 : j=11
  · subst j
    exact cover12_11
  by_cases eq12 : j=12
  · subst j
    exact False.elim ((by decide +kernel : ¬(Nat.fib 12%2=1 ∨ Nat.fib 12%2=1)) par)
  omega


private theorem cover13_2 : ∃ p s t : ℕ, AtHit (m^2+Nat.fib 13+Nat.fib 2^2) p s t ∧
    (A154258.AxisObstruction.Axis (gap p) ∨ p∈designated) := by
  refine ⟨367987481,13,4,⟨prime367987481,by decide +kernel⟩,?_⟩
  exact Or.inl ⟨4,2,by decide,by decide,Or.inr (by decide +kernel)⟩

private theorem cover13_3 : ∃ p s t : ℕ, AtHit (m^2+Nat.fib 13+Nat.fib 3^2) p s t ∧
    (A154258.AxisObstruction.Axis (gap p) ∨ p∈designated) := by
  refine ⟨367987091,15,5,⟨prime367987091,by decide +kernel⟩,?_⟩
  exact Or.inr (by decide +kernel)

private theorem cover13_4 : ∃ p s t : ℕ, AtHit (m^2+Nat.fib 13+Nat.fib 4^2) p s t ∧
    (A154258.AxisObstruction.Axis (gap p) ∨ p∈designated) := by
  refine ⟨367866329,26,4,⟨prime367866329,by decide +kernel⟩,?_⟩
  exact Or.inl ⟨26,13,by decide,by decide,Or.inl (by decide +kernel)⟩

private theorem cover13_5 : ∃ p s t : ℕ, AtHit (m^2+Nat.fib 13+Nat.fib 5^2) p s t ∧
    (A154258.AxisObstruction.Axis (gap p) ∨ p∈designated) := by
  refine ⟨367987513,13,2,⟨prime367987513,by decide +kernel⟩,?_⟩
  exact Or.inl ⟨5,2,by decide,by decide,Or.inr (by decide +kernel)⟩

private theorem cover13_6 : ∃ p s t : ℕ, AtHit (m^2+Nat.fib 13+Nat.fib 6^2) p s t ∧
    (A154258.AxisObstruction.Axis (gap p) ∨ p∈designated) := by
  refine ⟨248172637,13,21,⟨prime248172637,by decide +kernel⟩,?_⟩
  exact Or.inl ⟨21,6,by decide,by decide,Or.inr (by decide +kernel)⟩

private theorem cover13_7 : ∃ p s t : ℕ, AtHit (m^2+Nat.fib 13+Nat.fib 7^2) p s t ∧
    (A154258.AxisObstruction.Axis (gap p) ∨ p∈designated) := by
  refine ⟨367987513,14,2,⟨prime367987513,by decide +kernel⟩,?_⟩
  exact Or.inl ⟨5,2,by decide,by decide,Or.inr (by decide +kernel)⟩

private theorem cover13_8 : ∃ p s t : ℕ, AtHit (m^2+Nat.fib 13+Nat.fib 8^2) p s t ∧
    (A154258.AxisObstruction.Axis (gap p) ∨ p∈designated) := by
  refine ⟨367986557,17,4,⟨prime367986557,by decide +kernel⟩,?_⟩
  exact Or.inl ⟨16,10,by decide,by decide,Or.inl (by decide +kernel)⟩

private theorem cover13_9 : ∃ p s t : ℕ, AtHit (m^2+Nat.fib 13+Nat.fib 9^2) p s t ∧
    (A154258.AxisObstruction.Axis (gap p) ∨ p∈designated) := by
  refine ⟨367988581,13,6,⟨prime367988581,by decide +kernel⟩,?_⟩
  exact Or.inl ⟨9,6,by decide,by decide,Or.inr (by decide +kernel)⟩

private theorem cover13_10 : ∃ p s t : ℕ, AtHit (m^2+Nat.fib 13+Nat.fib 10^2) p s t ∧
    (A154258.AxisObstruction.Axis (gap p) ∨ p∈designated) := by
  refine ⟨367986557,19,4,⟨prime367986557,by decide +kernel⟩,?_⟩
  exact Or.inl ⟨16,10,by decide,by decide,Or.inl (by decide +kernel)⟩

private theorem cover13_11 : ∃ p s t : ℕ, AtHit (m^2+Nat.fib 13+Nat.fib 11^2) p s t ∧
    (A154258.AxisObstruction.Axis (gap p) ∨ p∈designated) := by
  refine ⟨367993877,17,7,⟨prime367993877,by decide +kernel⟩,?_⟩
  exact Or.inl ⟨20,14,by decide,by decide,Or.inl (by decide +kernel)⟩

private theorem cover13_12 : ∃ p s t : ℕ, AtHit (m^2+Nat.fib 13+Nat.fib 12^2) p s t ∧
    (A154258.AxisObstruction.Axis (gap p) ∨ p∈designated) := by
  refine ⟨367866329,26,12,⟨prime367866329,by decide +kernel⟩,?_⟩
  exact Or.inl ⟨26,13,by decide,by decide,Or.inl (by decide +kernel)⟩

theorem coverColumn13 (j : ℕ) (lo : 1<j) (hi : j<13)
    (par : Nat.fib 13%2=1 ∨ Nat.fib j%2=1) (cap : m^2+Nat.fib 13+Nat.fib j^2<(m+1)^2) :
    ∃ p s t : ℕ, AtHit (m^2+Nat.fib 13+Nat.fib j^2) p s t ∧
      (A154258.AxisObstruction.Axis (gap p) ∨ p∈designated) := by
  by_cases eq2 : j=2
  · subst j
    exact cover13_2
  by_cases eq3 : j=3
  · subst j
    exact cover13_3
  by_cases eq4 : j=4
  · subst j
    exact cover13_4
  by_cases eq5 : j=5
  · subst j
    exact cover13_5
  by_cases eq6 : j=6
  · subst j
    exact cover13_6
  by_cases eq7 : j=7
  · subst j
    exact cover13_7
  by_cases eq8 : j=8
  · subst j
    exact cover13_8
  by_cases eq9 : j=9
  · subst j
    exact cover13_9
  by_cases eq10 : j=10
  · subst j
    exact cover13_10
  by_cases eq11 : j=11
  · subst j
    exact cover13_11
  by_cases eq12 : j=12
  · subst j
    exact cover13_12
  omega


end A154258.TwelvePrimes
