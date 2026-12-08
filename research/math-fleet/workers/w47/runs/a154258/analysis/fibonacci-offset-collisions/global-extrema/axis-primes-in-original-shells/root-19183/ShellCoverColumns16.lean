import ShellCoverDefs

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace A154258.TwelvePrimes

private theorem cover14_2 : ∃ p s t : ℕ, AtHit (m^2+Nat.fib 14+Nat.fib 2^2) p s t ∧
    (A154258.AxisObstruction.Axis (gap p) ∨ p∈designated) := by
  refine ⟨367987481,14,4,⟨prime367987481,by decide +kernel⟩,?_⟩
  exact Or.inl ⟨4,2,by decide,by decide,Or.inr (by decide +kernel)⟩

private theorem cover14_3 : ∃ p s t : ℕ, AtHit (m^2+Nat.fib 14+Nat.fib 3^2) p s t ∧
    (A154258.AxisObstruction.Axis (gap p) ∨ p∈designated) := by
  refine ⟨367986701,7,9,⟨prime367986701,by decide +kernel⟩,?_⟩
  exact Or.inr (by decide +kernel)

private theorem cover14_4 : ∃ p s t : ℕ, AtHit (m^2+Nat.fib 14+Nat.fib 4^2) p s t ∧
    (A154258.AxisObstruction.Axis (gap p) ∨ p∈designated) := by
  refine ⟨367987871,4,2,⟨prime367987871,by decide +kernel⟩,?_⟩
  exact Or.inr (by decide +kernel)

private theorem cover14_5 : ∃ p s t : ℕ, AtHit (m^2+Nat.fib 14+Nat.fib 5^2) p s t ∧
    (A154258.AxisObstruction.Axis (gap p) ∨ p∈designated) := by
  refine ⟨367987513,14,2,⟨prime367987513,by decide +kernel⟩,?_⟩
  exact Or.inl ⟨5,2,by decide,by decide,Or.inr (by decide +kernel)⟩

private theorem cover14_6 : ∃ p s t : ℕ, AtHit (m^2+Nat.fib 14+Nat.fib 6^2) p s t ∧
    (A154258.AxisObstruction.Axis (gap p) ∨ p∈designated) := by
  refine ⟨367987871,10,3,⟨prime367987871,by decide +kernel⟩,?_⟩
  exact Or.inr (by decide +kernel)

private theorem cover14_7 : ∃ p s t : ℕ, AtHit (m^2+Nat.fib 14+Nat.fib 7^2) p s t ∧
    (A154258.AxisObstruction.Axis (gap p) ∨ p∈designated) := by
  refine ⟨367987589,5,8,⟨prime367987589,by decide +kernel⟩,?_⟩
  exact Or.inr (by decide +kernel)

private theorem cover14_8 : ∃ p s t : ℕ, AtHit (m^2+Nat.fib 14+Nat.fib 8^2) p s t ∧
    (A154258.AxisObstruction.Axis (gap p) ∨ p∈designated) := by
  refine ⟨367986701,17,4,⟨prime367986701,by decide +kernel⟩,?_⟩
  exact Or.inr (by decide +kernel)

private theorem cover14_9 : ∃ p s t : ℕ, AtHit (m^2+Nat.fib 14+Nat.fib 9^2) p s t ∧
    (A154258.AxisObstruction.Axis (gap p) ∨ p∈designated) := by
  refine ⟨367988581,14,6,⟨prime367988581,by decide +kernel⟩,?_⟩
  exact Or.inl ⟨9,6,by decide,by decide,Or.inr (by decide +kernel)⟩

private theorem cover14_10 : ∃ p s t : ℕ, AtHit (m^2+Nat.fib 14+Nat.fib 10^2) p s t ∧
    (A154258.AxisObstruction.Axis (gap p) ∨ p∈designated) := by
  refine ⟨367986701,19,4,⟨prime367986701,by decide +kernel⟩,?_⟩
  exact Or.inr (by decide +kernel)

private theorem cover14_11 : ∃ p s t : ℕ, AtHit (m^2+Nat.fib 14+Nat.fib 11^2) p s t ∧
    (A154258.AxisObstruction.Axis (gap p) ∨ p∈designated) := by
  refine ⟨367988581,20,8,⟨prime367988581,by decide +kernel⟩,?_⟩
  exact Or.inl ⟨9,6,by decide,by decide,Or.inr (by decide +kernel)⟩

private theorem cover14_12 : ∃ p s t : ℕ, AtHit (m^2+Nat.fib 14+Nat.fib 12^2) p s t ∧
    (A154258.AxisObstruction.Axis (gap p) ∨ p∈designated) := by
  refine ⟨367866329,12,14,⟨prime367866329,by decide +kernel⟩,?_⟩
  exact Or.inl ⟨26,13,by decide,by decide,Or.inl (by decide +kernel)⟩

theorem coverColumn14 (j : ℕ) (lo : 1<j) (hi : j<13)
    (par : Nat.fib 14%2=1 ∨ Nat.fib j%2=1) (cap : m^2+Nat.fib 14+Nat.fib j^2<(m+1)^2) :
    ∃ p s t : ℕ, AtHit (m^2+Nat.fib 14+Nat.fib j^2) p s t ∧
      (A154258.AxisObstruction.Axis (gap p) ∨ p∈designated) := by
  by_cases eq2 : j=2
  · subst j
    exact cover14_2
  by_cases eq3 : j=3
  · subst j
    exact cover14_3
  by_cases eq4 : j=4
  · subst j
    exact cover14_4
  by_cases eq5 : j=5
  · subst j
    exact cover14_5
  by_cases eq6 : j=6
  · subst j
    exact cover14_6
  by_cases eq7 : j=7
  · subst j
    exact cover14_7
  by_cases eq8 : j=8
  · subst j
    exact cover14_8
  by_cases eq9 : j=9
  · subst j
    exact cover14_9
  by_cases eq10 : j=10
  · subst j
    exact cover14_10
  by_cases eq11 : j=11
  · subst j
    exact cover14_11
  by_cases eq12 : j=12
  · subst j
    exact cover14_12
  omega


private theorem cover15_2 : ∃ p s t : ℕ, AtHit (m^2+Nat.fib 15+Nat.fib 2^2) p s t ∧
    (A154258.AxisObstruction.Axis (gap p) ∨ p∈designated) := by
  refine ⟨367987481,15,4,⟨prime367987481,by decide +kernel⟩,?_⟩
  exact Or.inl ⟨4,2,by decide,by decide,Or.inr (by decide +kernel)⟩

private theorem cover15_4 : ∃ p s t : ℕ, AtHit (m^2+Nat.fib 15+Nat.fib 4^2) p s t ∧
    (A154258.AxisObstruction.Axis (gap p) ∨ p∈designated) := by
  refine ⟨367987871,13,3,⟨prime367987871,by decide +kernel⟩,?_⟩
  exact Or.inr (by decide +kernel)

private theorem cover15_5 : ∃ p s t : ℕ, AtHit (m^2+Nat.fib 15+Nat.fib 5^2) p s t ∧
    (A154258.AxisObstruction.Axis (gap p) ∨ p∈designated) := by
  refine ⟨367987513,15,2,⟨prime367987513,by decide +kernel⟩,?_⟩
  exact Or.inl ⟨5,2,by decide,by decide,Or.inr (by decide +kernel)⟩

private theorem cover15_7 : ∃ p s t : ℕ, AtHit (m^2+Nat.fib 15+Nat.fib 7^2) p s t ∧
    (A154258.AxisObstruction.Axis (gap p) ∨ p∈designated) := by
  refine ⟨367987091,8,9,⟨prime367987091,by decide +kernel⟩,?_⟩
  exact Or.inr (by decide +kernel)

private theorem cover15_8 : ∃ p s t : ℕ, AtHit (m^2+Nat.fib 15+Nat.fib 8^2) p s t ∧
    (A154258.AxisObstruction.Axis (gap p) ∨ p∈designated) := by
  refine ⟨365438131,32,15,⟨prime365438131,by decide +kernel⟩,?_⟩
  exact Or.inr (by decide +kernel)

private theorem cover15_10 : ∃ p s t : ℕ, AtHit (m^2+Nat.fib 15+Nat.fib 10^2) p s t ∧
    (A154258.AxisObstruction.Axis (gap p) ∨ p∈designated) := by
  refine ⟨365438131,18,17,⟨prime365438131,by decide +kernel⟩,?_⟩
  exact Or.inr (by decide +kernel)

private theorem cover15_11 : ∃ p s t : ℕ, AtHit (m^2+Nat.fib 15+Nat.fib 11^2) p s t ∧
    (A154258.AxisObstruction.Axis (gap p) ∨ p∈designated) := by
  refine ⟨367995851,12,5,⟨prime367995851,by decide +kernel⟩,?_⟩
  exact Or.inl ⟨21,18,by decide,by decide,Or.inl (by decide +kernel)⟩

theorem coverColumn15 (j : ℕ) (lo : 1<j) (hi : j<13)
    (par : Nat.fib 15%2=1 ∨ Nat.fib j%2=1) (cap : m^2+Nat.fib 15+Nat.fib j^2<(m+1)^2) :
    ∃ p s t : ℕ, AtHit (m^2+Nat.fib 15+Nat.fib j^2) p s t ∧
      (A154258.AxisObstruction.Axis (gap p) ∨ p∈designated) := by
  by_cases eq2 : j=2
  · subst j
    exact cover15_2
  by_cases eq3 : j=3
  · subst j
    exact False.elim ((by decide +kernel : ¬(Nat.fib 15%2=1 ∨ Nat.fib 3%2=1)) par)
  by_cases eq4 : j=4
  · subst j
    exact cover15_4
  by_cases eq5 : j=5
  · subst j
    exact cover15_5
  by_cases eq6 : j=6
  · subst j
    exact False.elim ((by decide +kernel : ¬(Nat.fib 15%2=1 ∨ Nat.fib 6%2=1)) par)
  by_cases eq7 : j=7
  · subst j
    exact cover15_7
  by_cases eq8 : j=8
  · subst j
    exact cover15_8
  by_cases eq9 : j=9
  · subst j
    exact False.elim ((by decide +kernel : ¬(Nat.fib 15%2=1 ∨ Nat.fib 9%2=1)) par)
  by_cases eq10 : j=10
  · subst j
    exact cover15_10
  by_cases eq11 : j=11
  · subst j
    exact cover15_11
  by_cases eq12 : j=12
  · subst j
    exact False.elim ((by decide +kernel : ¬(Nat.fib 15%2=1 ∨ Nat.fib 12%2=1)) par)
  omega


private theorem cover16_2 : ∃ p s t : ℕ, AtHit (m^2+Nat.fib 16+Nat.fib 2^2) p s t ∧
    (A154258.AxisObstruction.Axis (gap p) ∨ p∈designated) := by
  refine ⟨367987481,16,4,⟨prime367987481,by decide +kernel⟩,?_⟩
  exact Or.inl ⟨4,2,by decide,by decide,Or.inr (by decide +kernel)⟩

private theorem cover16_3 : ∃ p s t : ℕ, AtHit (m^2+Nat.fib 16+Nat.fib 3^2) p s t ∧
    (A154258.AxisObstruction.Axis (gap p) ∨ p∈designated) := by
  refine ⟨367987091,13,9,⟨prime367987091,by decide +kernel⟩,?_⟩
  exact Or.inr (by decide +kernel)

private theorem cover16_4 : ∃ p s t : ℕ, AtHit (m^2+Nat.fib 16+Nat.fib 4^2) p s t ∧
    (A154258.AxisObstruction.Axis (gap p) ∨ p∈designated) := by
  refine ⟨265654321,40,4,⟨prime265654321,by decide +kernel⟩,?_⟩
  exact Or.inl ⟨40,16,by decide,by decide,Or.inl (by decide +kernel)⟩

private theorem cover16_5 : ∃ p s t : ℕ, AtHit (m^2+Nat.fib 16+Nat.fib 5^2) p s t ∧
    (A154258.AxisObstruction.Axis (gap p) ∨ p∈designated) := by
  refine ⟨367987513,16,2,⟨prime367987513,by decide +kernel⟩,?_⟩
  exact Or.inl ⟨5,2,by decide,by decide,Or.inr (by decide +kernel)⟩

private theorem cover16_6 : ∃ p s t : ℕ, AtHit (m^2+Nat.fib 16+Nat.fib 6^2) p s t ∧
    (A154258.AxisObstruction.Axis (gap p) ∨ p∈designated) := by
  refine ⟨365438131,32,15,⟨prime365438131,by decide +kernel⟩,?_⟩
  exact Or.inr (by decide +kernel)

private theorem cover16_7 : ∃ p s t : ℕ, AtHit (m^2+Nat.fib 16+Nat.fib 7^2) p s t ∧
    (A154258.AxisObstruction.Axis (gap p) ∨ p∈designated) := by
  refine ⟨367988581,10,4,⟨prime367988581,by decide +kernel⟩,?_⟩
  exact Or.inl ⟨9,6,by decide,by decide,Or.inr (by decide +kernel)⟩

private theorem cover16_8 : ∃ p s t : ℕ, AtHit (m^2+Nat.fib 16+Nat.fib 8^2) p s t ∧
    (A154258.AxisObstruction.Axis (gap p) ∨ p∈designated) := by
  refine ⟨365438131,14,17,⟨prime365438131,by decide +kernel⟩,?_⟩
  exact Or.inr (by decide +kernel)

private theorem cover16_9 : ∃ p s t : ℕ, AtHit (m^2+Nat.fib 16+Nat.fib 9^2) p s t ∧
    (A154258.AxisObstruction.Axis (gap p) ∨ p∈designated) := by
  refine ⟨367988581,16,6,⟨prime367988581,by decide +kernel⟩,?_⟩
  exact Or.inl ⟨9,6,by decide,by decide,Or.inr (by decide +kernel)⟩

private theorem cover16_10 : ∃ p s t : ℕ, AtHit (m^2+Nat.fib 16+Nat.fib 10^2) p s t ∧
    (A154258.AxisObstruction.Axis (gap p) ∨ p∈designated) := by
  refine ⟨265654321,40,10,⟨prime265654321,by decide +kernel⟩,?_⟩
  exact Or.inl ⟨40,16,by decide,by decide,Or.inl (by decide +kernel)⟩

private theorem cover16_11 : ∃ p s t : ℕ, AtHit (m^2+Nat.fib 16+Nat.fib 11^2) p s t ∧
    (A154258.AxisObstruction.Axis (gap p) ∨ p∈designated) := by
  refine ⟨367995851,14,7,⟨prime367995851,by decide +kernel⟩,?_⟩
  exact Or.inl ⟨21,18,by decide,by decide,Or.inl (by decide +kernel)⟩

private theorem cover16_12 : ∃ p s t : ℕ, AtHit (m^2+Nat.fib 16+Nat.fib 12^2) p s t ∧
    (A154258.AxisObstruction.Axis (gap p) ∨ p∈designated) := by
  refine ⟨265654321,40,12,⟨prime265654321,by decide +kernel⟩,?_⟩
  exact Or.inl ⟨40,16,by decide,by decide,Or.inl (by decide +kernel)⟩

theorem coverColumn16 (j : ℕ) (lo : 1<j) (hi : j<13)
    (par : Nat.fib 16%2=1 ∨ Nat.fib j%2=1) (cap : m^2+Nat.fib 16+Nat.fib j^2<(m+1)^2) :
    ∃ p s t : ℕ, AtHit (m^2+Nat.fib 16+Nat.fib j^2) p s t ∧
      (A154258.AxisObstruction.Axis (gap p) ∨ p∈designated) := by
  by_cases eq2 : j=2
  · subst j
    exact cover16_2
  by_cases eq3 : j=3
  · subst j
    exact cover16_3
  by_cases eq4 : j=4
  · subst j
    exact cover16_4
  by_cases eq5 : j=5
  · subst j
    exact cover16_5
  by_cases eq6 : j=6
  · subst j
    exact cover16_6
  by_cases eq7 : j=7
  · subst j
    exact cover16_7
  by_cases eq8 : j=8
  · subst j
    exact cover16_8
  by_cases eq9 : j=9
  · subst j
    exact cover16_9
  by_cases eq10 : j=10
  · subst j
    exact cover16_10
  by_cases eq11 : j=11
  · subst j
    exact cover16_11
  by_cases eq12 : j=12
  · subst j
    exact cover16_12
  omega


end A154258.TwelvePrimes
