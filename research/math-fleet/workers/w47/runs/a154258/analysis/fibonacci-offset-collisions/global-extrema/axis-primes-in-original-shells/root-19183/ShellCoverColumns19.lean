import ShellCoverDefs

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace A154258.TwelvePrimes

private theorem cover17_2 : ∃ p s t : ℕ, AtHit (m^2+Nat.fib 17+Nat.fib 2^2) p s t ∧
    (A154258.AxisObstruction.Axis (gap p) ∨ p∈designated) := by
  refine ⟨367987481,17,4,⟨prime367987481,by decide +kernel⟩,?_⟩
  exact Or.inl ⟨4,2,by decide,by decide,Or.inr (by decide +kernel)⟩

private theorem cover17_3 : ∃ p s t : ℕ, AtHit (m^2+Nat.fib 17+Nat.fib 3^2) p s t ∧
    (A154258.AxisObstruction.Axis (gap p) ∨ p∈designated) := by
  refine ⟨361310437,17,18,⟨prime361310437,by decide +kernel⟩,?_⟩
  exact Or.inl ⟨18,3,by decide,by decide,Or.inr (by decide +kernel)⟩

private theorem cover17_4 : ∃ p s t : ℕ, AtHit (m^2+Nat.fib 17+Nat.fib 4^2) p s t ∧
    (A154258.AxisObstruction.Axis (gap p) ∨ p∈designated) := by
  refine ⟨367976993,19,11,⟨prime367976993,by decide +kernel⟩,?_⟩
  exact Or.inr (by decide +kernel)

private theorem cover17_5 : ∃ p s t : ℕ, AtHit (m^2+Nat.fib 17+Nat.fib 5^2) p s t ∧
    (A154258.AxisObstruction.Axis (gap p) ∨ p∈designated) := by
  refine ⟨367988581,11,8,⟨prime367988581,by decide +kernel⟩,?_⟩
  exact Or.inl ⟨9,6,by decide,by decide,Or.inr (by decide +kernel)⟩

private theorem cover17_6 : ∃ p s t : ℕ, AtHit (m^2+Nat.fib 17+Nat.fib 6^2) p s t ∧
    (A154258.AxisObstruction.Axis (gap p) ∨ p∈designated) := by
  refine ⟨365438131,15,17,⟨prime365438131,by decide +kernel⟩,?_⟩
  exact Or.inr (by decide +kernel)

private theorem cover17_7 : ∃ p s t : ℕ, AtHit (m^2+Nat.fib 17+Nat.fib 7^2) p s t ∧
    (A154258.AxisObstruction.Axis (gap p) ∨ p∈designated) := by
  refine ⟨367988581,13,8,⟨prime367988581,by decide +kernel⟩,?_⟩
  exact Or.inl ⟨9,6,by decide,by decide,Or.inr (by decide +kernel)⟩

private theorem cover17_8 : ∃ p s t : ℕ, AtHit (m^2+Nat.fib 17+Nat.fib 8^2) p s t ∧
    (A154258.AxisObstruction.Axis (gap p) ∨ p∈designated) := by
  refine ⟨365438131,16,17,⟨prime365438131,by decide +kernel⟩,?_⟩
  exact Or.inr (by decide +kernel)

private theorem cover17_9 : ∃ p s t : ℕ, AtHit (m^2+Nat.fib 17+Nat.fib 9^2) p s t ∧
    (A154258.AxisObstruction.Axis (gap p) ∨ p∈designated) := by
  refine ⟨367990039,9,7,⟨prime367990039,by decide +kernel⟩,?_⟩
  exact Or.inl ⟨18,9,by decide,by decide,Or.inl (by decide +kernel)⟩

private theorem cover17_10 : ∃ p s t : ℕ, AtHit (m^2+Nat.fib 17+Nat.fib 10^2) p s t ∧
    (A154258.AxisObstruction.Axis (gap p) ∨ p∈designated) := by
  refine ⟨202411529,41,8,⟨prime202411529,by decide +kernel⟩,?_⟩
  exact Or.inl ⟨41,19,by decide,by decide,Or.inl (by decide +kernel)⟩

private theorem cover17_11 : ∃ p s t : ℕ, AtHit (m^2+Nat.fib 17+Nat.fib 11^2) p s t ∧
    (A154258.AxisObstruction.Axis (gap p) ∨ p∈designated) := by
  refine ⟨367995851,16,7,⟨prime367995851,by decide +kernel⟩,?_⟩
  exact Or.inl ⟨21,18,by decide,by decide,Or.inl (by decide +kernel)⟩

private theorem cover17_12 : ∃ p s t : ℕ, AtHit (m^2+Nat.fib 17+Nat.fib 12^2) p s t ∧
    (A154258.AxisObstruction.Axis (gap p) ∨ p∈designated) := by
  refine ⟨367995851,21,10,⟨prime367995851,by decide +kernel⟩,?_⟩
  exact Or.inl ⟨21,18,by decide,by decide,Or.inl (by decide +kernel)⟩

theorem coverColumn17 (j : ℕ) (lo : 1<j) (hi : j<13)
    (par : Nat.fib 17%2=1 ∨ Nat.fib j%2=1) (cap : m^2+Nat.fib 17+Nat.fib j^2<(m+1)^2) :
    ∃ p s t : ℕ, AtHit (m^2+Nat.fib 17+Nat.fib j^2) p s t ∧
      (A154258.AxisObstruction.Axis (gap p) ∨ p∈designated) := by
  by_cases eq2 : j=2
  · subst j
    exact cover17_2
  by_cases eq3 : j=3
  · subst j
    exact cover17_3
  by_cases eq4 : j=4
  · subst j
    exact cover17_4
  by_cases eq5 : j=5
  · subst j
    exact cover17_5
  by_cases eq6 : j=6
  · subst j
    exact cover17_6
  by_cases eq7 : j=7
  · subst j
    exact cover17_7
  by_cases eq8 : j=8
  · subst j
    exact cover17_8
  by_cases eq9 : j=9
  · subst j
    exact cover17_9
  by_cases eq10 : j=10
  · subst j
    exact cover17_10
  by_cases eq11 : j=11
  · subst j
    exact cover17_11
  by_cases eq12 : j=12
  · subst j
    exact cover17_12
  omega


private theorem cover18_2 : ∃ p s t : ℕ, AtHit (m^2+Nat.fib 18+Nat.fib 2^2) p s t ∧
    (A154258.AxisObstruction.Axis (gap p) ∨ p∈designated) := by
  refine ⟨367990039,9,2,⟨prime367990039,by decide +kernel⟩,?_⟩
  exact Or.inl ⟨18,9,by decide,by decide,Or.inl (by decide +kernel)⟩

private theorem cover18_4 : ∃ p s t : ℕ, AtHit (m^2+Nat.fib 18+Nat.fib 4^2) p s t ∧
    (A154258.AxisObstruction.Axis (gap p) ∨ p∈designated) := by
  refine ⟨367990039,9,4,⟨prime367990039,by decide +kernel⟩,?_⟩
  exact Or.inl ⟨18,9,by decide,by decide,Or.inl (by decide +kernel)⟩

private theorem cover18_5 : ∃ p s t : ℕ, AtHit (m^2+Nat.fib 18+Nat.fib 5^2) p s t ∧
    (A154258.AxisObstruction.Axis (gap p) ∨ p∈designated) := by
  refine ⟨367990039,10,3,⟨prime367990039,by decide +kernel⟩,?_⟩
  exact Or.inl ⟨18,9,by decide,by decide,Or.inl (by decide +kernel)⟩

private theorem cover18_7 : ∃ p s t : ℕ, AtHit (m^2+Nat.fib 18+Nat.fib 7^2) p s t ∧
    (A154258.AxisObstruction.Axis (gap p) ∨ p∈designated) := by
  refine ⟨367990039,9,7,⟨prime367990039,by decide +kernel⟩,?_⟩
  exact Or.inl ⟨18,9,by decide,by decide,Or.inl (by decide +kernel)⟩

private theorem cover18_8 : ∃ p s t : ℕ, AtHit (m^2+Nat.fib 18+Nat.fib 8^2) p s t ∧
    (A154258.AxisObstruction.Axis (gap p) ∨ p∈designated) := by
  refine ⟨367987481,6,10,⟨prime367987481,by decide +kernel⟩,?_⟩
  exact Or.inl ⟨4,2,by decide,by decide,Or.inr (by decide +kernel)⟩

private theorem cover18_10 : ∃ p s t : ℕ, AtHit (m^2+Nat.fib 18+Nat.fib 10^2) p s t ∧
    (A154258.AxisObstruction.Axis (gap p) ∨ p∈designated) := by
  refine ⟨367990039,9,10,⟨prime367990039,by decide +kernel⟩,?_⟩
  exact Or.inl ⟨18,9,by decide,by decide,Or.inl (by decide +kernel)⟩

private theorem cover18_11 : ∃ p s t : ℕ, AtHit (m^2+Nat.fib 18+Nat.fib 11^2) p s t ∧
    (A154258.AxisObstruction.Axis (gap p) ∨ p∈designated) := by
  refine ⟨367990039,9,11,⟨prime367990039,by decide +kernel⟩,?_⟩
  exact Or.inl ⟨18,9,by decide,by decide,Or.inl (by decide +kernel)⟩

theorem coverColumn18 (j : ℕ) (lo : 1<j) (hi : j<13)
    (par : Nat.fib 18%2=1 ∨ Nat.fib j%2=1) (cap : m^2+Nat.fib 18+Nat.fib j^2<(m+1)^2) :
    ∃ p s t : ℕ, AtHit (m^2+Nat.fib 18+Nat.fib j^2) p s t ∧
      (A154258.AxisObstruction.Axis (gap p) ∨ p∈designated) := by
  by_cases eq2 : j=2
  · subst j
    exact cover18_2
  by_cases eq3 : j=3
  · subst j
    exact False.elim ((by decide +kernel : ¬(Nat.fib 18%2=1 ∨ Nat.fib 3%2=1)) par)
  by_cases eq4 : j=4
  · subst j
    exact cover18_4
  by_cases eq5 : j=5
  · subst j
    exact cover18_5
  by_cases eq6 : j=6
  · subst j
    exact False.elim ((by decide +kernel : ¬(Nat.fib 18%2=1 ∨ Nat.fib 6%2=1)) par)
  by_cases eq7 : j=7
  · subst j
    exact cover18_7
  by_cases eq8 : j=8
  · subst j
    exact cover18_8
  by_cases eq9 : j=9
  · subst j
    exact False.elim ((by decide +kernel : ¬(Nat.fib 18%2=1 ∨ Nat.fib 9%2=1)) par)
  by_cases eq10 : j=10
  · subst j
    exact cover18_10
  by_cases eq11 : j=11
  · subst j
    exact cover18_11
  by_cases eq12 : j=12
  · subst j
    exact False.elim ((by decide +kernel : ¬(Nat.fib 18%2=1 ∨ Nat.fib 12%2=1)) par)
  omega


private theorem cover19_2 : ∃ p s t : ℕ, AtHit (m^2+Nat.fib 19+Nat.fib 2^2) p s t ∧
    (A154258.AxisObstruction.Axis (gap p) ∨ p∈designated) := by
  refine ⟨367987481,19,4,⟨prime367987481,by decide +kernel⟩,?_⟩
  exact Or.inl ⟨4,2,by decide,by decide,Or.inr (by decide +kernel)⟩

private theorem cover19_3 : ∃ p s t : ℕ, AtHit (m^2+Nat.fib 19+Nat.fib 3^2) p s t ∧
    (A154258.AxisObstruction.Axis (gap p) ∨ p∈designated) := by
  refine ⟨361310437,19,18,⟨prime361310437,by decide +kernel⟩,?_⟩
  exact Or.inl ⟨18,3,by decide,by decide,Or.inr (by decide +kernel)⟩

private theorem cover19_4 : ∃ p s t : ℕ, AtHit (m^2+Nat.fib 19+Nat.fib 4^2) p s t ∧
    (A154258.AxisObstruction.Axis (gap p) ∨ p∈designated) := by
  refine ⟨367976993,20,11,⟨prime367976993,by decide +kernel⟩,?_⟩
  exact Or.inr (by decide +kernel)

private theorem cover19_5 : ∃ p s t : ℕ, AtHit (m^2+Nat.fib 19+Nat.fib 5^2) p s t ∧
    (A154258.AxisObstruction.Axis (gap p) ∨ p∈designated) := by
  refine ⟨367988581,11,10,⟨prime367988581,by decide +kernel⟩,?_⟩
  exact Or.inl ⟨9,6,by decide,by decide,Or.inr (by decide +kernel)⟩

private theorem cover19_6 : ∃ p s t : ℕ, AtHit (m^2+Nat.fib 19+Nat.fib 6^2) p s t ∧
    (A154258.AxisObstruction.Axis (gap p) ∨ p∈designated) := by
  refine ⟨248172637,19,21,⟨prime248172637,by decide +kernel⟩,?_⟩
  exact Or.inl ⟨21,6,by decide,by decide,Or.inr (by decide +kernel)⟩

private theorem cover19_7 : ∃ p s t : ℕ, AtHit (m^2+Nat.fib 19+Nat.fib 7^2) p s t ∧
    (A154258.AxisObstruction.Axis (gap p) ∨ p∈designated) := by
  refine ⟨367988581,13,10,⟨prime367988581,by decide +kernel⟩,?_⟩
  exact Or.inl ⟨9,6,by decide,by decide,Or.inr (by decide +kernel)⟩

private theorem cover19_8 : ∃ p s t : ℕ, AtHit (m^2+Nat.fib 19+Nat.fib 8^2) p s t ∧
    (A154258.AxisObstruction.Axis (gap p) ∨ p∈designated) := by
  refine ⟨202411529,41,8,⟨prime202411529,by decide +kernel⟩,?_⟩
  exact Or.inl ⟨41,19,by decide,by decide,Or.inl (by decide +kernel)⟩

private theorem cover19_9 : ∃ p s t : ℕ, AtHit (m^2+Nat.fib 19+Nat.fib 9^2) p s t ∧
    (A154258.AxisObstruction.Axis (gap p) ∨ p∈designated) := by
  refine ⟨367988581,19,6,⟨prime367988581,by decide +kernel⟩,?_⟩
  exact Or.inl ⟨9,6,by decide,by decide,Or.inr (by decide +kernel)⟩

private theorem cover19_10 : ∃ p s t : ℕ, AtHit (m^2+Nat.fib 19+Nat.fib 10^2) p s t ∧
    (A154258.AxisObstruction.Axis (gap p) ∨ p∈designated) := by
  refine ⟨367993877,14,8,⟨prime367993877,by decide +kernel⟩,?_⟩
  exact Or.inl ⟨20,14,by decide,by decide,Or.inl (by decide +kernel)⟩

private theorem cover19_11 : ∃ p s t : ℕ, AtHit (m^2+Nat.fib 19+Nat.fib 11^2) p s t ∧
    (A154258.AxisObstruction.Axis (gap p) ∨ p∈designated) := by
  refine ⟨202411529,41,11,⟨prime202411529,by decide +kernel⟩,?_⟩
  exact Or.inl ⟨41,19,by decide,by decide,Or.inl (by decide +kernel)⟩

private theorem cover19_12 : ∃ p s t : ℕ, AtHit (m^2+Nat.fib 19+Nat.fib 12^2) p s t ∧
    (A154258.AxisObstruction.Axis (gap p) ∨ p∈designated) := by
  refine ⟨368001019,21,8,⟨prime368001019,by decide +kernel⟩,?_⟩
  exact Or.inl ⟨22,19,by decide,by decide,Or.inl (by decide +kernel)⟩

theorem coverColumn19 (j : ℕ) (lo : 1<j) (hi : j<13)
    (par : Nat.fib 19%2=1 ∨ Nat.fib j%2=1) (cap : m^2+Nat.fib 19+Nat.fib j^2<(m+1)^2) :
    ∃ p s t : ℕ, AtHit (m^2+Nat.fib 19+Nat.fib j^2) p s t ∧
      (A154258.AxisObstruction.Axis (gap p) ∨ p∈designated) := by
  by_cases eq2 : j=2
  · subst j
    exact cover19_2
  by_cases eq3 : j=3
  · subst j
    exact cover19_3
  by_cases eq4 : j=4
  · subst j
    exact cover19_4
  by_cases eq5 : j=5
  · subst j
    exact cover19_5
  by_cases eq6 : j=6
  · subst j
    exact cover19_6
  by_cases eq7 : j=7
  · subst j
    exact cover19_7
  by_cases eq8 : j=8
  · subst j
    exact cover19_8
  by_cases eq9 : j=9
  · subst j
    exact cover19_9
  by_cases eq10 : j=10
  · subst j
    exact cover19_10
  by_cases eq11 : j=11
  · subst j
    exact cover19_11
  by_cases eq12 : j=12
  · subst j
    exact cover19_12
  omega


end A154258.TwelvePrimes
