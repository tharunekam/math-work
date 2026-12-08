import ShellCoverDefs

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace A154258.TwelvePrimes

private theorem cover8_2 : ∃ p s t : ℕ, AtHit (m^2+Nat.fib 8+Nat.fib 2^2) p s t ∧
    (A154258.AxisObstruction.Axis (gap p) ∨ p∈designated) := by
  refine ⟨367987483,4,5,⟨prime367987483,by decide +kernel⟩,?_⟩
  exact Or.inl ⟨6,3,by decide,by decide,Or.inl (by decide +kernel)⟩

private theorem cover8_3 : ∃ p s t : ℕ, AtHit (m^2+Nat.fib 8+Nat.fib 3^2) p s t ∧
    (A154258.AxisObstruction.Axis (gap p) ∨ p∈designated) := by
  refine ⟨367987481,6,5,⟨prime367987481,by decide +kernel⟩,?_⟩
  exact Or.inl ⟨4,2,by decide,by decide,Or.inr (by decide +kernel)⟩

private theorem cover8_4 : ∃ p s t : ℕ, AtHit (m^2+Nat.fib 8+Nat.fib 4^2) p s t ∧
    (A154258.AxisObstruction.Axis (gap p) ∨ p∈designated) := by
  refine ⟨367986701,14,8,⟨prime367986701,by decide +kernel⟩,?_⟩
  exact Or.inr (by decide +kernel)

private theorem cover8_5 : ∃ p s t : ℕ, AtHit (m^2+Nat.fib 8+Nat.fib 5^2) p s t ∧
    (A154258.AxisObstruction.Axis (gap p) ∨ p∈designated) := by
  refine ⟨367987091,4,8,⟨prime367987091,by decide +kernel⟩,?_⟩
  exact Or.inr (by decide +kernel)

private theorem cover8_6 : ∃ p s t : ℕ, AtHit (m^2+Nat.fib 8+Nat.fib 6^2) p s t ∧
    (A154258.AxisObstruction.Axis (gap p) ∨ p∈designated) := by
  refine ⟨248172637,8,21,⟨prime248172637,by decide +kernel⟩,?_⟩
  exact Or.inl ⟨21,6,by decide,by decide,Or.inr (by decide +kernel)⟩

private theorem cover8_7 : ∃ p s t : ℕ, AtHit (m^2+Nat.fib 8+Nat.fib 7^2) p s t ∧
    (A154258.AxisObstruction.Axis (gap p) ∨ p∈designated) := by
  refine ⟨367987589,11,2,⟨prime367987589,by decide +kernel⟩,?_⟩
  exact Or.inr (by decide +kernel)

private theorem cover8_8 : ∃ p s t : ℕ, AtHit (m^2+Nat.fib 8+Nat.fib 8^2) p s t ∧
    (A154258.AxisObstruction.Axis (gap p) ∨ p∈designated) := by
  refine ⟨367987871,10,5,⟨prime367987871,by decide +kernel⟩,?_⟩
  exact Or.inr (by decide +kernel)

private theorem cover8_9 : ∃ p s t : ℕ, AtHit (m^2+Nat.fib 8+Nat.fib 9^2) p s t ∧
    (A154258.AxisObstruction.Axis (gap p) ∨ p∈designated) := by
  refine ⟨367988581,8,6,⟨prime367988581,by decide +kernel⟩,?_⟩
  exact Or.inl ⟨9,6,by decide,by decide,Or.inr (by decide +kernel)⟩

private theorem cover8_10 : ∃ p s t : ℕ, AtHit (m^2+Nat.fib 8+Nat.fib 10^2) p s t ∧
    (A154258.AxisObstruction.Axis (gap p) ∨ p∈designated) := by
  refine ⟨248175619,40,19,⟨prime248175619,by decide +kernel⟩,?_⟩
  exact Or.inr (by decide +kernel)

private theorem cover8_11 : ∃ p s t : ℕ, AtHit (m^2+Nat.fib 8+Nat.fib 11^2) p s t ∧
    (A154258.AxisObstruction.Axis (gap p) ∨ p∈designated) := by
  refine ⟨367995317,11,5,⟨prime367995317,by decide +kernel⟩,?_⟩
  exact Or.inr (by decide +kernel)

private theorem cover8_12 : ∃ p s t : ℕ, AtHit (m^2+Nat.fib 8+Nat.fib 12^2) p s t ∧
    (A154258.AxisObstruction.Axis (gap p) ∨ p∈designated) := by
  refine ⟨248175619,22,21,⟨prime248175619,by decide +kernel⟩,?_⟩
  exact Or.inr (by decide +kernel)

theorem coverColumn8 (j : ℕ) (lo : 1<j) (hi : j<13)
    (par : Nat.fib 8%2=1 ∨ Nat.fib j%2=1) (cap : m^2+Nat.fib 8+Nat.fib j^2<(m+1)^2) :
    ∃ p s t : ℕ, AtHit (m^2+Nat.fib 8+Nat.fib j^2) p s t ∧
      (A154258.AxisObstruction.Axis (gap p) ∨ p∈designated) := by
  by_cases eq2 : j=2
  · subst j
    exact cover8_2
  by_cases eq3 : j=3
  · subst j
    exact cover8_3
  by_cases eq4 : j=4
  · subst j
    exact cover8_4
  by_cases eq5 : j=5
  · subst j
    exact cover8_5
  by_cases eq6 : j=6
  · subst j
    exact cover8_6
  by_cases eq7 : j=7
  · subst j
    exact cover8_7
  by_cases eq8 : j=8
  · subst j
    exact cover8_8
  by_cases eq9 : j=9
  · subst j
    exact cover8_9
  by_cases eq10 : j=10
  · subst j
    exact cover8_10
  by_cases eq11 : j=11
  · subst j
    exact cover8_11
  by_cases eq12 : j=12
  · subst j
    exact cover8_12
  omega


private theorem cover9_2 : ∃ p s t : ℕ, AtHit (m^2+Nat.fib 9+Nat.fib 2^2) p s t ∧
    (A154258.AxisObstruction.Axis (gap p) ∨ p∈designated) := by
  refine ⟨367987513,3,4,⟨prime367987513,by decide +kernel⟩,?_⟩
  exact Or.inl ⟨5,2,by decide,by decide,Or.inr (by decide +kernel)⟩

private theorem cover9_4 : ∃ p s t : ℕ, AtHit (m^2+Nat.fib 9+Nat.fib 4^2) p s t ∧
    (A154258.AxisObstruction.Axis (gap p) ∨ p∈designated) := by
  refine ⟨367987091,14,6,⟨prime367987091,by decide +kernel⟩,?_⟩
  exact Or.inr (by decide +kernel)

private theorem cover9_5 : ∃ p s t : ℕ, AtHit (m^2+Nat.fib 9+Nat.fib 5^2) p s t ∧
    (A154258.AxisObstruction.Axis (gap p) ∨ p∈designated) := by
  refine ⟨367987483,2,6,⟨prime367987483,by decide +kernel⟩,?_⟩
  exact Or.inl ⟨6,3,by decide,by decide,Or.inl (by decide +kernel)⟩

private theorem cover9_7 : ∃ p s t : ℕ, AtHit (m^2+Nat.fib 9+Nat.fib 7^2) p s t ∧
    (A154258.AxisObstruction.Axis (gap p) ∨ p∈designated) := by
  refine ⟨367986701,16,3,⟨prime367986701,by decide +kernel⟩,?_⟩
  exact Or.inr (by decide +kernel)

private theorem cover9_8 : ∃ p s t : ℕ, AtHit (m^2+Nat.fib 9+Nat.fib 8^2) p s t ∧
    (A154258.AxisObstruction.Axis (gap p) ∨ p∈designated) := by
  refine ⟨367987871,11,3,⟨prime367987871,by decide +kernel⟩,?_⟩
  exact Or.inr (by decide +kernel)

private theorem cover9_10 : ∃ p s t : ℕ, AtHit (m^2+Nat.fib 9+Nat.fib 10^2) p s t ∧
    (A154258.AxisObstruction.Axis (gap p) ∨ p∈designated) := by
  refine ⟨248175619,7,21,⟨prime248175619,by decide +kernel⟩,?_⟩
  exact Or.inr (by decide +kernel)

private theorem cover9_11 : ∃ p s t : ℕ, AtHit (m^2+Nat.fib 9+Nat.fib 11^2) p s t ∧
    (A154258.AxisObstruction.Axis (gap p) ∨ p∈designated) := by
  refine ⟨367984489,21,4,⟨prime367984489,by decide +kernel⟩,?_⟩
  exact Or.inl ⟨10,5,by decide,by decide,Or.inr (by decide +kernel)⟩

theorem coverColumn9 (j : ℕ) (lo : 1<j) (hi : j<13)
    (par : Nat.fib 9%2=1 ∨ Nat.fib j%2=1) (cap : m^2+Nat.fib 9+Nat.fib j^2<(m+1)^2) :
    ∃ p s t : ℕ, AtHit (m^2+Nat.fib 9+Nat.fib j^2) p s t ∧
      (A154258.AxisObstruction.Axis (gap p) ∨ p∈designated) := by
  by_cases eq2 : j=2
  · subst j
    exact cover9_2
  by_cases eq3 : j=3
  · subst j
    exact False.elim ((by decide +kernel : ¬(Nat.fib 9%2=1 ∨ Nat.fib 3%2=1)) par)
  by_cases eq4 : j=4
  · subst j
    exact cover9_4
  by_cases eq5 : j=5
  · subst j
    exact cover9_5
  by_cases eq6 : j=6
  · subst j
    exact False.elim ((by decide +kernel : ¬(Nat.fib 9%2=1 ∨ Nat.fib 6%2=1)) par)
  by_cases eq7 : j=7
  · subst j
    exact cover9_7
  by_cases eq8 : j=8
  · subst j
    exact cover9_8
  by_cases eq9 : j=9
  · subst j
    exact False.elim ((by decide +kernel : ¬(Nat.fib 9%2=1 ∨ Nat.fib 9%2=1)) par)
  by_cases eq10 : j=10
  · subst j
    exact cover9_10
  by_cases eq11 : j=11
  · subst j
    exact cover9_11
  by_cases eq12 : j=12
  · subst j
    exact False.elim ((by decide +kernel : ¬(Nat.fib 9%2=1 ∨ Nat.fib 12%2=1)) par)
  omega


private theorem cover10_2 : ∃ p s t : ℕ, AtHit (m^2+Nat.fib 10+Nat.fib 2^2) p s t ∧
    (A154258.AxisObstruction.Axis (gap p) ∨ p∈designated) := by
  refine ⟨367987091,7,8,⟨prime367987091,by decide +kernel⟩,?_⟩
  exact Or.inr (by decide +kernel)

private theorem cover10_3 : ∃ p s t : ℕ, AtHit (m^2+Nat.fib 10+Nat.fib 3^2) p s t ∧
    (A154258.AxisObstruction.Axis (gap p) ∨ p∈designated) := by
  refine ⟨367987483,2,6,⟨prime367987483,by decide +kernel⟩,?_⟩
  exact Or.inl ⟨6,3,by decide,by decide,Or.inl (by decide +kernel)⟩

private theorem cover10_4 : ∃ p s t : ℕ, AtHit (m^2+Nat.fib 10+Nat.fib 4^2) p s t ∧
    (A154258.AxisObstruction.Axis (gap p) ∨ p∈designated) := by
  refine ⟨367987091,8,8,⟨prime367987091,by decide +kernel⟩,?_⟩
  exact Or.inr (by decide +kernel)

private theorem cover10_5 : ∃ p s t : ℕ, AtHit (m^2+Nat.fib 10+Nat.fib 5^2) p s t ∧
    (A154258.AxisObstruction.Axis (gap p) ∨ p∈designated) := by
  refine ⟨367987513,10,2,⟨prime367987513,by decide +kernel⟩,?_⟩
  exact Or.inl ⟨5,2,by decide,by decide,Or.inr (by decide +kernel)⟩

private theorem cover10_6 : ∃ p s t : ℕ, AtHit (m^2+Nat.fib 10+Nat.fib 6^2) p s t ∧
    (A154258.AxisObstruction.Axis (gap p) ∨ p∈designated) := by
  refine ⟨248172637,10,21,⟨prime248172637,by decide +kernel⟩,?_⟩
  exact Or.inl ⟨21,6,by decide,by decide,Or.inr (by decide +kernel)⟩

private theorem cover10_7 : ∃ p s t : ℕ, AtHit (m^2+Nat.fib 10+Nat.fib 7^2) p s t ∧
    (A154258.AxisObstruction.Axis (gap p) ∨ p∈designated) := by
  refine ⟨367986701,16,5,⟨prime367986701,by decide +kernel⟩,?_⟩
  exact Or.inr (by decide +kernel)

private theorem cover10_8 : ∃ p s t : ℕ, AtHit (m^2+Nat.fib 10+Nat.fib 8^2) p s t ∧
    (A154258.AxisObstruction.Axis (gap p) ∨ p∈designated) := by
  refine ⟨367987871,11,5,⟨prime367987871,by decide +kernel⟩,?_⟩
  exact Or.inr (by decide +kernel)

private theorem cover10_9 : ∃ p s t : ℕ, AtHit (m^2+Nat.fib 10+Nat.fib 9^2) p s t ∧
    (A154258.AxisObstruction.Axis (gap p) ∨ p∈designated) := by
  refine ⟨367988581,10,6,⟨prime367988581,by decide +kernel⟩,?_⟩
  exact Or.inl ⟨9,6,by decide,by decide,Or.inr (by decide +kernel)⟩

private theorem cover10_10 : ∃ p s t : ℕ, AtHit (m^2+Nat.fib 10+Nat.fib 10^2) p s t ∧
    (A154258.AxisObstruction.Axis (gap p) ∨ p∈designated) := by
  refine ⟨367990039,11,8,⟨prime367990039,by decide +kernel⟩,?_⟩
  exact Or.inl ⟨18,9,by decide,by decide,Or.inl (by decide +kernel)⟩

private theorem cover10_11 : ∃ p s t : ℕ, AtHit (m^2+Nat.fib 10+Nat.fib 11^2) p s t ∧
    (A154258.AxisObstruction.Axis (gap p) ∨ p∈designated) := by
  refine ⟨367986557,16,11,⟨prime367986557,by decide +kernel⟩,?_⟩
  exact Or.inl ⟨16,10,by decide,by decide,Or.inl (by decide +kernel)⟩

private theorem cover10_12 : ∃ p s t : ℕ, AtHit (m^2+Nat.fib 10+Nat.fib 12^2) p s t ∧
    (A154258.AxisObstruction.Axis (gap p) ∨ p∈designated) := by
  refine ⟨367986557,16,12,⟨prime367986557,by decide +kernel⟩,?_⟩
  exact Or.inl ⟨16,10,by decide,by decide,Or.inl (by decide +kernel)⟩

theorem coverColumn10 (j : ℕ) (lo : 1<j) (hi : j<13)
    (par : Nat.fib 10%2=1 ∨ Nat.fib j%2=1) (cap : m^2+Nat.fib 10+Nat.fib j^2<(m+1)^2) :
    ∃ p s t : ℕ, AtHit (m^2+Nat.fib 10+Nat.fib j^2) p s t ∧
      (A154258.AxisObstruction.Axis (gap p) ∨ p∈designated) := by
  by_cases eq2 : j=2
  · subst j
    exact cover10_2
  by_cases eq3 : j=3
  · subst j
    exact cover10_3
  by_cases eq4 : j=4
  · subst j
    exact cover10_4
  by_cases eq5 : j=5
  · subst j
    exact cover10_5
  by_cases eq6 : j=6
  · subst j
    exact cover10_6
  by_cases eq7 : j=7
  · subst j
    exact cover10_7
  by_cases eq8 : j=8
  · subst j
    exact cover10_8
  by_cases eq9 : j=9
  · subst j
    exact cover10_9
  by_cases eq10 : j=10
  · subst j
    exact cover10_10
  by_cases eq11 : j=11
  · subst j
    exact cover10_11
  by_cases eq12 : j=12
  · subst j
    exact cover10_12
  omega


end A154258.TwelvePrimes
