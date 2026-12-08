import ShellCoverDefs

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace A154258.TwelvePrimes

private theorem cover5_2 : ∃ p s t : ℕ, AtHit (m^2+Nat.fib 5+Nat.fib 2^2) p s t ∧
    (A154258.AxisObstruction.Axis (gap p) ∨ p∈designated) := by
  refine ⟨367987483,4,4,⟨prime367987483,by decide +kernel⟩,?_⟩
  exact Or.inl ⟨6,3,by decide,by decide,Or.inl (by decide +kernel)⟩

private theorem cover5_3 : ∃ p s t : ℕ, AtHit (m^2+Nat.fib 5+Nat.fib 3^2) p s t ∧
    (A154258.AxisObstruction.Axis (gap p) ∨ p∈designated) := by
  refine ⟨367976993,18,11,⟨prime367976993,by decide +kernel⟩,?_⟩
  exact Or.inr (by decide +kernel)

private theorem cover5_4 : ∃ p s t : ℕ, AtHit (m^2+Nat.fib 5+Nat.fib 4^2) p s t ∧
    (A154258.AxisObstruction.Axis (gap p) ∨ p∈designated) := by
  refine ⟨367987481,8,2,⟨prime367987481,by decide +kernel⟩,?_⟩
  exact Or.inl ⟨4,2,by decide,by decide,Or.inr (by decide +kernel)⟩

private theorem cover5_5 : ∃ p s t : ℕ, AtHit (m^2+Nat.fib 5+Nat.fib 5^2) p s t ∧
    (A154258.AxisObstruction.Axis (gap p) ∨ p∈designated) := by
  refine ⟨367986701,14,8,⟨prime367986701,by decide +kernel⟩,?_⟩
  exact Or.inr (by decide +kernel)

private theorem cover5_6 : ∃ p s t : ℕ, AtHit (m^2+Nat.fib 5+Nat.fib 6^2) p s t ∧
    (A154258.AxisObstruction.Axis (gap p) ∨ p∈designated) := by
  refine ⟨248172637,5,21,⟨prime248172637,by decide +kernel⟩,?_⟩
  exact Or.inl ⟨21,6,by decide,by decide,Or.inr (by decide +kernel)⟩

private theorem cover5_7 : ∃ p s t : ℕ, AtHit (m^2+Nat.fib 5+Nat.fib 7^2) p s t ∧
    (A154258.AxisObstruction.Axis (gap p) ∨ p∈designated) := by
  refine ⟨367987481,7,7,⟨prime367987481,by decide +kernel⟩,?_⟩
  exact Or.inl ⟨4,2,by decide,by decide,Or.inr (by decide +kernel)⟩

private theorem cover5_8 : ∃ p s t : ℕ, AtHit (m^2+Nat.fib 5+Nat.fib 8^2) p s t ∧
    (A154258.AxisObstruction.Axis (gap p) ∨ p∈designated) := by
  refine ⟨367987871,10,4,⟨prime367987871,by decide +kernel⟩,?_⟩
  exact Or.inr (by decide +kernel)

private theorem cover5_9 : ∃ p s t : ℕ, AtHit (m^2+Nat.fib 5+Nat.fib 9^2) p s t ∧
    (A154258.AxisObstruction.Axis (gap p) ∨ p∈designated) := by
  refine ⟨367987871,15,7,⟨prime367987871,by decide +kernel⟩,?_⟩
  exact Or.inr (by decide +kernel)

private theorem cover5_10 : ∃ p s t : ℕ, AtHit (m^2+Nat.fib 5+Nat.fib 10^2) p s t ∧
    (A154258.AxisObstruction.Axis (gap p) ∨ p∈designated) := by
  refine ⟨367987481,7,10,⟨prime367987481,by decide +kernel⟩,?_⟩
  exact Or.inl ⟨4,2,by decide,by decide,Or.inr (by decide +kernel)⟩

private theorem cover5_11 : ∃ p s t : ℕ, AtHit (m^2+Nat.fib 5+Nat.fib 11^2) p s t ∧
    (A154258.AxisObstruction.Axis (gap p) ∨ p∈designated) := by
  refine ⟨367995317,11,4,⟨prime367995317,by decide +kernel⟩,?_⟩
  exact Or.inr (by decide +kernel)

private theorem cover5_12 : ∃ p s t : ℕ, AtHit (m^2+Nat.fib 5+Nat.fib 12^2) p s t ∧
    (A154258.AxisObstruction.Axis (gap p) ∨ p∈designated) := by
  refine ⟨367987481,7,12,⟨prime367987481,by decide +kernel⟩,?_⟩
  exact Or.inl ⟨4,2,by decide,by decide,Or.inr (by decide +kernel)⟩

theorem coverColumn5 (j : ℕ) (lo : 1<j) (hi : j<13)
    (par : Nat.fib 5%2=1 ∨ Nat.fib j%2=1) (cap : m^2+Nat.fib 5+Nat.fib j^2<(m+1)^2) :
    ∃ p s t : ℕ, AtHit (m^2+Nat.fib 5+Nat.fib j^2) p s t ∧
      (A154258.AxisObstruction.Axis (gap p) ∨ p∈designated) := by
  by_cases eq2 : j=2
  · subst j
    exact cover5_2
  by_cases eq3 : j=3
  · subst j
    exact cover5_3
  by_cases eq4 : j=4
  · subst j
    exact cover5_4
  by_cases eq5 : j=5
  · subst j
    exact cover5_5
  by_cases eq6 : j=6
  · subst j
    exact cover5_6
  by_cases eq7 : j=7
  · subst j
    exact cover5_7
  by_cases eq8 : j=8
  · subst j
    exact cover5_8
  by_cases eq9 : j=9
  · subst j
    exact cover5_9
  by_cases eq10 : j=10
  · subst j
    exact cover5_10
  by_cases eq11 : j=11
  · subst j
    exact cover5_11
  by_cases eq12 : j=12
  · subst j
    exact cover5_12
  omega


private theorem cover6_2 : ∃ p s t : ℕ, AtHit (m^2+Nat.fib 6+Nat.fib 2^2) p s t ∧
    (A154258.AxisObstruction.Axis (gap p) ∨ p∈designated) := by
  refine ⟨367976993,18,11,⟨prime367976993,by decide +kernel⟩,?_⟩
  exact Or.inr (by decide +kernel)

private theorem cover6_4 : ∃ p s t : ℕ, AtHit (m^2+Nat.fib 6+Nat.fib 4^2) p s t ∧
    (A154258.AxisObstruction.Axis (gap p) ∨ p∈designated) := by
  refine ⟨361310437,7,18,⟨prime361310437,by decide +kernel⟩,?_⟩
  exact Or.inl ⟨18,3,by decide,by decide,Or.inr (by decide +kernel)⟩

private theorem cover6_5 : ∃ p s t : ℕ, AtHit (m^2+Nat.fib 6+Nat.fib 5^2) p s t ∧
    (A154258.AxisObstruction.Axis (gap p) ∨ p∈designated) := by
  refine ⟨367987513,6,2,⟨prime367987513,by decide +kernel⟩,?_⟩
  exact Or.inl ⟨5,2,by decide,by decide,Or.inr (by decide +kernel)⟩

private theorem cover6_7 : ∃ p s t : ℕ, AtHit (m^2+Nat.fib 6+Nat.fib 7^2) p s t ∧
    (A154258.AxisObstruction.Axis (gap p) ∨ p∈designated) := by
  refine ⟨367987589,7,6,⟨prime367987589,by decide +kernel⟩,?_⟩
  exact Or.inr (by decide +kernel)

private theorem cover6_8 : ∃ p s t : ℕ, AtHit (m^2+Nat.fib 6+Nat.fib 8^2) p s t ∧
    (A154258.AxisObstruction.Axis (gap p) ∨ p∈designated) := by
  refine ⟨367987871,4,6,⟨prime367987871,by decide +kernel⟩,?_⟩
  exact Or.inr (by decide +kernel)

private theorem cover6_10 : ∃ p s t : ℕ, AtHit (m^2+Nat.fib 6+Nat.fib 10^2) p s t ∧
    (A154258.AxisObstruction.Axis (gap p) ∨ p∈designated) := by
  refine ⟨100073201,42,10,⟨prime100073201,by decide +kernel⟩,?_⟩
  exact Or.inl ⟨42,6,by decide,by decide,Or.inl (by decide +kernel)⟩

private theorem cover6_11 : ∃ p s t : ℕ, AtHit (m^2+Nat.fib 6+Nat.fib 11^2) p s t ∧
    (A154258.AxisObstruction.Axis (gap p) ∨ p∈designated) := by
  refine ⟨100073201,42,11,⟨prime100073201,by decide +kernel⟩,?_⟩
  exact Or.inl ⟨42,6,by decide,by decide,Or.inl (by decide +kernel)⟩

theorem coverColumn6 (j : ℕ) (lo : 1<j) (hi : j<13)
    (par : Nat.fib 6%2=1 ∨ Nat.fib j%2=1) (cap : m^2+Nat.fib 6+Nat.fib j^2<(m+1)^2) :
    ∃ p s t : ℕ, AtHit (m^2+Nat.fib 6+Nat.fib j^2) p s t ∧
      (A154258.AxisObstruction.Axis (gap p) ∨ p∈designated) := by
  by_cases eq2 : j=2
  · subst j
    exact cover6_2
  by_cases eq3 : j=3
  · subst j
    exact False.elim ((by decide +kernel : ¬(Nat.fib 6%2=1 ∨ Nat.fib 3%2=1)) par)
  by_cases eq4 : j=4
  · subst j
    exact cover6_4
  by_cases eq5 : j=5
  · subst j
    exact cover6_5
  by_cases eq6 : j=6
  · subst j
    exact False.elim ((by decide +kernel : ¬(Nat.fib 6%2=1 ∨ Nat.fib 6%2=1)) par)
  by_cases eq7 : j=7
  · subst j
    exact cover6_7
  by_cases eq8 : j=8
  · subst j
    exact cover6_8
  by_cases eq9 : j=9
  · subst j
    exact False.elim ((by decide +kernel : ¬(Nat.fib 6%2=1 ∨ Nat.fib 9%2=1)) par)
  by_cases eq10 : j=10
  · subst j
    exact cover6_10
  by_cases eq11 : j=11
  · subst j
    exact cover6_11
  by_cases eq12 : j=12
  · subst j
    exact False.elim ((by decide +kernel : ¬(Nat.fib 6%2=1 ∨ Nat.fib 12%2=1)) par)
  omega


private theorem cover7_2 : ∃ p s t : ℕ, AtHit (m^2+Nat.fib 7+Nat.fib 2^2) p s t ∧
    (A154258.AxisObstruction.Axis (gap p) ∨ p∈designated) := by
  refine ⟨367987481,8,2,⟨prime367987481,by decide +kernel⟩,?_⟩
  exact Or.inl ⟨4,2,by decide,by decide,Or.inr (by decide +kernel)⟩

private theorem cover7_3 : ∃ p s t : ℕ, AtHit (m^2+Nat.fib 7+Nat.fib 3^2) p s t ∧
    (A154258.AxisObstruction.Axis (gap p) ∨ p∈designated) := by
  refine ⟨361310437,7,18,⟨prime361310437,by decide +kernel⟩,?_⟩
  exact Or.inl ⟨18,3,by decide,by decide,Or.inr (by decide +kernel)⟩

private theorem cover7_4 : ∃ p s t : ℕ, AtHit (m^2+Nat.fib 7+Nat.fib 4^2) p s t ∧
    (A154258.AxisObstruction.Axis (gap p) ∨ p∈designated) := by
  refine ⟨367987483,4,5,⟨prime367987483,by decide +kernel⟩,?_⟩
  exact Or.inl ⟨6,3,by decide,by decide,Or.inl (by decide +kernel)⟩

private theorem cover7_5 : ∃ p s t : ℕ, AtHit (m^2+Nat.fib 7+Nat.fib 5^2) p s t ∧
    (A154258.AxisObstruction.Axis (gap p) ∨ p∈designated) := by
  refine ⟨367987513,7,2,⟨prime367987513,by decide +kernel⟩,?_⟩
  exact Or.inl ⟨5,2,by decide,by decide,Or.inr (by decide +kernel)⟩

private theorem cover7_6 : ∃ p s t : ℕ, AtHit (m^2+Nat.fib 7+Nat.fib 6^2) p s t ∧
    (A154258.AxisObstruction.Axis (gap p) ∨ p∈designated) := by
  refine ⟨367987091,9,8,⟨prime367987091,by decide +kernel⟩,?_⟩
  exact Or.inr (by decide +kernel)

private theorem cover7_7 : ∃ p s t : ℕ, AtHit (m^2+Nat.fib 7+Nat.fib 7^2) p s t ∧
    (A154258.AxisObstruction.Axis (gap p) ∨ p∈designated) := by
  refine ⟨367987481,8,7,⟨prime367987481,by decide +kernel⟩,?_⟩
  exact Or.inl ⟨4,2,by decide,by decide,Or.inr (by decide +kernel)⟩

private theorem cover7_8 : ∃ p s t : ℕ, AtHit (m^2+Nat.fib 7+Nat.fib 8^2) p s t ∧
    (A154258.AxisObstruction.Axis (gap p) ∨ p∈designated) := by
  refine ⟨367987481,8,8,⟨prime367987481,by decide +kernel⟩,?_⟩
  exact Or.inl ⟨4,2,by decide,by decide,Or.inr (by decide +kernel)⟩

private theorem cover7_9 : ∃ p s t : ℕ, AtHit (m^2+Nat.fib 7+Nat.fib 9^2) p s t ∧
    (A154258.AxisObstruction.Axis (gap p) ∨ p∈designated) := by
  refine ⟨367988581,7,6,⟨prime367988581,by decide +kernel⟩,?_⟩
  exact Or.inl ⟨9,6,by decide,by decide,Or.inr (by decide +kernel)⟩

private theorem cover7_10 : ∃ p s t : ℕ, AtHit (m^2+Nat.fib 7+Nat.fib 10^2) p s t ∧
    (A154258.AxisObstruction.Axis (gap p) ∨ p∈designated) := by
  refine ⟨367987481,8,10,⟨prime367987481,by decide +kernel⟩,?_⟩
  exact Or.inl ⟨4,2,by decide,by decide,Or.inr (by decide +kernel)⟩

private theorem cover7_11 : ∃ p s t : ℕ, AtHit (m^2+Nat.fib 7+Nat.fib 11^2) p s t ∧
    (A154258.AxisObstruction.Axis (gap p) ∨ p∈designated) := by
  refine ⟨367987481,8,11,⟨prime367987481,by decide +kernel⟩,?_⟩
  exact Or.inl ⟨4,2,by decide,by decide,Or.inr (by decide +kernel)⟩

private theorem cover7_12 : ∃ p s t : ℕ, AtHit (m^2+Nat.fib 7+Nat.fib 12^2) p s t ∧
    (A154258.AxisObstruction.Axis (gap p) ∨ p∈designated) := by
  refine ⟨367987481,8,12,⟨prime367987481,by decide +kernel⟩,?_⟩
  exact Or.inl ⟨4,2,by decide,by decide,Or.inr (by decide +kernel)⟩

theorem coverColumn7 (j : ℕ) (lo : 1<j) (hi : j<13)
    (par : Nat.fib 7%2=1 ∨ Nat.fib j%2=1) (cap : m^2+Nat.fib 7+Nat.fib j^2<(m+1)^2) :
    ∃ p s t : ℕ, AtHit (m^2+Nat.fib 7+Nat.fib j^2) p s t ∧
      (A154258.AxisObstruction.Axis (gap p) ∨ p∈designated) := by
  by_cases eq2 : j=2
  · subst j
    exact cover7_2
  by_cases eq3 : j=3
  · subst j
    exact cover7_3
  by_cases eq4 : j=4
  · subst j
    exact cover7_4
  by_cases eq5 : j=5
  · subst j
    exact cover7_5
  by_cases eq6 : j=6
  · subst j
    exact cover7_6
  by_cases eq7 : j=7
  · subst j
    exact cover7_7
  by_cases eq8 : j=8
  · subst j
    exact cover7_8
  by_cases eq9 : j=9
  · subst j
    exact cover7_9
  by_cases eq10 : j=10
  · subst j
    exact cover7_10
  by_cases eq11 : j=11
  · subst j
    exact cover7_11
  by_cases eq12 : j=12
  · subst j
    exact cover7_12
  omega


end A154258.TwelvePrimes
