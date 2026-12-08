import ShellCoverDefs

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace A154258.TwelvePrimes

private theorem cover23_2 : ∃ p s t : ℕ, AtHit (m^2+Nat.fib 23+Nat.fib 2^2) p s t ∧
    (A154258.AxisObstruction.Axis (gap p) ∨ p∈designated) := by
  refine ⟨367987481,23,4,⟨prime367987481,by decide +kernel⟩,?_⟩
  exact Or.inl ⟨4,2,by decide,by decide,Or.inr (by decide +kernel)⟩

private theorem cover23_3 : ∃ p s t : ℕ, AtHit (m^2+Nat.fib 23+Nat.fib 3^2) p s t ∧
    (A154258.AxisObstruction.Axis (gap p) ∨ p∈designated) := by
  refine ⟨361310437,23,18,⟨prime361310437,by decide +kernel⟩,?_⟩
  exact Or.inl ⟨18,3,by decide,by decide,Or.inr (by decide +kernel)⟩

private theorem cover23_4 : ∃ p s t : ℕ, AtHit (m^2+Nat.fib 23+Nat.fib 4^2) p s t ∧
    (A154258.AxisObstruction.Axis (gap p) ∨ p∈designated) := by
  refine ⟨265681991,40,4,⟨prime265681991,by decide +kernel⟩,?_⟩
  exact Or.inl ⟨40,23,by decide,by decide,Or.inl (by decide +kernel)⟩

private theorem cover23_5 : ∃ p s t : ℕ, AtHit (m^2+Nat.fib 23+Nat.fib 5^2) p s t ∧
    (A154258.AxisObstruction.Axis (gap p) ∨ p∈designated) := by
  refine ⟨367987513,23,2,⟨prime367987513,by decide +kernel⟩,?_⟩
  exact Or.inl ⟨5,2,by decide,by decide,Or.inr (by decide +kernel)⟩

private theorem cover23_6 : ∃ p s t : ℕ, AtHit (m^2+Nat.fib 23+Nat.fib 6^2) p s t ∧
    (A154258.AxisObstruction.Axis (gap p) ∨ p∈designated) := by
  refine ⟨367993877,17,12,⟨prime367993877,by decide +kernel⟩,?_⟩
  exact Or.inl ⟨20,14,by decide,by decide,Or.inl (by decide +kernel)⟩

private theorem cover23_7 : ∃ p s t : ℕ, AtHit (m^2+Nat.fib 23+Nat.fib 7^2) p s t ∧
    (A154258.AxisObstruction.Axis (gap p) ∨ p∈designated) := by
  refine ⟨265681991,40,7,⟨prime265681991,by decide +kernel⟩,?_⟩
  exact Or.inl ⟨40,23,by decide,by decide,Or.inl (by decide +kernel)⟩

private theorem cover23_8 : ∃ p s t : ℕ, AtHit (m^2+Nat.fib 23+Nat.fib 8^2) p s t ∧
    (A154258.AxisObstruction.Axis (gap p) ∨ p∈designated) := by
  refine ⟨367995851,22,10,⟨prime367995851,by decide +kernel⟩,?_⟩
  exact Or.inl ⟨21,18,by decide,by decide,Or.inl (by decide +kernel)⟩

private theorem cover23_9 : ∃ p s t : ℕ, AtHit (m^2+Nat.fib 23+Nat.fib 9^2) p s t ∧
    (A154258.AxisObstruction.Axis (gap p) ∨ p∈designated) := by
  refine ⟨367988581,23,6,⟨prime367988581,by decide +kernel⟩,?_⟩
  exact Or.inl ⟨9,6,by decide,by decide,Or.inr (by decide +kernel)⟩

private theorem cover23_10 : ∃ p s t : ℕ, AtHit (m^2+Nat.fib 23+Nat.fib 10^2) p s t ∧
    (A154258.AxisObstruction.Axis (gap p) ∨ p∈designated) := by
  refine ⟨368001019,22,8,⟨prime368001019,by decide +kernel⟩,?_⟩
  exact Or.inl ⟨22,19,by decide,by decide,Or.inl (by decide +kernel)⟩

private theorem cover23_11 : ∃ p s t : ℕ, AtHit (m^2+Nat.fib 23+Nat.fib 11^2) p s t ∧
    (A154258.AxisObstruction.Axis (gap p) ∨ p∈designated) := by
  refine ⟨265681991,40,11,⟨prime265681991,by decide +kernel⟩,?_⟩
  exact Or.inl ⟨40,23,by decide,by decide,Or.inl (by decide +kernel)⟩

theorem coverColumn23 (j : ℕ) (lo : 1<j) (hi : j<13)
    (par : Nat.fib 23%2=1 ∨ Nat.fib j%2=1) (cap : m^2+Nat.fib 23+Nat.fib j^2<(m+1)^2) :
    ∃ p s t : ℕ, AtHit (m^2+Nat.fib 23+Nat.fib j^2) p s t ∧
      (A154258.AxisObstruction.Axis (gap p) ∨ p∈designated) := by
  by_cases eq2 : j=2
  · subst j
    exact cover23_2
  by_cases eq3 : j=3
  · subst j
    exact cover23_3
  by_cases eq4 : j=4
  · subst j
    exact cover23_4
  by_cases eq5 : j=5
  · subst j
    exact cover23_5
  by_cases eq6 : j=6
  · subst j
    exact cover23_6
  by_cases eq7 : j=7
  · subst j
    exact cover23_7
  by_cases eq8 : j=8
  · subst j
    exact cover23_8
  by_cases eq9 : j=9
  · subst j
    exact cover23_9
  by_cases eq10 : j=10
  · subst j
    exact cover23_10
  by_cases eq11 : j=11
  · subst j
    exact cover23_11
  by_cases eq12 : j=12
  · subst j
    exact False.elim ((by decide +kernel : ¬(m^2+Nat.fib 23+Nat.fib 12^2<(m+1)^2)) cap)
  omega


end A154258.TwelvePrimes
