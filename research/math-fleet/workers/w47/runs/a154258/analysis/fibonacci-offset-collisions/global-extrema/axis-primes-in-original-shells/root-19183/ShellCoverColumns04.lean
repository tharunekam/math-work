import ShellCoverDefs

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace A154258.TwelvePrimes

private theorem cover2_2 : ∃ p s t : ℕ, AtHit (m^2+Nat.fib 2+Nat.fib 2^2) p s t ∧
    (A154258.AxisObstruction.Axis (gap p) ∨ p∈designated) := by
  refine ⟨367987481,2,4,⟨prime367987481,by decide +kernel⟩,?_⟩
  exact Or.inl ⟨4,2,by decide,by decide,Or.inr (by decide +kernel)⟩

private theorem cover2_3 : ∃ p s t : ℕ, AtHit (m^2+Nat.fib 2+Nat.fib 3^2) p s t ∧
    (A154258.AxisObstruction.Axis (gap p) ∨ p∈designated) := by
  refine ⟨361310437,2,18,⟨prime361310437,by decide +kernel⟩,?_⟩
  exact Or.inl ⟨18,3,by decide,by decide,Or.inr (by decide +kernel)⟩

private theorem cover2_4 : ∃ p s t : ℕ, AtHit (m^2+Nat.fib 2+Nat.fib 4^2) p s t ∧
    (A154258.AxisObstruction.Axis (gap p) ∨ p∈designated) := by
  refine ⟨367987471,4,5,⟨prime367987471,by decide +kernel⟩,?_⟩
  exact Or.inl ⟨8,4,by decide,by decide,Or.inl (by decide +kernel)⟩

private theorem cover2_5 : ∃ p s t : ℕ, AtHit (m^2+Nat.fib 2+Nat.fib 5^2) p s t ∧
    (A154258.AxisObstruction.Axis (gap p) ∨ p∈designated) := by
  refine ⟨367987513,2,2,⟨prime367987513,by decide +kernel⟩,?_⟩
  exact Or.inl ⟨5,2,by decide,by decide,Or.inr (by decide +kernel)⟩

private theorem cover2_6 : ∃ p s t : ℕ, AtHit (m^2+Nat.fib 2+Nat.fib 6^2) p s t ∧
    (A154258.AxisObstruction.Axis (gap p) ∨ p∈designated) := by
  refine ⟨248172637,2,21,⟨prime248172637,by decide +kernel⟩,?_⟩
  exact Or.inl ⟨21,6,by decide,by decide,Or.inr (by decide +kernel)⟩

private theorem cover2_7 : ∃ p s t : ℕ, AtHit (m^2+Nat.fib 2+Nat.fib 7^2) p s t ∧
    (A154258.AxisObstruction.Axis (gap p) ∨ p∈designated) := by
  refine ⟨52129829,32,22,⟨prime52129829,by decide +kernel⟩,?_⟩
  exact Or.inr (by decide +kernel)

private theorem cover2_8 : ∃ p s t : ℕ, AtHit (m^2+Nat.fib 2+Nat.fib 8^2) p s t ∧
    (A154258.AxisObstruction.Axis (gap p) ∨ p∈designated) := by
  refine ⟨367929461,19,13,⟨prime367929461,by decide +kernel⟩,?_⟩
  exact Or.inr (by decide +kernel)

private theorem cover2_9 : ∃ p s t : ℕ, AtHit (m^2+Nat.fib 2+Nat.fib 9^2) p s t ∧
    (A154258.AxisObstruction.Axis (gap p) ∨ p∈designated) := by
  refine ⟨367988581,2,6,⟨prime367988581,by decide +kernel⟩,?_⟩
  exact Or.inl ⟨9,6,by decide,by decide,Or.inr (by decide +kernel)⟩

private theorem cover2_10 : ∃ p s t : ℕ, AtHit (m^2+Nat.fib 2+Nat.fib 10^2) p s t ∧
    (A154258.AxisObstruction.Axis (gap p) ∨ p∈designated) := by
  refine ⟨367929461,20,13,⟨prime367929461,by decide +kernel⟩,?_⟩
  exact Or.inr (by decide +kernel)

private theorem cover2_11 : ∃ p s t : ℕ, AtHit (m^2+Nat.fib 2+Nat.fib 11^2) p s t ∧
    (A154258.AxisObstruction.Axis (gap p) ∨ p∈designated) := by
  refine ⟨52137581,32,22,⟨prime52137581,by decide +kernel⟩,?_⟩
  exact Or.inr (by decide +kernel)

private theorem cover2_12 : ∃ p s t : ℕ, AtHit (m^2+Nat.fib 2+Nat.fib 12^2) p s t ∧
    (A154258.AxisObstruction.Axis (gap p) ∨ p∈designated) := by
  refine ⟨54282337,24,22,⟨prime54282337,by decide +kernel⟩,?_⟩
  exact Or.inr (by decide +kernel)

theorem coverColumn2 (j : ℕ) (lo : 1<j) (hi : j<13)
    (par : Nat.fib 2%2=1 ∨ Nat.fib j%2=1) (cap : m^2+Nat.fib 2+Nat.fib j^2<(m+1)^2) :
    ∃ p s t : ℕ, AtHit (m^2+Nat.fib 2+Nat.fib j^2) p s t ∧
      (A154258.AxisObstruction.Axis (gap p) ∨ p∈designated) := by
  by_cases eq2 : j=2
  · subst j
    exact cover2_2
  by_cases eq3 : j=3
  · subst j
    exact cover2_3
  by_cases eq4 : j=4
  · subst j
    exact cover2_4
  by_cases eq5 : j=5
  · subst j
    exact cover2_5
  by_cases eq6 : j=6
  · subst j
    exact cover2_6
  by_cases eq7 : j=7
  · subst j
    exact cover2_7
  by_cases eq8 : j=8
  · subst j
    exact cover2_8
  by_cases eq9 : j=9
  · subst j
    exact cover2_9
  by_cases eq10 : j=10
  · subst j
    exact cover2_10
  by_cases eq11 : j=11
  · subst j
    exact cover2_11
  by_cases eq12 : j=12
  · subst j
    exact cover2_12
  omega


private theorem cover3_2 : ∃ p s t : ℕ, AtHit (m^2+Nat.fib 3+Nat.fib 2^2) p s t ∧
    (A154258.AxisObstruction.Axis (gap p) ∨ p∈designated) := by
  refine ⟨367987481,3,4,⟨prime367987481,by decide +kernel⟩,?_⟩
  exact Or.inl ⟨4,2,by decide,by decide,Or.inr (by decide +kernel)⟩

private theorem cover3_4 : ∃ p s t : ℕ, AtHit (m^2+Nat.fib 3+Nat.fib 4^2) p s t ∧
    (A154258.AxisObstruction.Axis (gap p) ∨ p∈designated) := by
  refine ⟨367987483,7,3,⟨prime367987483,by decide +kernel⟩,?_⟩
  exact Or.inl ⟨6,3,by decide,by decide,Or.inl (by decide +kernel)⟩

private theorem cover3_5 : ∃ p s t : ℕ, AtHit (m^2+Nat.fib 3+Nat.fib 5^2) p s t ∧
    (A154258.AxisObstruction.Axis (gap p) ∨ p∈designated) := by
  refine ⟨367987513,3,2,⟨prime367987513,by decide +kernel⟩,?_⟩
  exact Or.inl ⟨5,2,by decide,by decide,Or.inr (by decide +kernel)⟩

private theorem cover3_7 : ∃ p s t : ℕ, AtHit (m^2+Nat.fib 3+Nat.fib 7^2) p s t ∧
    (A154258.AxisObstruction.Axis (gap p) ∨ p∈designated) := by
  refine ⟨367987483,6,7,⟨prime367987483,by decide +kernel⟩,?_⟩
  exact Or.inl ⟨6,3,by decide,by decide,Or.inl (by decide +kernel)⟩

private theorem cover3_8 : ∃ p s t : ℕ, AtHit (m^2+Nat.fib 3+Nat.fib 8^2) p s t ∧
    (A154258.AxisObstruction.Axis (gap p) ∨ p∈designated) := by
  refine ⟨367987483,6,8,⟨prime367987483,by decide +kernel⟩,?_⟩
  exact Or.inl ⟨6,3,by decide,by decide,Or.inl (by decide +kernel)⟩

private theorem cover3_10 : ∃ p s t : ℕ, AtHit (m^2+Nat.fib 3+Nat.fib 10^2) p s t ∧
    (A154258.AxisObstruction.Axis (gap p) ∨ p∈designated) := by
  refine ⟨367987483,6,10,⟨prime367987483,by decide +kernel⟩,?_⟩
  exact Or.inl ⟨6,3,by decide,by decide,Or.inl (by decide +kernel)⟩

private theorem cover3_11 : ∃ p s t : ℕ, AtHit (m^2+Nat.fib 3+Nat.fib 11^2) p s t ∧
    (A154258.AxisObstruction.Axis (gap p) ∨ p∈designated) := by
  refine ⟨367987483,6,11,⟨prime367987483,by decide +kernel⟩,?_⟩
  exact Or.inl ⟨6,3,by decide,by decide,Or.inl (by decide +kernel)⟩

theorem coverColumn3 (j : ℕ) (lo : 1<j) (hi : j<13)
    (par : Nat.fib 3%2=1 ∨ Nat.fib j%2=1) (cap : m^2+Nat.fib 3+Nat.fib j^2<(m+1)^2) :
    ∃ p s t : ℕ, AtHit (m^2+Nat.fib 3+Nat.fib j^2) p s t ∧
      (A154258.AxisObstruction.Axis (gap p) ∨ p∈designated) := by
  by_cases eq2 : j=2
  · subst j
    exact cover3_2
  by_cases eq3 : j=3
  · subst j
    exact False.elim ((by decide +kernel : ¬(Nat.fib 3%2=1 ∨ Nat.fib 3%2=1)) par)
  by_cases eq4 : j=4
  · subst j
    exact cover3_4
  by_cases eq5 : j=5
  · subst j
    exact cover3_5
  by_cases eq6 : j=6
  · subst j
    exact False.elim ((by decide +kernel : ¬(Nat.fib 3%2=1 ∨ Nat.fib 6%2=1)) par)
  by_cases eq7 : j=7
  · subst j
    exact cover3_7
  by_cases eq8 : j=8
  · subst j
    exact cover3_8
  by_cases eq9 : j=9
  · subst j
    exact False.elim ((by decide +kernel : ¬(Nat.fib 3%2=1 ∨ Nat.fib 9%2=1)) par)
  by_cases eq10 : j=10
  · subst j
    exact cover3_10
  by_cases eq11 : j=11
  · subst j
    exact cover3_11
  by_cases eq12 : j=12
  · subst j
    exact False.elim ((by decide +kernel : ¬(Nat.fib 3%2=1 ∨ Nat.fib 12%2=1)) par)
  omega


private theorem cover4_2 : ∃ p s t : ℕ, AtHit (m^2+Nat.fib 4+Nat.fib 2^2) p s t ∧
    (A154258.AxisObstruction.Axis (gap p) ∨ p∈designated) := by
  refine ⟨367987091,14,5,⟨prime367987091,by decide +kernel⟩,?_⟩
  exact Or.inr (by decide +kernel)

private theorem cover4_3 : ∃ p s t : ℕ, AtHit (m^2+Nat.fib 4+Nat.fib 3^2) p s t ∧
    (A154258.AxisObstruction.Axis (gap p) ∨ p∈designated) := by
  refine ⟨361310437,4,18,⟨prime361310437,by decide +kernel⟩,?_⟩
  exact Or.inl ⟨18,3,by decide,by decide,Or.inr (by decide +kernel)⟩

private theorem cover4_4 : ∃ p s t : ℕ, AtHit (m^2+Nat.fib 4+Nat.fib 4^2) p s t ∧
    (A154258.AxisObstruction.Axis (gap p) ∨ p∈designated) := by
  refine ⟨367987471,8,4,⟨prime367987471,by decide +kernel⟩,?_⟩
  exact Or.inl ⟨8,4,by decide,by decide,Or.inl (by decide +kernel)⟩

private theorem cover4_5 : ∃ p s t : ℕ, AtHit (m^2+Nat.fib 4+Nat.fib 5^2) p s t ∧
    (A154258.AxisObstruction.Axis (gap p) ∨ p∈designated) := by
  refine ⟨367987513,4,2,⟨prime367987513,by decide +kernel⟩,?_⟩
  exact Or.inl ⟨5,2,by decide,by decide,Or.inr (by decide +kernel)⟩

private theorem cover4_6 : ∃ p s t : ℕ, AtHit (m^2+Nat.fib 4+Nat.fib 6^2) p s t ∧
    (A154258.AxisObstruction.Axis (gap p) ∨ p∈designated) := by
  refine ⟨248172637,4,21,⟨prime248172637,by decide +kernel⟩,?_⟩
  exact Or.inl ⟨21,6,by decide,by decide,Or.inr (by decide +kernel)⟩

private theorem cover4_7 : ∃ p s t : ℕ, AtHit (m^2+Nat.fib 4+Nat.fib 7^2) p s t ∧
    (A154258.AxisObstruction.Axis (gap p) ∨ p∈designated) := by
  refine ⟨367987471,8,7,⟨prime367987471,by decide +kernel⟩,?_⟩
  exact Or.inl ⟨8,4,by decide,by decide,Or.inl (by decide +kernel)⟩

private theorem cover4_8 : ∃ p s t : ℕ, AtHit (m^2+Nat.fib 4+Nat.fib 8^2) p s t ∧
    (A154258.AxisObstruction.Axis (gap p) ∨ p∈designated) := by
  refine ⟨367987471,8,8,⟨prime367987471,by decide +kernel⟩,?_⟩
  exact Or.inl ⟨8,4,by decide,by decide,Or.inl (by decide +kernel)⟩

private theorem cover4_9 : ∃ p s t : ℕ, AtHit (m^2+Nat.fib 4+Nat.fib 9^2) p s t ∧
    (A154258.AxisObstruction.Axis (gap p) ∨ p∈designated) := by
  refine ⟨367988581,4,6,⟨prime367988581,by decide +kernel⟩,?_⟩
  exact Or.inl ⟨9,6,by decide,by decide,Or.inr (by decide +kernel)⟩

private theorem cover4_10 : ∃ p s t : ℕ, AtHit (m^2+Nat.fib 4+Nat.fib 10^2) p s t ∧
    (A154258.AxisObstruction.Axis (gap p) ∨ p∈designated) := by
  refine ⟨367987471,8,10,⟨prime367987471,by decide +kernel⟩,?_⟩
  exact Or.inl ⟨8,4,by decide,by decide,Or.inl (by decide +kernel)⟩

private theorem cover4_11 : ∃ p s t : ℕ, AtHit (m^2+Nat.fib 4+Nat.fib 11^2) p s t ∧
    (A154258.AxisObstruction.Axis (gap p) ∨ p∈designated) := by
  refine ⟨367987471,8,11,⟨prime367987471,by decide +kernel⟩,?_⟩
  exact Or.inl ⟨8,4,by decide,by decide,Or.inl (by decide +kernel)⟩

private theorem cover4_12 : ∃ p s t : ℕ, AtHit (m^2+Nat.fib 4+Nat.fib 12^2) p s t ∧
    (A154258.AxisObstruction.Axis (gap p) ∨ p∈designated) := by
  refine ⟨367987471,8,12,⟨prime367987471,by decide +kernel⟩,?_⟩
  exact Or.inl ⟨8,4,by decide,by decide,Or.inl (by decide +kernel)⟩

theorem coverColumn4 (j : ℕ) (lo : 1<j) (hi : j<13)
    (par : Nat.fib 4%2=1 ∨ Nat.fib j%2=1) (cap : m^2+Nat.fib 4+Nat.fib j^2<(m+1)^2) :
    ∃ p s t : ℕ, AtHit (m^2+Nat.fib 4+Nat.fib j^2) p s t ∧
      (A154258.AxisObstruction.Axis (gap p) ∨ p∈designated) := by
  by_cases eq2 : j=2
  · subst j
    exact cover4_2
  by_cases eq3 : j=3
  · subst j
    exact cover4_3
  by_cases eq4 : j=4
  · subst j
    exact cover4_4
  by_cases eq5 : j=5
  · subst j
    exact cover4_5
  by_cases eq6 : j=6
  · subst j
    exact cover4_6
  by_cases eq7 : j=7
  · subst j
    exact cover4_7
  by_cases eq8 : j=8
  · subst j
    exact cover4_8
  by_cases eq9 : j=9
  · subst j
    exact cover4_9
  by_cases eq10 : j=10
  · subst j
    exact cover4_10
  by_cases eq11 : j=11
  · subst j
    exact cover4_11
  by_cases eq12 : j=12
  · subst j
    exact cover4_12
  omega


end A154258.TwelvePrimes
