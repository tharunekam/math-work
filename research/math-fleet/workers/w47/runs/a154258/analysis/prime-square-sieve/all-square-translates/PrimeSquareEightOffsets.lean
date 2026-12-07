import CoprimeSquareRows

namespace SunA154258.EightSquareOffsets

def offsets : List ℕ := [2,6,8,10,12,14,18,20]

private theorem sep : CoprimeSquareRows.separatedCheck 20 offsets=true := by decide +kernel
private theorem sizes : CoprimeSquareRows.sizesCheck 20 offsets=true := by decide +kernel

theorem pairwise_coprime {m a b : ℕ} (pm : m.Prime) (large : 20<m)
    (am : a∈offsets) (bm : b∈offsets) (ne : a≠b) : (m*m-a).Coprime (m*m-b) :=
  CoprimeSquareRows.coprime sep sizes pm large am bm ne

theorem distinct_least_factors {m a b : ℕ} (pm : m.Prime) (large : 20<m)
    (am : a∈offsets) (bm : b∈offsets) (ne : a≠b) : (m*m-a).minFac ≠ (m*m-b).minFac :=
  CoprimeSquareRows.distinct_least_factors sep sizes pm large am bm ne

#print axioms pairwise_coprime
#print axioms distinct_least_factors
end SunA154258.EightSquareOffsets
