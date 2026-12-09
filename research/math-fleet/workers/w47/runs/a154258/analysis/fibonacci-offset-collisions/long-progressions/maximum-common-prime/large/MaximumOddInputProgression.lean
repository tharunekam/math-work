import MaximumOriginalProgression
import OddInputSix

namespace A154258.MaximumCommonPrime.Positive

theorem maximum_odd_input_length (p : ℕ) (prime : p.Prime) (odd : Odd p) :
    IsGreatest (oddInputLengths p) 6 := by
  refine ⟨six_odd_inputs p prime odd,?_⟩
  intro n hn
  obtain ⟨x,d,pos,rows⟩ := hn
  exact original_length_le_six (p:=p) ⟨x,d,pos,fun i => (rows i).2⟩

#print axioms maximum_odd_input_length
end A154258.MaximumCommonPrime.Positive
