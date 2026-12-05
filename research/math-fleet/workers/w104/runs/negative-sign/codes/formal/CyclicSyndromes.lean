import Init

namespace MathFleet.W104.CyclicSyndromes

/-- Discrete logarithms of two nonzero power-coordinate ratios admit a
simultaneous rescaling exactly when their weighted values agree. The two
check exponents need no inverses modulo the multiplicative-group order. -/
theorem scale_iff {a b p q n A B : Int} (bezout : p*a+q*b=1) :
    (∃ k : Int, n ∣ a*k-A ∧ n ∣ b*k-B) ↔ n ∣ b*A-a*B := by
  constructor
  · rintro ⟨k, ⟨r, hr⟩, ⟨s, hs⟩⟩
    refine ⟨a*s-b*r, ?_⟩
    grind
  · rintro ⟨t, ht⟩
    refine ⟨p*A+q*B, ⟨-q*t, ?_⟩, ⟨p*t, ?_⟩⟩
    · have h : (p*a+q*b)*A=A := by rw [bezout,Int.one_mul]
      grind
    · have h : (p*a+q*b)*B=B := by rw [bezout,Int.one_mul]
      grind

/-- Any two admissible rescalings have the same residue modulo the order. -/
theorem scale_unique {a b p q n A B k l : Int} (bezout : p*a+q*b=1)
    (hak : n ∣ a*k-A) (hbk : n ∣ b*k-B)
    (hal : n ∣ a*l-A) (hbl : n ∣ b*l-B) : n ∣ k-l := by
  obtain ⟨u, hu⟩ := hak
  obtain ⟨v, hv⟩ := hbk
  obtain ⟨u', hu'⟩ := hal
  obtain ⟨v', hv'⟩ := hbl
  refine ⟨p*(u-u')+q*(v-v'), ?_⟩
  have h : (p*a+q*b)*(k-l)=k-l := by rw [bezout,Int.one_mul]
  grind

#print axioms scale_iff
#print axioms scale_unique

end MathFleet.W104.CyclicSyndromes
