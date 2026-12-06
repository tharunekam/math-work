namespace OMA.A093811Tail

/-- For every n in a strictly earlier decimal decade, the divisor digit-product sum
is strictly smaller than five sixths of 9^K. -/
theorem sharp_earlier {K n : ℕ} (hn : n<10^(K-1)) :
    6*(∑ v∈n.divisors,weight v)<5*9^K :=
  five_sixths_earlier A093811.ThreeDigitEnvelope.sharp_maxima.1 hn

#print axioms sharp_earlier
end OMA.A093811Tail
