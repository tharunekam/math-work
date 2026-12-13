# Exact full difference-vector count in the separable delayed family

Research only. This strengthens the full-mask special case of SEPARABLE-BINARY.md; the weighted 7/9 result is still needed for arbitrary coupled submasks.

For the target-3 family (all split primes p_j>=13), all nine differences of each interior effective four-digit alphabet D_j are distinct modulo h_j. The final effective free binary digit has three distinct differences modulo its odd prime. At the bottom D0={0,1,i,1+i}+gamma_1{0,1}, the difference set is {-1,0,1}+i{-1,0,1}+gamma_1{-1,0,1}. Its three translates are disjoint because |gamma_1|>=sqrt(13)>2sqrt(2), which exceeds the diameter of the 3-by-3 difference square. It has exactly 27 elements.

Every formal selection of these effective difference digits is attained by at least one mixed pair of full words: each difference digit is attainable within its independent effective alphabet, and the two words' variables may be chosen independently across positions. The anchor translates every vector by -W_k. Reduction/peeling modulo h_k,h_(k-1),...,h_1 now separates all different effective difference words, because at each leading free position the differences inject into its prime quotient, and the final bottom 27 values are actual distinct Gaussian integers. Consequently

    |A-B|=27 * 9^(k-2) * 3 = 9^k.

This is an exact attained difference-vector count, NOT an exact count of their norms. The same result holds even when primes repeat, under the consistent-orientation hypothesis. Every target-3 configuration in separable-python.json has the predicted V (729, 6561 or 59049). At distinct-prime block checkpoints with log X<=(1+o(1))k log k, the divisor bound in SEPARABLE-BINARY.md improves the full-mask obstruction to K/n >= (9/8)^(k+o(k)) (equivalently log(K/n)>=(log(9/8)+o(1))k). This makes the gap from the required little-o particularly explicit. No claim about arbitrary coupled submasks follows from this exact full-vector count alone.
