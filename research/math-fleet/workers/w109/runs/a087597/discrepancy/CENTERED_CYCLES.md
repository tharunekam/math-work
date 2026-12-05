# All simultaneous-triangular solutions on 993 centered lines

This strengthens CENTERED_LINES.md by resolving 33 of its 43 cyclic languages. Across 993 of the 1,003 reduced odd ratios 0<u<v≤100, the complete list of positive input solutions contains 18 index pairs: the 16 in CENTERED_LINES.md, and (n,j,m)=(2,0,3) for u/v=1/5 and (32,8,528) for u/v=17/65. Here m=Tₙ and D(m)=Tⱼ. No bound on n or j is imposed on any of the 993 classifications. The ten ratios remaining at this checkpoint are 3/11, 5/19, 9/19, 5/27, 1/41, 1/49, 19/49, 9/67, 15/71 and 15/77.

## Combine necessary prefix and suffix states

Write n=vt+(v−1)/2 and j=ut+(u−1)/2 with t a nonnegative integer, and K₀=(u²−v²)/8. For an actual word m the units digit and K₀ give an accepting state of the trimmed graph. If the next digit inward from the right is b and the current digit is a, the previous state is forced by

    Kprev = (Kcurrent−v²|b−a|+u²a)/10.

Each lower difference digit must simultaneously match the corresponding digit of T(j). At width k the lowest k+1 input digits and k differences depend only on t modulo 2·10^(k+1). This follows by expanding T(z+cP)−T(z)=cP(2z+cP+1)/2 for P=2·10^(k+1). All surviving representatives are lifted by adding hP for 0≤h<10, giving exactly the next residue classes. A new branch requires the matching difference digit and a reachable preceding graph state. For an actual m of exactly k+1 digits, t<P, and the whole canonical word is tested directly before the next extension, so leading padding cannot introduce a missed small solution.

For 15 of the 43 old cyclic lines, the intersection becomes empty by width 2 and no full smaller input is a solution. The remaining 28 survive this early filter; positive finite counts at larger widths are not taken as evidence of infinitude.

## Resolve the nonbranching cyclic languages

For 18 of the 28, all cyclic components in the trimmed acceptance graph are simple cycles and no accepting path traverses two different cycles. Hence every accepted finite input is in a finite list or in a word family U Vᵏ W with k≥0. The enumeration permits acceptance at every point of the repeated cycle as well as every cycle exit and every acyclic tail. It yields eight fixed words and 34 moving templates over these lines.

With q=10^length(V), the numerical value of a moving word is m(k)=Aqᵏ+B, A>0. The coefficients are read exactly using the geometric sum for the repeated block. Put d=lcm(denominator(A),denominator(B)). The square condition on 8m(k)+1 requires that

    c qᵏ+e be an integer square, where c=8Ad² and e=(8B+1)d².

The denominators divide the odd q−1, so e≠0. If e has a nonsquare local square class at p=2 or 5, all k large enough to make vₚ(cqᵏ)≥vₚ(e)+t are excluded, using t=3 at 2 or t=1 at 5. All smaller k are checked directly. Otherwise intersect quadratic-residue conditions at odd primes coprime to ten whose q-orders divide 2520, exactly as in RECURRENT_ENDPOINTS.md. An odd common factor valuation requires zero reduced residue; an even valuation allows any quadratic residue. The intersection is empty for every template sent to this sieve. Thus each retained finite exception is known exactly, and the two extra pairs above are the only additions. Inspecting their original decimal words gives D(3)=0 and D(528)=36=T₈.

The root conjecture remains open. This result confines bounded-additive or o(√m) deviations from the tested rational-square slopes for simultaneous triangular pairs; the difference-of-squares derivation is in CENTERED_LINES.md.

Reproduction:
- `python centered_lines.py 100 centered_lines.json`
- `python joint_centered.py centered_lines.json 40 joint_centered.json`
- `python finite_centered_cycles.py joint_centered.json`

The recorded width 40 applies to the finite diagnostics of all 43 candidate lines. Counting any line as fully resolved requires an empty residue set or a proof over all repetitions.
