# Complete translated cases with first-five span at most six

For each possible sorted set of integer offsets 0=y1<y2<y3<y4<y5≤6, translation-uniform.md bounds t=y6 by t−mean(y1,...,y5)<1024(y5+1). Every integer t above y5 and below this limit was processed. The common origin h=x1 and all three positive integer coefficients had no external search cutoff.

For fast origin enumeration use the coefficient plane (l1,l2,l3) at offsets y_i. A possible solution has w_j=h+1/a_j in [h,h+1] and l1 Σwiwj+l2 Σwi+l3=0. Put m=(w1+w2+w3)/3. If l1≠0, then

m²+(l2/l1)m+l3/(3l1)=Σ_{i<j}(wi−wj)²/18∈[0,1/6].

After completing the square, m differs from one of the roots of the exact quadratic by at most sqrt(1/6) if the discriminant is nonnegative. If it is negative, then m lies within sqrt(1/6) of the vertex. The code uses integer-scaled l_i and floors the integer square root of the discriminant of 3l1 m²+3l2 m+l3, moving either approximate root by at most 1/(6|l1|). Since h≤m≤h+1, the five candidate integers from floor(approximate root)−2 to floor(approximate root)+2 cover every possibility. When l1=0 and l2≠0, m is exactly −l3/(3l2). The other degenerate cases cannot yield a solution as proved in translation-uniform.md.

For each candidate h the multi-affine polynomial l1 Σwiwj+l2 Σwi+l3 must attain zero on the box [h,h+1]^3. Its extrema occur at its corners, giving an exact additional filter. Absolute sextuples with x5≤25 are covered by all25-receipt.json and the uniform sixth-mark bound in README.md. Each remaining absolute sextuple uses the same all-slope bound and exact square checks as the first census.

The 15 shapes, 101,325 relative sixth-mark cases (see receipt for controlling total), and all derived integer origins are recorded in translated6-receipt.json. One oversize row was completed separately using exact residue filters before integer square testing. No six-mark positive-integer model exists in this cubic chart whose five smallest marks span at most 6.
