# Dyadic returns and the stationary center

Let X(t,i) be the genuine single-black-seed Rule 30 orbit, P=2^r, and e(r) its first right-moving offset whose value at age P differs from its initial value. Rowland introduced this record in *Local Nested Structure in Rule 30*, §§1–3. The current stationary-density theorem is open.

The cells at age P and positions P−e(r)+1 through P−1 are white. The cell at P−e(r) is black because its initial moving-coordinate value was white and its lag-P value is its Boolean complement. The other inner boundary site at −P+1 is black by Rule 30 at the left boundary, so e(r)<2P.

If P≤e(r), put h=e(r)−P. The white gap contains the entire backward light cone of the stationary center for each of the first h rows beginning at P. At age P+h, the black cell at −h reaches the origin along the right-going front. The opposite black boundary at P lies strictly beyond the cone since h<P. Thus the first black center time at or after P equals e(r) in this case. The argument includes h=0.

Write B(n) for the number of black centers before n. In particular B(e(r))=B(P) whenever e(r)≥P. If the stationary frequency is 1/2, take signed discrepancy precision 2k+1 at both P and e(r). Subtracting the two bounds and using the count equality gives k(e(r)−P)≤P. Consequently limsup e(r)/2^r≤1 is necessary for the registered statement. This argument supplies no estimate proving the required balance when e(r)<P.

All-row lower growth comes from a separate argument. For a normalized right-moving row, let a(s) be its first difference at lag 2^s when this coordinate exists. Strict increase and the anchored Newton-degree restart give a(r+1+u)≥a(r+1)+2u whenever a(r+1)=a(r)+1 and u<2^r. A first-failure argument then yields 2s≤a(s)+n for 1≤s<T(n), where T(0)=2 and T(n+1)=T(n)+2^(T(n)−1). For every finite tested width, a row with arbitrary infinite interior has a finite extension preserving that prefix for all times. In the finite extension every dyadic record exists, since the outermost occupied site shifts two offsets per tick. Thus the prefix inequality applies uniformly to all normalized right-moving rows, including those without global difference records. It bears on Rowland’s pointwise minimum over all inputs.

Prior checkpoint d43a05e650889c9fa393c0cb97d0144a75089df0 kernel-verified the stronger pinned singleton interception 2s+7≤e(s)+n, with initial T(0)=265 and s≥9. The all-row generalization, stationary binding and end-of-gap assertion are separately tracked candidates until each pinned compiler receipt has exit zero.
