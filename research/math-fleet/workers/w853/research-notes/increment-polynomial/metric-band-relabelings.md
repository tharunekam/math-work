# Metric relabelings compare the full distance-band permanent

For every order \(n\ge2\), let \(f\) permute \(\{0,\ldots,n-1\}\) and fix zero. If it satisfies
\[
 |f(i)-f(j)|\le f(|i-j|)\quad(0\le i,j<n),
\]
then the natural permanent is at most the relabeled permanent, with the full integer weights of OEIS A085807. More generally, use arbitrary cumulative nonnegative weights, or the increment indeterminates themselves. Simultaneously reorder the natural matrix's rows and columns by the vertex permutation \(f\). At \((i,j)\) its distance is then \(|f(i)-f(j)|\), at most the relabeled distance \(f(|i-j|)\). Applying cumulative weights preserves entrywise coefficient domination. Monotonicity of the nonnegative permanent polynomial proves the result.

There are explicit full-range permutations of this kind. For \(M\) equal to \(2n-2,2n-1\) or \(2n\), choose a unit \(a\) modulo \(M\) and set
\[
 f(d)=\min((ad\bmod M),(-ad\bmod M)).
\]
This is multiplication by \(a\) on the classes modulo sign, using their nonnegative representatives. For odd \(M=2n-1\) these representatives are exactly \(0,\ldots,n-1\). For even \(M=2n-2\) the same holds including the fixed antipode \(n-1\). For even \(M=2n\), the full representative list is \(0,\ldots,n\), and the omitted antipode \(n\) is fixed, so the desired restriction is a permutation. The displayed f is distance from zero in the cycle metric after multiplication; its reverse triangle inequality gives the hypothesis at every pair of vertices. In particular \(a=2,M=2n-1\) gives \(f(d)=\min(2d,2n-2d-1)\) and changes inner and outer ranks simultaneously.

More generally, any vertex permutation \(\tau\) with \(|\tau(i)-\tau(j)|\le f(|i-j|)\) suffices by the identical argument. These criteria cover subfamilies of the complete original claim. They do not establish it for other relabelings.
