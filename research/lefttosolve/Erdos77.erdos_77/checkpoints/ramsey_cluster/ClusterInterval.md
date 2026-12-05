# Cluster values under one-sided control of successive drops

For a bounded sequence of real numbers \(u_n\), suppose that for every \(\varepsilon>0\), all sufficiently late indices satisfy \(u_n-u_{n+1}<\varepsilon\). Then the set of subsequential limits is precisely the closed interval \([\liminf u_n,\limsup u_n]\).

The new step is the inclusion of every strictly interior value. Fix such a value \(t\), a tolerance \(\varepsilon\), and an arbitrary starting index. After the drop bound has taken effect, choose an index \(i\) where \(u_i>t\) and a later index \(j\) where \(u_j<t\). Some adjacent pair between them satisfies \(u_n\ge t>u_{n+1}\). Then \(t-\varepsilon<u_{n+1}<t\). This supplies arbitrarily late visits to each neighborhood of \(t\). Boundedness makes both endpoints cluster points, and every cluster point lies between them. The proof also extracts a strictly increasing subsequence converging to each point of the interval.

For the diagonal Ramsey numbers, consider \(u_n=\log R(n,n)/n\) for positive \(n\). Monotonicity of \(R\) and \(R(n,n)\le4^n\) give \(u_n-u_{n+1}\le\log(4)/(n+1)\). The logarithmic criterion thus applies, and exponentiation carries its cluster interval to that of the exact normalized roots. A nondegenerate interval still satisfies this conclusion. Determination of a common endpoint, its numerical value, and the parent theorem remain open.

The generic Lean declarations are in namespace `Erdos77Cluster`. The quantified form of the hypothesis also permits upward jumps of fixed size. The Ramsey specialization uses the separately developed `RamseyDrift` module.
