# Testing cubic exponents by binary linear systems

Let K be a finite field of characteristic two. For a power of binary weight three write d = 2^i + 2^j + 2^k. For every u define the F₂-linear map
Lᵤ(x) = (u^(2^j) + u^(2^k)) x^(2^i) + (u^(2^i) + u^(2^k)) x^(2^j) + (u^(2^i) + u^(2^j)) x^(2^k).
Put cᵤ = (1+u)^d + 1 + u^d. Define D(x) = (x+1)^d + x^d.

The identity D(x+u)+D(x) = Lᵤ(x)+cᵤ follows by expanding (x+u+1)^d, (x+u)^d, (x+1)^d, and x^d as products of three Frobenius iterates. Cubic and quadratic terms cancel. The coefficient of x^(2^i) consists of the two assignments of 1 and u to slots j and k, giving u^(2^j)+u^(2^k). Setting x=0 gives the constant.

There is a fibre of D of size at least six exactly when there are u,v ∈ K such that 1,u,v are independent over F₂ and the simultaneous system Lᵤ(x)=cᵤ, Lᵥ(x)=cᵥ has a solution. A solution supplies the three disjoint pairs {x,x+1}, {x+u,x+u+1}, {x+v,x+v+1}. Conversely, choosing one point from each of three disjoint pairs yields those offsets. Thus each candidate pair of offsets can be checked by comparing the ranks of a binary matrix and its augmented matrix. A consistent system supplies the six concrete inputs by back-substitution.

For a normalized derivative with multiplicities m_b, define S_j=Σ_b m_b^j. The number of ordered triples (x,u,v) satisfying the system and independence condition is exactly S₃−6S₂+8|K|. In a fibre of size m_b, x has m_b choices, the point x+u must avoid the two points in x's translation pair, and x+v must avoid the four points in the two chosen pairs. Thus each fibre contributes m_b(m_b−2)(m_b−4). The quantity is divisible by 48, since each unordered selection of three pairs contributes six orderings and eight choices of representatives. In particular, for cubic exponents S₃−6S₂+8|K| is also the sum of 2^{n-rank(Lᵤ,Lᵥ)} over independent offset pairs with a consistent stacked system.

The accompanying cross-check enumerates every exponent of binary weight three in degrees 3 through 6. It computes derivative fibres directly, verifies the polar identity at every point and every offset, and compares the exact ordered-triple count with the independently assembled binary ranks for all admissible offsets. The 35 cases include zero defects and positive defects. This finite check illustrates the criterion. It does not count the admissible exponents in the conjectured range.
