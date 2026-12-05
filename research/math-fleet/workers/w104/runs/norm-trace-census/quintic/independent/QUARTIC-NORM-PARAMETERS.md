# A quartic test for all nonground quadratic-subfield fibres

Use k=F_Q, K=F_q with q=Q^h, E=F_(Q²), L=F_(q²), h odd ≥3, and σ a generator of Gal(K/k). The positive exponent d is one modulo q+1 and the negative of the exponent of σ modulo q−1. For any Y∈L outside K define p=Tr_(L/K)(Y), C=N_(L/K)(Y)/p², with absolute binary trace Tr(C)=1. The physical target is its unique square root y. The formulas below first reconstruct arbitrary non-ground outputs and then enumerate exactly all y∈E outside k using a polynomial of degree at most four.

## Fold the two ordered norms at the start

Let n=N(x), n'=N(x+1) for a physical input. For a non-ground output n,n' are nonzero and unequal. Set t=n'/(n+n'); swapping x and x+1 sends t to t+1. Put s=t²+t and λ=t+t^σ. The number 1+λ is nonzero because Tr_(K/k)(λ)=0 and Tr_(K/k)(1)=1. Define W=(n n^σ p)⁻¹ and T=(n' (n')^σ p)⁻¹ as in ODD-DEGREE-BIJECTION.md. With X=W(t+1)/t^σ, the ratio T/W=(n/n')^(1+σ) gives

    W=t^σ X/(t+1),     T=(t^σ+1)X/t,      W+T=(1+λ)X/s.

Changing t to t+1 swaps W,T and keeps X fixed. Thus t modulo F₂ and X parameterize unordered input pairs. Write V=(1+λ)X. For f(U)=U²+U+C, the norm identities are n²=f(T)/(W+T)² and (n')²=f(W)/(W+T)². Since n²/(n')²=(t+1)²/t², f(T)/f(W) has that same ratio. Expanding the ratio or substituting the displayed W,T gives

    C=X²+λX,       Tr(C)=Tr(V).
    f(W)=t² V(s+V)/s²,      f(T)=(t+1)² V(s+V)/s².

Conversely take t∈K outside {0,1}, X∈K with Tr(C)=1, and form the quantities above. The trace condition gives V≠0 and s+V≠0, as Tr(s)=0. Put J=1+s/V and take the unique nonzero p∈K satisfying

    p^(−2)=(s^σ X)² J J^σ.

For either root Y of Y²+pY+p²C=0 the unsquared physical inputs are the two distinct square roots specified by x²=(Y+pT)/(p(W+T)) and its increment-one partner. Taking norms in this equation yields n²=(t+1)²J, (n')²=t²J. Substitution of p^(−2) then gives the exact two identities (n n^σ)⁻¹=pW and (n'(n')^σ)⁻¹=pT. Thus the original derivative has square Y. Conversely the ordered original norms recover t and then X uniquely. For the targets in E outside k we require p,C∈k. The pairs with t∈k are the E-inputs given by the binary trace test of ODD-DEGREE-BIJECTION.md; only λ≠0 remains in the census below.

## Eliminate all but at most four ground translations

Enumerate X∈K^×. A candidate C∈k with absolute trace one must satisfy λ=X+C/X=t+t^σ. Taking relative trace gives

    Tr_(K/k)(X)=C Tr_(K/k)(1/X).

If the right trace factor is nonzero, this determines C. If only the left trace is nonzero, skip X. When both vanish, consider the Q/2 binary trace-one values of C. Discard λ=0 and solve t₀+t₀^σ=λ; its image is the relative trace-zero hyperplane by cyclic additive Hilbert 90 (also by the kernel and dimension count). The solutions are t₀+c for c∈k. Modulo swapping the input pair they are indexed by the distinct z=c²+c in k of binary trace zero. Put s₀=t₀²+t₀, so s=s₀+z. In the formula for p^(−2) the quantities X, V and λ are fixed, giving the quartic

    P(Z) = [X²/(V V^σ)] · (s₀^σ+Z)² · (s₀+V+Z) · ((s₀+V)^σ+Z).

The required condition p∈k is precisely G(z)=0 for G=P−P^σ, the superscript acting coefficientwise. This polynomial never vanishes identically. Among the geometric roots of P, all lying in K, s₀^σ is the unique one of absolute trace zero. The other two have trace one since Tr(V)=1. If P=P^σ, its unique trace-zero root would be fixed by σ. Then s₀∈k, so t₀∈k since t₀ is quadratic over k and [K:k] is odd. This contradicts λ≠0. Thus there are at most four z to retain for each X,C, including all coefficient degeneracies.

Compute H=gcd(G,L_m), where Q=2^m and L_m(Z)=Z+Z²+⋯+Z^(Q/2). This linearized polynomial has precisely the trace-zero elements of k as its simple roots, since L_m(Z)²+L_m(Z)=Z^Q+Z. Compute its remainder modulo G by successive squarings; G may have smaller nonnegative degree. Each of the at most four roots of H is recovered deterministically by splitting with L_m(γZ) on a binary basis of k. The trace pairing distinguishes any two distinct roots. Recover c with c²+c=z, set t=t₀+c, and use the preceding inverse formulas. This enumerates every non-E pair once per prescribed target Y, directly in the original coordinates.

## Cost and independent checks

There are q−1 values of X. The number N of nonzero X for which both relative traces vanish has the elementary bound

    N ≤ q/Q²+2√q.

Indeed use additive-character orthogonality to write Q²N as the sum over a,b∈k of Σ_(X∈K^×) χ_K(aX+b/X). The constant term contributes q−1. Each sum with only one nonzero coefficient is −1. For a,b both nonzero the Artin–Schreier curve u²+u=aX+b/X has exactly two simple poles and genus one. It has one rational point above each pole, and Hasse gives absolute value at most 2√q for the inner sum. Trying all Q/2 possible C in the double-zero case therefore costs O(q/Q+Q√q)=O(q) for h≥3. The remaining field operations per X,C take polynomial time in log q using binary linear sections and bounded-degree polynomial gcds. Thus the complete nonground E census takes O(q·polylog q) bit operations with choices of finite-field models and bases supplied, while the original field has q² elements. The census itself works over K; a quadratic extension is needed only to materialize requested original inputs. If the two ground traces vanish but λ=0, the ground-input rule already accounts for the physical coordinates.

The small independent checker deliberately also enumerates every original field element and compares exact input sets, so its total running time includes that direct validation. It uses the actual quartic polynomial gcd and trace splitting on the candidate side. The 21 records in quartic-results.json reproduce all previously checked direct field sets through a 1,048,576-word field. The half-field result also shows that D⁻¹(k)⊂E for the derivative D. For ground y≠0 the ground-input quadratic has coefficients in k, forcing its K-roots into k; in the trace-one case the unique z with z z^σ=y^(−2) is 1/y∈k, putting those inputs in E. Every x outside E with D(x)∈E thus contributes at least six original inputs to its target by the odd orbit argument. In particular differential uniformity at most four implies D⁻¹(E)=E.
