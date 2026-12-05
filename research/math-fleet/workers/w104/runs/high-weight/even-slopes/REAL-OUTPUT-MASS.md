# Exact mass of real differential outputs in quadratic extensions

Let K=GF(Q), Q=2^m, m≥2, and L=GF(Q²). Let x↦x^d be a power permutation of L. Write s=d modulo Q−1, r=d modulo Q+1, tr for the absolute trace on K and Tr for the relative trace from L to K. Write H for the Q/2 base elements h with tr(1/h)=1. The relative-trace-one pairs {v,v+1} in L correspond bijectively to h∈H by h=1/N(v). Let g(h)=(v+1)^d+v^d∈K and n_b=|{h∈H:g(h)=b}|. Then the exact number of inputs whose derivative lies in the subfield is

    N_real=2Q+4 Σ_(b∈K) n_b(n_b−1).

In particular, if at least Q/4 unordered pairs of distinct h share the same g-value, some nonzero real output has at least six inputs. The same holds if the image of g has at most Q/4 elements.

Indeed input slices Tr(x)=0,1 each give Q real outputs counted with multiplicity. For T=Tr(x)≠0,1 normalize v=x/T and put h=T²/N(x), h'=T²/N(x+1). The imaginary derivative is T^s(g(h)+g(h')). The points h,h' are distinct. Conversely given any ordered distinct h,h' with g(h)=g(h'), the difference of their reciprocals is trace zero and nonzero. Thus there are exactly two w solving

    w²+w=1/h+1/h'.

Both w lie outside 0,1. For either T=1/w there are exactly two v with v²+v=1/h; they have relative trace one. Taking x=Tv gives N(x+1)=N(x)+T+1=T²/h'. This correspondence is bijective and gives four inputs per ordered collision. Since a derivative of a permutation is nonzero at increment one, these inputs occupy only Q−1 real outputs. At Q/4 unordered collisions their total is 4Q. For the image criterion apply Cauchy–Schwarz to Σ n_b=Q/2, giving Σ n_b(n_b−1)≥Q/2 when at most Q/4 bins are occupied.

## All Frobenius torus slopes, with arbitrary base exponent

Suppose r≡±2^j modulo Q+1 and let k=gcd(2^j−s,Q−1). Then

    N_real=(k+1)Q.

To prove this, the squared output g(h)² is D_r(h)/h^s, where the binary Dickson polynomial satisfies D_r(u+u⁻¹)=u^r+u⁻r. In these Frobenius classes D_r(h)=h^(2^j). Thus the pair map squared is the monomial h↦h^(2^j−s). Two distinct h collide exactly when they differ by a nonidentity k-th root of unity ζ in K*. For every such ζ the conditions h,ζh∈H are equivalent to tr(z)=tr(ζ⁻¹z)=1 at z=1/h. These are independent binary linear functionals by trace pairing nondegeneracy and ζ≠1, hence have exactly Q/4 common solutions. Substitution into the mass formula proves the equality. The k-th root group includes exactly k elements also when 2^j−s=0.

Every occupied real fiber has even size. As k is odd, dividing the mass by Q−1 shows that some real fiber contains at least k+3 inputs. For k≥3 this proves exclusion for every binary weight. W23's NormPowerGcdSieve.lean already gives an exclusion via unrestricted uniformity for powers which rotate to xN(x)^i. The mass identity specifies the real-output distribution in aggregate.

## Complete real versus non-real dichotomy for inverse base and even m

Now let s=−1 and m even; take 0≤j<m and g=gcd(j,m), with gcd(0,m)=m. If m/g is even then k=2^g+1, so some real differential fiber has at least 2^g+4 inputs. If m/g is odd then k=1, and no real differential fiber has more than four inputs. The latter follows from injectivity of g(h) on H and the mass formula, which says no other input slices contribute. The base inverse derivative has at most two inputs at every b≠1 and exactly four at 1 (the binary boundary pair and the two other elements of GF(4)). The unique K*-root of h^(2^j+1)=1 is one, which is absent from H when m is even, so the high-multiplicity base output gains no extra pair from the second slice. This gives an exact decision on real six-input obstructions for this family, including all j in every power-of-two half-degree.

At b=1 in particular, an extra *trace-one-slice* pair occurs precisely when v₂(m)=v₂(j)+1, for j>0. If m/g is odd there is no such pair. Otherwise the k-th roots of unity form the circle of size 2^g+1 in GF(2^(2g)). When m/(2g) is even, every member has inverse absolute trace zero in K. When this quotient is odd, choose u in GF(2^g)* with tr_g(u)=tr_g(1/u)=1; the two trace-one sets have total cardinality 2^g in the group of size 2^g−1 and so intersect. The quadratic h²+uh+1=0 is irreducible over GF(2^g) since tr_g(1/u²)=1. Its two roots lie on that circle, and their trace to GF(2^g) is u. Thus both have absolute trace one in K, as do their inverses. They give additional pairs at b=1. This last criterion concerns the trace-one input slice; it does not assume what other slices may do at that particular b.

The W23 note TRACE-SLICE-FROBENIUS-SLOPES.md already proves exclusions using a quadratic polar-rank test, in particular in all power-of-two half-degrees at least 16. The exact total mass, the complete dichotomy and the specifically described output-one criterion above use the multiplicities of the whole real-output preimage.
