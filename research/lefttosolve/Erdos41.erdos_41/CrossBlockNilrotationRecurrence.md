# Genuine difference recurrences in fixed two-step nilrotations

Consider the explicitly presented two-step group

    G=R^r×R^s,     (x,z)(y,w)=(x+y,z+w+B(x,y)),

where B:R^r×R^r→R^s is bilinear with integer coefficients. Then Γ=Z^r×Z^s is a lattice. Assume the vectors B(u,v)−B(v,u) span R^s, so every nonzero vertical character detects a nonzero commutator. Let X=G/Γ and let the horizontal part ω of a fixed nilrotation have 1,ω₁,…,ω_r rationally independent. This includes the usual connected Heisenberg examples. For rich integer B₃ blocks B_N,C_N as in [CrossBlockBilinearWeyl.md](CrossBlockBilinearWeyl.md), choose x∈B_N,y∈C_N independently and observe the orbit point g^(x−y) x₀ from any fixed basepoint x₀∈X.

**Every weak limit of these orbit distributions is Haar along the vertical torus conditional on its horizontal projection.** For B_N=C_N the same assertion holds using the uniform law on the true distinct nonzero integer differences: the diagonal probability tends to zero, and the Sidon property gives each directed gap exactly once. In particular, for every neighborhood U of any given basepoint x₀, the proportion of true nonzero gaps h of B_N for which g^h x₀∈U is bounded below by a positive constant depending on U and the group, for all sufficiently large blocks. This applies to blocks at arbitrary late physical scales in a hypothetical counterexample to Erdős 41.

For the same fixed nilrotation, every weak limit of the orbit distribution sampled **uniformly on the actual infinite** 3A∩[0,N], for a positive-lower-cubic-density B₃ set A, is likewise Haar along the vertical torus. The conclusions identify the nonabelian component of the limits; the horizontal marginal can retain a linear Bohr bias.

## Explicit reduction of a vertical character

Prior to reduction by Γ the orbit has coordinates

    x(n)=nω+x₀',     z(n)=ζ₂ n²+ζ₁n+ζ₀

for fixed vectors; this follows by bilinearity from the group law and also allows the same central quadratic polynomial drift. Right multiplication by (−floor x(n),0) gives reduced horizontal coordinate {x(n)} and central coordinate z(n)−B(x(n),floor x(n)) modulo Z^s. For a nonzero vertical Fourier character m∈Z^s, write B_m(u,v)=m·B(u,v). Its vertical phase equals, up to a bounded piecewise rotation factor and a linear phase,

    e(g₂ n² − ∑_(i,j) (B_m)_(ij) ω_i n floor(ω_j n)).

Indeed constant horizontal offsets in the first factor multiply floor(ω_j n+offset) and so yield a linear phase times a bounded function of {ω_j n}; shifting the argument of each floor changes it by a bounded integer depending only on {ω_j n}. Multiplying the latter carry by an integer coefficient times ω_i n uses only {ω_i n}. All the bounded factors have possible discontinuities along finitely many coordinate walls on the horizontal torus.

The skew condition in [CrossBlockBracketQuadratics.md](CrossBlockBracketQuadratics.md) for this phase is precisely the skew part of B_m, up to sign and a nonzero scalar. In fact in the independent basis formed by 1 and the ω_i, the bracket slopes are integer linear forms in those horizontal coordinates. Even if one must append more independent numbers for the quadratic coefficient, the commutator entries on the original ω-coordinates remain B_m(e_i,e_j)−B_m(e_j,e_i). They cannot all vanish by the spanning hypothesis. Thus the diffuse case of the bracket theorem applies no matter what central quadratic coefficient occurs.

For any continuous function on X, average along central torus translations against its characters; vertical Fejér summation approximates it uniformly by finitely many such modes. In the reduced fundamental chart each mode has the vertical character just described times a bounded horizontal coefficient continuous away from the coordinate walls, by continuity of the original function. A horizontal character in n=x−y separates in the two endpoints. Approximation of the remaining bounded piecewise continuous horizontal factors is legitimate also for true gap samples: each wall has vanishing mass in its shrinking neighborhoods, since fixing y leaves a short-arc test for ω_i x, and the exact B₃ triple-count nonconcentration from the bracket note applies. On compact subsets away from the walls use uniform continuous approximation, followed by trigonometric polynomial approximation. Hence every nonzero vertical mode has limiting expectation zero, also after multiplication by any continuous horizontal test. Fourier uniqueness on the vertical torus gives the claimed conditional Haar law. The signed pair sample x−y is covered by replacing the second block by its reflection and absorbing its physical translation. For the global 3A distribution use the true-label statement in the bracket note; its positive density controls horizontal approximation errors against the entire integer orbit.

## Positive density of return times on true gaps

Let D be a small horizontal neighborhood of zero such that, for horizontal locations in x₀'+D, the vertical Haar average of a nonnegative continuous function F supported in U is bounded below by some c>0. Such F and D exist by continuity, local triviality of the torus bundle and openness of U. Choose a smaller D' with closure in D. Cover the compact horizontal torus by a finite partition into K sets with every within-cell difference in D'. For any B_N, the horizontal difference ω(x−y) lies in D' with probability at least 1/K, by Cauchy–Schwarz on the cell masses of ωx. To pass to subsequential limits use a continuous horizontal cutoff equal to one on the closure of D' and supported in D. The conditional-Haar result bounds the limiting average of F below by c/K for every subsequence. Removing the zero-gap diagonal changes it by o(1). This establishes the uniform positive liminf of returns. The argument gives no positive relative frequency for a predetermined disjoint pair of blocks whose horizontal marginals avoid one another.

This statement is proved for the integral bilinear presentation and stated irrational horizontal hypothesis. It does not identify a nilfactor for arbitrary measure-preserving systems, nor does it settle the unrestricted B₃ density conjecture.
