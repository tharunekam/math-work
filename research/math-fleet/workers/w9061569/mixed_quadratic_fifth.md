# Two macroscopic mixed quadratic sectors: fifth-moment obstruction

G26, W9061569. This is a conditional spectral-family exclusion for actual C4-free graphs, not Erdős 552(ii). It uses the earlier cubic spectral bound and Perron estimate, and the previous signed fifth-moment ledger as motivation. It is not a rerun of G16 private pairs, parity or rounded cuts.

Fix j>=0, eta in {0,1}, n=(d+j)^2+floor((d+j)/2)+eta=d²+s. Consider simple C4-free graphs of minimum degree d with d tending to infinity. Suppose two disjoint mixed-sign monic integer quadratic root pairs occur in the nonprincipal spectrum, the roots within each pair having equal multiplicities m,k respectively, with m,k>=epsilon*n for a fixed epsilon>0. Let r=n-1-2(m+k) count the residual nonprincipal multiplicities. Submultisets of the spectrum are allowed.

**Theorem.** If r=o(sqrt(d)), then after passage to a subsequence the two pairs have polynomials X²-tX-(d+B), X²+VX-(d+C), with fixed integers t,V>0, B,C, and
  alpha=mean(deg-d) -> j+3/4-tV/2,
  4(VB+tC)=(t+V)(4j-1-4tV).
In particular 4 divides (t+V)/gcd(t,V), hence tV>=3. Thus at j=0 this is impossible, regular or irregular. It is impossible for regular graphs for every fixed j (the required tV=2j+3/2 is not integral). Equivalently, for these families r=Omega_{j,epsilon}(sqrt(d)). For j=1 the only permitted positive traces are 1,3 in either order, with alpha tending to 1/4 and multiplicity ratio 3:1. No existence assertion follows.

## Proof

All constants below depend at most on the fixed j and epsilon. The earlier basic graph and spectral identities in cubic_annihilator_gap.md give degree vector g=d1+u, 0<=u_i=O_j(1), alpha=mean u, simple Perron eigenvalue lambda=d+alpha+O_j(1/d), and all other eigenvalues O_j(sqrt(d)). Write A for adjacency, L for the zero-codegree off-diagonal leave, J=11^T. Then A²=J+diag(g-1)-L and
  E=sum_nonprincipal (z²-d)²=(2j+3/2-2alpha)nd+O_j(d²).
The latter follows by tr A²=n(d+alpha), tr A⁴=sum_i(2g_i²-g_i), and subtracting (lambda²-d)².

Since m,k>=epsilon*n, each of the four roots has squared magnitude d+O(sqrt(d)), and is within O(1) of its respective signed sqrt(d). Consequently the two integral traces t,v are bounded. Pass to a subsequence with fixed traces. The exceptional sector (principal and r other roots) has trace T=d+o(d), second power U=d²+o(n), third power d³+O(d²), and nonprincipal fifth power o(d³), by the spectral bound and r=o(sqrt(d)). Since mt+kv=-T, and both multiplicities are macroscopic, the traces have opposite strict signs (one zero cannot cancel a nonzero integer times a macroscopic multiplicity). Relabel v=-V<0<t. Thus
  m=Vn/(2(t+V))+O(d), k=tn/(2(t+V))+O(d).
Write products as -(d+B), -(d+C); initially B,C=O(sqrt(d)) integers.

The second power identity gives
  2(mB+kC)=n alpha+(1+r)d-U-m t²-k v².
Thus VB+tC=O(1). The third power identity, using pair third powers t³+3t(d+B) and v³+3v(d+C), gives
  tr A³=d³+3mt(B-C)+O(d²).
Indeed the exceptional cube sum is d³+O(d²); the cancellation of the terms 3d(mt+kv) costs O(d²), and replacing kv by -mt costs O(d^(3/2)) in the C term. Every neighborhood induces a matching in a C4-free graph, so tr A³<=sum g=d³+O(d²). It follows that B-C<=O(1), and also tr A³=d³+O(d^(5/2)).

The key extra one-sided bound is genuinely graph-specific. Set a=t+v, R=L-diag(u), f(X)=(X²-tX-(d+B))(X²-vX-(d+C)). Since A²-(d-1)I=J-R,
  f(A)=(J-R)²-a A(J-R)+b0 A²+c0 A+const I,
  b0=tv-B-C-2, c0=tC+vB+a.
Consequently
  tr(A f(A))= n sum g -2 g^T R1+tr(A R²)
              -a tr(A²(J-R))+b0 tr A³+c0 tr A².
Exactly R1=(s+d-1)1-d u-Au. Therefore the first two terms equal
  n[n-2(s+d-1)](d+alpha)+4d g^T u+2u^T A u
    =d⁵+(5alpha-2)d⁴+O(d³).
This uses g^T u=dn alpha+sum u_i² and
  n[n-2(s+d-1)]=d⁴-2d³+2d²-s²-2ds+2s.
Also tr(A²L)=0, so tr(A²(J-R))=g^T g+g^T u=d⁴+O(d³), and
  b0 tr A³=-(B+C)d³+O(d³).
On the spectral side f vanishes on the two pairs. Each residual nonprincipal z contributes O(d^(5/2)) to z f(z), so
  tr(A f(A))=lambda f(lambda)+o(d³)
            =d⁵+(5alpha-a-2)d⁴-(B+C)d³+O(d³).
Subtracting gives tr(A R²)+c0 tr A²=O(d³).
Since
  tr(A R²)=tr(A L²)-sum_ij A_ij L_ij(u_i+u_j)
           >=-2 max(u) sum_i g_i,
and tr A² is asymptotic to d³, we have c0<=O(1), i.e. tC-VB<=O(1). This positivity is the fifth-moment step. Combined with VB+tC=O(1) and B-C<=O(1), it bounds B below and above, and then C. For instance, if all right hand constants are at most K, -K<=VB and (t+V)B<=(t+1)K. Pass to a subsequence with fixed integer B,C.

For each root pair with trace t and product -(d+B), the sum of squared residuals (z²-d)² is exactly 2t²d+t⁴+4t²B+2B². The exceptional nonprincipal contribution is O(rd²)=o(nd). Hence E/(nd)->tV, so alpha->j+3/4-tV/2. On the other hand, the second moment identity divided by n gives alpha->1+tV/2+(VB+tC)/(t+V). Equating proves the claimed integer relation. Divide it by gcd(t,V); its right-hand multiplier is odd, so 4 divides (t+V)/gcd(t,V). In particular 4 divides t+V, which is impossible when tV=1 or 2. At j=0 nonnegativity of alpha would require tV<=3/2. For regular graphs alpha=0 would require 2tV=4j+3, impossible.

## Scope and next step

The result is useful when there are two macroscopic rational quadratic factors. It excludes, for example, the irregular six-eigenvalue case with quadratic principal factor and two mixed-sign quadratic factors whose multiplicities both stay above epsilon*n. It also excludes the analogous regular family with a residual singleton of o(sqrt(d)) multiplicity at every offset. It does not exclude small multiplicity quadratic sectors, irreducible higher factors, or unrestricted spectra. The graph and asymptotic extraction above are mathematical; the companion Lean module checks the algebraic expansion, energy, one-sided offset bound, and integer arithmetic, not the entire graph theorem.
