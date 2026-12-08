# Repunit ground-exponent adjoint duality

Research-only ordinary proof; no claim that this is an unpublished theorem, no claim of a solution to the original universal A401119 theorem. This complements W23/W104 fixed-ground, septic, and repunit-subspace work. The canonical H4 and signed-parent publication gates are unchanged.

Let K=GF(2^m), m>=3, F(x)=x^2, M_a(x)=ax, and let 2<=k<=m-1. Put l=m-k+1. Write d_k=2^k-1 and D_k(x)=x^d_k+(x+1)^d_k. Define the F2-linear operator
A_{k,y}=F^k+M_y F+M_{y+1}.
Every A_{k,y} vanishes at 0,1. Multiplying D_k(x)=y by x(x+1) for x not in {0,1} shows that this is equivalent to A_{k,y}(x)=0. The two exceptional inputs have output 1. Thus if r_k(y)=dim ker A_{k,y}, the exact derivative fiber has size 2^r_k(y)-2 for y!=1 and 2^r_k(1) for y=1.

**Theorem.** The multisets of kernel dimensions r_k(y) and r_l(y), y in K, agree. The same holds upon removing outputs 0 and 1. The special dimensions are swapped: r_k(0)=gcd(k,m)=r_l(1) and r_k(1)=gcd(k-1,m)=r_l(0). In particular D_k has a fiber of size at least six if and only if D_l does.

**Proof.** Use the nondegenerate absolute-trace pairing (a,b) -> Tr(a b). The adjoint satisfies F*=F^-1 and M_a*=M_a. Let S(A)=F A*. Then
S(A_{k,y})=F^l+M_{(y+1)^2}F+M_y.
Its kernel has the same dimension as that of A_{k,y}. For each nonzero t in ker S(A_{k,y}), put u=F^l(t) and z=(y+1)^2 t^2/u. The root equation says y t/u=z+1. Hence
B=M_{1/u} S(A_{k,y}) M_t=A_{l,z}.
Multiplication by t and 1/u is invertible, so r_l(z)=r_k(y). The transformation sends the pair (y,t) to (z,u).

To see that this is a bijection of the sets of pairs, note that
S(B)=F B*=M_{t^2} F A_{k,y} F^-1 M_{1/u}.
Since A_{k,y}(1)=0, u lies in ker S(B). The second transformation has new root F^k(u)=F^{k+l}(t)=F(t)=t^2, since F^m is the identity. Its normalized operator is exactly F A_{k,y} F^-1=A_{k,y^2}. Thus applying the transformations for k and l successively sends (y,t) to (y^2,t^2). Simultaneous squaring is bijective on the pair sets (the root equation is preserved by Frobenius), proving both transformations are bijective. Each output y of dimension r contributes exactly 2^r-1 nonzero roots t, and r>=1. The bijection preserves r, hence dividing the pair counts by 2^r-1 proves equality of the output counts for each dimension. When y=0, the root equation gives z=1; when y=1, z=0; otherwise z is neither 0 nor 1. Consequently the same argument proves the nonspecial-output histogram identity separately. The formulas for the special dimensions follow from F^k(x)=x and F^{k-1}(x)=x, respectively. Finally a fiber has at least six inputs precisely when its kernel dimension is at least three. QED.

**Consequences for the nonclassical upper bound.** For a positive ambient exponent with residue d_k modulo 2^m-1, any six-input ground obstruction for d_l excludes it irrespective of the torus residue; the original subfield embedding transfers these six distinct inputs. This halves the repunit-length search domain (up to the fixed center), with no probabilistic assumption. For an even-m repunit permutation of uniformity at most four, gcd(k,m)=1 and gcd(k-1,m)=2; the nonspecial fibers have size at most two, so the dual repunit is APN (not necessarily a permutation). For odd m, a repunit permutation with uniformity at most four must have gcd(k-1,m)=1, and its dual is a permutation with the same complete derivative histogram. The already established septic exclusion for m>=6 now also excludes length m-2. These implications may overlap earlier negative-core and inverse-exponent classifications.

**Independent checks.** For m=3..13 and every k=2..m-1, direct polynomial-basis field arithmetic / primitive multiplicative tables gave 66 exponent cases, 163848 original derivative inputs, and 327564 distinct normalized-adjoint pair checks, including the double transformation and both histograms. From the existing W104 low-repunit witnesses, constructed 165 high-repunit six-input witnesses in 72 ambient fields (ground degrees 6..77). Independent scalar polynomial-basis verification checked every model's irreducibility, 1980 old/new original-power derivatives and 1155 separation inverses. The 165 generated PackedWitness Lean candidates are not compiled. No claim of 165 previously unknown exponent classes.

Local reproducibility archive contents (SHA-256):
- dual-transfer.json: 18588fd516d9f37d6a2c8935b1f1da8b19ad2759959d9775f0fbd8f0338b6305
- dual-small-replay.json: 7a7e935527842dba08d74dd00940c37186cd20e8137b288ef33104d552a28a9c
- dual-ground-lean-input.json: 571dd0d8e0548321c278a6df1a1002bf48ad98b35ec4835084bfaecdc062f12f

Priority: finish existing degree28/30 canonical Lean joins before new large certificate workflows. The present theorem itself is an ordinary proof, not yet a Lean theorem or a registered reduction.
