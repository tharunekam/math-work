# Exact hyperbolic quotient square-root classification (G23)

This strengthens binary_rank_profile.md. The rank-profile inequalities there are not only an exact numerical rank-drop relaxation: for the naturally associated symplectic quotient of a proposed leave Gram, they are a complete criterion for an alternating self-adjoint binary-field square root. They still do not imply an integer zero-one adjacency root, and they do not establish any universal H2 missing order.

## 1. Natural hypotheses automatically hold

Given symmetric binary-field P with diagonal equal to the proposed degree parity g, construct W=span{P^j 1,P^j g}, V=W^perp, R=W intersect V, Q=V/R as before. The operator P preserves W,V,R even when no graph exists, since W is P-invariant and P is symmetric. The dot product descends to a nondegenerate alternating form b on Q (1 lies in W). The induced D=Pbar is b-self-adjoint. For v in V,

    b(vbar,D vbar)=v^T P v=sum_i g_i v_i=0,

since P is symmetric in characteristic two and g lies in W. Therefore D is strongly alternating: b(x,D^j x)=0 for every j>=0. For even j=2k this follows from b(D^k x,D^k x)=0, and for odd j=2k+1 from b(D^k x,D D^k x)=0.

## 2. Hyperbolic paired-block decomposition (mathematical)

Let D be any self-adjoint operator on a finite-dimensional nondegenerate alternating space over F2 such that b(x,Dx)=0. It has a decomposition into two complementary, D-invariant isotropic subspaces U,U', paired perfectly by b. In dual bases, b has matrix J=[[0,I],[I,0]], and D has matrix diag(C,C^T).

Proof by induction on the dimension. Choose a vector v whose annihilator is the minimal polynomial m of D; such a vector exists by the rational canonical decomposition (take a cyclic vector in the largest invariant-factor block). Write r=deg m. The vectors v,Dv,...,D^(r-1)v are independent and their span U0 is invariant and isotropic, since all powers are alternating and D is self-adjoint. Nondegeneracy gives a vector w with

    b(D^i v,w)=0 for 0<=i<r-1,  b(D^(r-1)v,w)=1.

The span U0' of w,Dw,...,D^(r-1)w is invariant since m(D)=0. It is isotropic by the same all-power identity. Its cross matrix with U0 has entries b(D^(i+j)v,w), zero below the anti-diagonal in the sense i+j<r-1 and one on i+j=r-1. Reversing its columns gives a triangular matrix with unit diagonal. Hence the cross matrix is invertible; U0' has dimension r, the two spaces intersect trivially, and U0+U0' is nondegenerate. Its orthogonal complement is invariant by self-adjointness and retains the all-power alternating property. Induct there, and sum the first and second isotropic factors of each block. The resulting spaces U,U' are paired perfectly; self-adjointness in dual bases forces the two operator blocks to be transposes.

## 3. Exact necessary and sufficient rank criterion

For each monic irreducible f in F2[x] of degree e, let b_j be the successive rank drops of powers f(D)^j, with j>=1. Then D has an alternating self-adjoint square root if and only if

    b_j >= b_(j+1) >= 0,
    b_j divisible by 2e,
    b_j=b_(j+1) implies b_j divisible by 4e.

Necessity is the rank-profile theorem of binary_rank_profile.md, applied to the proposed alternating self-adjoint root (all its powers are alternating by the even/odd power argument). For sufficiency, use the decomposition of section 2. The number c_j=b_j/(2e) is the number of f-primary companion blocks of C whose exponent is at least j (over a splitting field, this is the number of Jordan blocks of length at least j for each root of f). Construct the decreasing nonnegative integer sequence

    d_(2j-1)=ceil(c_j/2), d_(2j)=floor(c_j/2).

The exact plateau condition is equivalent to monotonicity at consecutive pair boundaries; within each pair monotonicity is automatic. These finite sequences define a rational canonical matrix S with d_i-d_(i+1) companion blocks of f^i, for each f. Its dimension is that of C because sum_i d_i=sum_j c_j on every primary component, weighted by e.

Squaring a Jordan block of length i at eigenvalue mu in characteristic two produces blocks of lengths ceil(i/2),floor(i/2) at eigenvalue mu^2 (discard zero lengths). This follows by separating the even and odd positions in the nilpotent chain; the cross term 2mu N vanishes. Frobenius permutes the roots of every irreducible f over F2. Consequently S^2 has the same primary Jordan block multiplicities as C: its rank-drop count per root at level j is d_(2j-1)+d_(2j)=c_j. Rational canonical form gives similarity over F2, not merely over a splitting field. Thus conjugate S to R0 with R0^2=C. Now T=diag(R0,R0^T) squares to D in the paired basis, and J T=[[0,R0^T],[R0,0]] is symmetric hollow, hence alternating. Conjugating back gives the required b-self-adjoint alternating root on Q.

This proves sufficiency at the quotient level for every proposed Gram satisfying the natural diagonal consistency, not just existence of an abstract decreasing rank sequence. The quotient criterion is therefore complete within this particular relaxation. Further modular obstructions must exploit lifting through the removed Krylov space/radical or constraints over other moduli, rather than more rank powers on this quotient.

## 4. Full binary-field root consequence when all degrees are even

For all-even degree parity g=0, W=span(1). If N is odd, the ordinary dot product decomposes the full space into the nondegenerate constants and symplectic 1^perp, with R=0. Since P1=0, extend any quotient root by zero on the constants. It is self-adjoint for the ordinary dot product and alternating (its matrix is symmetric hollow), has A1=0, and squares to P. Conversely every such A induces a quotient root. Thus at odd N the criterion is an exact characterization of existence of an F2 hollow symmetric root with even row sums. Its entries are residues, not a guarantee that its integer square equals the original integer Gram.

For even N, one additional vector-lifting condition is necessary and sufficient after choosing a quotient root. Write c=1, choose e with <c,e>=1 (hence <e,e>=1), and U=span(c,e)^perp, a nondegenerate symplectic space identified with Q. Every symmetric hollow row-zero candidate P has the form

    P c=0, P u=b(w,u)c+D u, P e=w

for some w in U and alternating self-adjoint D on U. Indeed P maps the whole space to c^perp, self-adjointness supplies the displayed coefficient, and hollowness removes the c coefficient of Pe. An even-row hollow symmetric root A must similarly have

    A c=0, A u=b(v,u)c+C u, A e=v.

Its square has quotient C^2 and vector Cv, since b(v,v)=0 and b(v,Cu)=b(Cv,u). Hence the full lift exists exactly when a quotient root C can be chosen with C^2=D and w in im(C). The odd-order criterion is complete without this extra vector; the even-order vector-lifting classification is a distinct remaining problem. These are F2 roots only, and no universal forbidden order at the actual Ramsey scale is asserted.

## 5. Exhaustive exact finite check

The attached independent bitset audit enumerates ALL strongly alternating self-adjoint operators in symplectic dimensions 0,2,4,6: write J standard hyperbolic, and enumerate every symmetric hollow M, taking P=J M. For each dimension it enumerates all possible alternating self-adjoint roots A in the same manner, squares them exactly, and compares membership in that square set with the rank-profile criterion for every monic irreducible of degree at most the full dimension. No characteristic-polynomial numerical computation or graph heuristic is used.

    dimension  operators  rootable  excluded
    0          1          1         0
    2          2          2         0
    4          64         34        30
    6          32768      15128     17640

All 32835 operators agree exactly; 15165 are rootable and 17670 are excluded. The complete audit output reproduced byte-for-byte. This is an exhaustive check in the stated small symplectic dimensions, not a graph census at H2 orders. The auxiliary Lean module HyperbolicRootLift formalizes the block root lifts; its strict checker status must be read before claiming kernel acceptance. The canonical decomposition and graph-level criterion remain mathematical.
