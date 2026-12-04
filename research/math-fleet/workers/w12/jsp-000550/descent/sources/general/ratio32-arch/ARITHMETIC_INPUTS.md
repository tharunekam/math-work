# Archimedean reduction for the five-term product ratio 3/2

This packet establishes the signed genus-two curve, a full unimodular rank-five Mordell–Weil basis, an independent pole-trace nonperiodicity proof and explicit height inputs. Integrating the real periods, applying the explicit logarithm bound, and reducing the resulting finite cutoff are additional steps. The calculations here do not by themselves classify the integral solutions.

## The signed pole and the short Abel integral

Write F(X)=X(X²−1)(X²−4). An admissible positive solution has centers y>x≥3 and satisfies 2F(y)=3F(x). Put t=y/x. For r=3/2 the identity F(rx)−rF(x)=r(r²−1)x³((r²+1)x²−5)>0 and monotonicity of F for x≥3 give 1<t<3/2. The divided center equation is

    (2t⁵−3)x⁴−5(2t³−3)x²+4(2t−3)=0.

Use the signed ordinate z=2(2t⁵−3)x²−5(2t³−3)=5(2t³−3)−8(2t−3)/x². Then z²=D(t), where

    D(t)=36t⁶+96t⁵−300t³+96t+81
        =25(2t³−3)²−16(2t⁵−3)(2t−3).

The two points at infinity O± have z/t³→±6. Set α=(3/2)^(1/5)>0 and Pα=(α,5(2α³−3)). The pole is over a degree-five field by Eisenstein at three; 2α is an algebraic integer with (2α)⁵=48. For a signed candidate D_P=[P−O+] and the fixed class Dα=[Pα−O+] use basis differentials dt/z and t dt/z. Their short Abel integral from Pα to P is denoted v.

Dividing the above equation by 2x⁴ gives |t⁵−3/2|≤5(15/8)/x²+2/x⁴. The mean-value theorem gives |t−α|<2/x². For x≥100 the interval is contained in [1,6/5], since α<11/10. On it |D′|<3000, and D(α)>4 since α³<13/10 (raise both sides to the fifth power). Thus D stays greater than one between α and t. Both endpoint ordinates are negative, since |z−5(2α³−3)|<95/x². Consequently

    0<|v₁|<2/x²,     |v₂|<3/x².

The nonzero component follows because α is irrational and dt/z has constant strict sign. Among 3≤x<100 the only solution is (12,13), with t=13/12 and signed z=−215/96. The two five-term blocks there overlap.

## Complete rank and the chosen basis

Use the following five divisor classes in order. The finite points listed represent their difference with O+.

| j | G_j | Coordinates in the full Magma basis |
|--:|---|---|
| 1 | (−1,15) | (0,0,−1,0,0) |
| 2 | (1,3) | (0,−1,0,0,0) |
| 3 | (−2,39) | (2,0,−1,−1,0) |
| 4 | (2,57) | (1,−1,−1,0,−1) |
| 5 | O−−O+ | (1,−1,−1,0,0) |

The actual default-unconditional Magma V2.30-1 run of basis32.m returned invariants (0,0,0,0,0), both completeness flags true, and the displayed rows among its fifteen control coordinates. Their determinant is −1, so G₁,…,G₅ are a basis of J(ℚ) and there is no torsion. The program input and full output are retained in basis32.m and magma-full.txt.

A separate two-descent proves the rank and two-saturation. The monic model is T=12t, W=288z. Its root polynomial is 288²D(T/12). The earlier endomorphism certificate gives splitting group S₆, hence J has no rational two-torsion. In the even-degree true-to-fake descent the omitted kernel has order at most two. The difference of the two infinities is in that kernel, and is nonzero modulo two: its rational halving would give a rational theta characteristic by adding O+ to the half. The six odd theta characteristics are the branch points and the ten even ones the unordered partitions of the branch points into two triples. The full group S₆ fixes none.

The script rank.gp reuses the certified sextic S-unit basis, with S over 2,3,5,20789. Its norm-square global quotient by rational scalars has dimension five. At 3 the sextic root algebra has degrees (2,1,1,2). The rational local two-torsion is represented by the stable unordered pairs, giving four elements including zero. Therefore dim J(ℚ₃)/2=2. The two actual local points with T=−30,−24 exhibit independent fake images modulo local scalars, and hence all of the local image. Exactly sixteen of the 32 global possibilities survive this place. Exact global squares check that G₁,…,G₄ have independent fake masks 6,11,10,14, spanning this order-sixteen space. Adding G₅ gives rank five and two-saturation. The odd index is removed by the independently computed full-basis determinant.

## Trace and Gaudron transversality

The norm of z−5(2t³−3) has the six simple roots of (2t⁵−3)(2t−3). The function has a simple zero at each chosen conjugate of Pα and at R=(3/2,75/4), with poles of order three at both infinities since ±6 differ from 10. Therefore

    Tr(Dα)=3G₅−[R−O+]=−G₁−G₂−G₃+G₄+3G₅.

This trace is not divisible by five. The second equality follows from the independent Magma coordinates (2,−3,−2,1,−1) in its original full basis. One can check nondivisibility and absence of rational torsion without any Mordell–Weil algorithm. Good primes 7,11,53 have Jacobian orders 143,197,2980. Every nontrivial prime-order rational torsion class is excluded by at least one reduction away from that prime. At 53, in s=1/(t−42), w=z s³, the reduced [596]Tr(Dα) has Mumford representation (s²+36s+41,25s+5), a point of exact order five. A rational multiple of five would instead give zero after this multiplication. All these statements are directly reproduced by trace.gp.

For every rational R′, Dα−R′ is nontorsion by its trace. With r=5 use Gaudron's 2006 Theorem 3.1 on A=J⁸, g=16, t=2, k=ℚ(α), D=5. Row β=(n₁,…,n₅,−1,m₁,m₂) sends the fixed endpoints (2G₁,…,2G₅,2Dα,0,0) to the nontorsion point 2(D_P−Dα). Each J is absolutely simple by the S₆ endomorphism certificate, and φ from this row is split by its sixth coordinate −1. The subgroup and graph argument in the coefficient-two Gaudron review applies verbatim: in (14) the constant is now 180^2106, with power one on each of the eight product factors, y=1, and the distance is ||2v||/(sqrt(2)||β||₂). The prescribed polarization is L=2Θ on each J.

## Standard Kummer height and numerical arithmetic

The standard Kummer map of [P−O+] has projective coordinates (0:1:t:96t²+72t³+12z). This follows by taking the original polar-coordinate formula on the difference class represented by (P,O−); the leading ordinate at O− is −6t³. On a candidate, after scaling by x³ the coordinates become the integral vector

    (0,x³,x²y,96xy²+192y³−180x³−192y+288x).

Using y<3x/2 and x≥3 gives hκ(D_P)≤3log x+log1200 without a primitivity condition.

For any algebraic point Q on J, the height increase under doubling on the Kummer is bounded by the coefficient one-norm of a tuple of four integral quartics representing duplication without geometric base points. The code constructs the tuple for this particular sextic by exact interpolation. It samples rational signed points and uses ordinary genus-two divisor addition in s=1/(t−3) to produce 181 distinct exact pairs of Kummer coordinates (P,2P). If u,v are the two Kummer coordinate vectors in a pair, every row v_j δ_i(u)−v_i δ_j(u) must vanish. The coefficient of X₂²X₄² in the Kummer defining quartic is one, as follows from the fourth-coordinate polar formula. Pruning this monomial in each output coordinate therefore leaves 136 unknowns, with no effect on the induced set of polynomial functions on the Kummer. The genuine duplication tuple gives a nonzero solution of this system. Exact modular elimination gives rank 135; the solution normalized to have final coefficient one is recovered by CRT and checked on every exact sample row. It follows that this tuple represents duplication everywhere: over ℚ the sample kernel is one-dimensional and the genuine tuple lies in it. Subtracting multiples of the defining Kummer quartic does not change values on the surface. The fact about existence of a base-point-free four-quartic duplication tuple is the genus-two duplication law, see Müller §2.

The four coefficient one-norms are 223125364, 700845172, 321401584 and 54514404289. Finite-place height corrections for an integral tuple are nonpositive in the upper estimate. Summing the geometric series gives

    hhat_{2Θ}(Q)−hκ(Q)≤log(54514404289)/3<9.

The algebraic pole is doubled five times in the integral power basis generated by 2α. After clearing denominators and removing rational content, all resulting coordinates are integral over ℤ. Since all conjugates of 2α have modulus <11/5, a coefficient-weighted absolute sum bounds the archimedean contribution. The final output gives hκ(32Dα)<9351log2. Therefore hhat(2Dα)<(9351log2+9)/256<26. The five doubled controls have hhat(2G_j)<15 as verified by their own exact doubling enclosures.

For the Gram lower bound let hκ−hhat≤25 on J(ℚ). The separate Magma HeightConstant transcript gives 9.27251178906172599512369993387 as an upper bound for hκ−hhat; using 25 leaves additional margin. The exact heights in height_bits.txt are the bit exponents of primitive projective coordinates at 128G_i and 128(G_i+G_j). Each hhat(Q) is between (b log2−25)/16384 and ((b+1)log2+9)/16384. Polarizing gives an interval Gram matrix in the five chosen basis vectors. The exact test by positive leading principal minors, with the maximum uncertainty row sum subtracted, gives λ_min>1/50. In particular every candidate has

    ||n||₂² ≤50(3log x+log1200+9).

The separate period logs and two period coefficients must be included before numerical lattice reduction.

Primary references: [Gaudron, 2006](https://www.numdam.org/article/ASENS_2006_4_39_5_699_0.pdf); [Müller, explicit Kummer equations](https://doi.org/10.1112/S1461157008000156); [Poonen–Schaefer, explicit descent for Jacobians](https://math.mit.edu/~poonen/papers/descent.pdf). The previously checked application of the true-to-fake kernel is detailed in ../ratio2/twist4-certificate/JACOBIAN_RANK.md; the Gaudron subgroup proof is detailed in ../ratio2/nonmatching/gaudron-review/REVIEW.md.

Run python replay.py --gp /absolute/path/to/gp using PARI/GP 2.17.2. The script reconstructs the finite-field and rank data, all rational/algebraic divisor doublings, the full interpolated tuple and the final rational height certificate. The Magma full-basis and height transcripts are retained separately; they were actual runs in Magma V2.30-1. The second HeightConstant number bounds an archimedean correction and is not used in the lower Gram bound.
