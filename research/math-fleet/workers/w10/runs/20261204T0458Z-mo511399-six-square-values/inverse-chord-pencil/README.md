# Reconstructing a cubic from three chords through a common point

The target is a product F(x)=(1+ax)(1+bx)(1+cx) with three distinct positive integer slopes and six distinct positive integer square inputs. Fix the three pairs (t_i,u_i) and the abscissa h of their common third intersection R=(h,k). Write F=1+A x+B x²+C x³, S_i=t_i+u_i, P_i=t_i u_i and W_i=(t_i−h)(u_i−h). The three lines can have different slopes and any rational ordinate signs.

For the line k+d_i(x−h), the quartic-free identity is F(x)−(k+d_i(x−h))²=C(x−h)(x−t_i)(x−u_i). Taking its derivative at h gives 2kd_i=C(λ−W_i), where λ=F'(h)/C. Comparing its x² coefficients gives d_i²=C(S_i+h+B/C). Thus (W_i−λ)²=L S_i+M with L=4k²/C and M=L(h+B/C). These equations also suffice after reconstructing F: the derivative and quadratic and cubic coefficients agree, and both sides vanish at h.

Interpolate the three values (P_i−hS_i)² on the basis (P_i,S_i,1), giving coefficients μ,ν,K. The interpolation matrix is independent of h. Put L=ν+hμ, M=K+μ²/4, Δ=ν²+4h²K and λ=h²+μ/2. Then the reconstruction is

    A=(2μν−8hK)/Δ
    B=4(M−hL)/Δ
    C=4L/Δ
    k²=L²/Δ.

These identities follow from solving F(h)=k² and F'(h)=Cλ. In particular, C≠0, L≠0, Δ≠0 and a positive rational square Δ are necessary in this model. Given rational k, the stated line slopes recover the signed ordinates. Positive integer slopes and six distinct positive inputs must still be checked on F.

If the three pairs are distinct and the interpolation determinant vanishes, their distinct (S_i,P_i) are collinear. When the three sums are equal, a monic quadratic in P cannot agree with an affine function of P at all three points. Otherwise P_i=αS_i+β with three distinct sums. Comparing the quadratic coefficient in S gives h=α; W_i is then constant and the required L vanishes. For a positive target, k=0 is also excluded: a chord through the branch point h must satisfy (t−h)(u−h)=(h−e_1)(h−e_2) by differentiation, where e_1,e_2 are the other branch roots. All roots lie in [−1,0), so positive t,u make the left side greater than 1 while the right side has absolute value less than 1. The point at infinity can be the third intersection only for a pair sharing an abscissa.

## A globally checked deformation of the five-input control

With h=779/46, the pairs (8,89), (4,17), (17,4870844) recover (A,B,C)=(332,15511,15180), k=406725/46, and slopes a,b,c=1,55,276. The three chord slopes are 1321, 769 and −271919. The mark 17 occurs twice with opposite signed ordinates, so this supplies precisely five distinct inputs.

Keep these five integer inputs and h fixed. Let the sixth candidate t range over all positive integers. Any division into three pairs has one choice of the old mark paired with t and one of three pairings of the remaining four old marks. For all 15 choices, the code derives an integer polynomial fraction N(t)/D(t)=C(t). Isolating the real roots of (N−6D)D gives all integer bands on which C≥6. Negative and positive tails lie outside the bands as certified by polynomial sign. There are exactly 357,789 (pairing,t) values across the 15 choices, with some bands above 10¹². Only two yield integer C. Both are the same five-mark control with t=17, once for each occurrence that can be designated as the new mark. This excludes every six-distinct extension of those five marks with this shared h, even if the coefficient triple is allowed to change.

Independently, audit.py determines all integer bands without calling a root-isolation routine. It certifies the infinite tail by an exact coefficient shift and bisects the remaining integer interval. On [a,b] it tests the coefficients of (1+z)^d G((a+bz)/(1+z)), G=(N−6D)D. Strictly positive or strictly negative coefficients decide the whole interval. Degenerate endpoint cases are tested directly. This method reproduced every band and surviving integer C and verified all three signed control chords. The individual case pairing (8,89),(4,17),(t,4870844) also has a short sign certificate: D and 6D−N have strictly positive coefficients after either substitution t=16−z or t=18+z, z≥0. Only t=17 remains.

## Fixed six marks with variable rational h

For each of the specific replacements 17→16 and 17→18 in the third pair, reduction gives C(h)=N(h)/D(h), with coprime polynomials of degrees 3 and 4 and D irreducible over the rationals. Writing h=p/q in lowest terms gives C=qN_h(p,q)/D_h(p,q), where the subscript denotes homogenization. If C is integral then the nonzero signed integer D_h(p,q) divides the homogeneous resultant of D_h and qN_h. Indeed both evaluated forms are multiples of their common divisor g, and the homogeneous Bézout identities give g dividing the resultant times powers of p and q, hence the resultant. Here its absolute value equals |lc(D) Res(D,N)|. Also Δ/D is a nonzero rational constant, so (Δ/D) D_h(p,q) must be a rational square. Each of the remaining finitely many denominator values gives an irreducible binary quartic Thue equation. This is a finite reduction for these two choices. The Thue equations were not solved. Different pair sets can lead to cancellations, repeated poles or lower degrees and require their own case analysis.

To reproduce from this directory run deformations.py, audit.py and fixed_six.py with Python and SymPy. The JSON gzip files are deterministic compressed copies of their outputs.
