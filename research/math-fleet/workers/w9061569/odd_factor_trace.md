# Odd-degree trace penalties and the mixed cubic trace window (G25)

This is a new algebraic obstruction for actual C4-free minimum-degree witnesses, refining quadratic_partner_penalty.md. It does not prove the canonical Ramsey root. W103's regular-factor reduction and rounded-cut attribution are unchanged. All graph-level and asymptotic deductions below are mathematical; the cubic scalar trace-loss lemmas have their own strict checker.

## 1. Integral trace and odd conjugate count

Let m>=1 be an integer, d=m^2, and let x_1,...,x_r be real numbers with integral sum, r odd. No irreducibility is needed here. Put

    v_i=x_i^2+x_i-d,    V=sum v_i^2,    Q=sum x_i^2.
    e_i=||x_i+1/2|-m|,    t_i=min(e_i,1/2).

Choose s_i in {+1,-1} with s_i(x_i+1/2)>=0. Since sum x_i and m sum s_i are integers and r is odd,
    |sum (x_i+1/2-s_i m)|>=1/2.
The triangle inequality gives sum e_i>=1/2. Truncating each at 1/2 preserves this lower bound.

For a>=0, e=|a-m| and t=min(e,1/2), we have
    |a^2-m^2| >= (2m-1/2)t.
Indeed, if a>=m the left side is (a-m)(a+m)>=2m t. If a<=m, then a<=m-t, so the left side is at least 2mt-t^2 >=(2m-1/2)t. Taking a=|x_i+1/2| and using a^2-m^2=v_i+1/4 yields
    |v_i|+1/4 >= (2m-1/2)t_i.
Summation gives sum |v_i|>=m-(r+1)/4. Combining nonnegativity and Cauchy-Schwarz proves the exact universal bound

    V >= max(0,m-(r+1)/4)^2/r.                         (1)

Thus a complete monic odd-degree integral real-rooted factor of degree r has a strictly positive half-shift energy cost when r<4m-1. For cubic factors this is

    V >= (m-1)^2/3.                                  (2)

In particular the ordinary signed deficit D_f=-2 sum x_i(x_i^2-d)-sum (x_i^2-d)^2 is exactly Q-V and is at most Q-(m-1)^2/3. This is a penalty of (1/3-o(1))d PER cubic factor, or (1/9-o(1))d per root. The transformation x -> -x-1 leaves V invariant and preserves integral trace. Note this is an integer trace obstruction, not another norm evaluation or reflection count.

## 2. Mixed cubics: only four inner traces have order-d positive deficit

Suppose r=3, m>=20, and the real roots have both signs. If D_f<=0 there is nothing to prove. Otherwise Q>V. Since x_i^2=d+v_i-x_i, Cauchy gives
    Q <= 3m^2+sqrt(3V)+sqrt(3Q) < 3m^2+2sqrt(3Q).
Writing z=sqrt(Q/3) yields z^2<m^2+2z and z<1+sqrt(m^2+1)<m+2. Consequently
    Q<3(m+2)^2,   |v_i|<sqrt(3)(m+2)<2m.
For a=|x_i+1/2|, |a^2-m^2|<2m+1/4. If e_i>=2 then this square difference is at least 4m-4, a contradiction for m>=20. So e_i<2 and in particular a>m-2. The signs of x_i and x_i+1/2 are therefore identical. Because the cubic is mixed-sign, sum s_i=+1 or -1. Define q=m sum s_i in {m,-m} and a0=sum x_i in Z. Using
    |a^2-m^2|=e_i(a+m) >= (2m-2)e_i
and the preceding Q,V bound gives
    |a0-q+3/2| <= sum e_i
      <= (sum |v_i|+3/4)/(2m-2)
      < (3(m+2)+3/4)/(2m-2) < 2.
The left side is a nonnegative half-integer, so it equals 1/2 or 3/2. This proves the eight-trace window for any positive deficit:
    a0 in {m-3,m-2,m-1,m,-m-3,-m-2,-m-1,-m}.

When the trace is not one of the four inner values
    a0 in {m-2,m-1,-m-2,-m-1},                        (3)
its distance from the actual center q-3/2 is 3/2. Then
    sum |v_i| >= (2m-2)*3/2-3/4 > 3m-4,
    V >= (3m-4)^2/3,
and
    D_f=Q-V < 3(m+2)^2-(3m-4)^2/3=20m+20/3 <=21m.
The same bound trivially holds for nonpositive D_f. Thus all mixed-sign cubics outside (3) have D_f<=21m; this is only O(sqrt(d)), not O(d). Both the four-element inner window and the eight-element positive-deficit window are invariant under trace reflection a0 -> -a0-3. The proof is for all real triples of integral trace, including irreducible factors.

## 3. Aggregate with the existing joint quadratic partner penalty

Use the notation of quadratic_partner_penalty.md. Remove the principal root; complete irreducible factors have their usual multiplicity, with one possible incomplete copy containing that root. Let C be the number of jointly matched special quadratic pairs, M the remaining special quadratic root mass, and W their exact total positive deficit. Write H_other for nonprincipal mixed-sign roots of degree>=4 factors plus the remaining roots of an incomplete mixed cubic factor, if any. Let H_in and H_out count roots of COMPLETE mixed-sign cubics inside and outside (3), respectively. Let eps<=1 count the possible incomplete mixed quadratic root. All counts include multiplicity. The one-sign norm product is P/h, as before. Define E=sum (lambda^2-d)^2, T=sum lambda(lambda^2-d), R=sqrt(N E), D=-2T-E over the nonprincipal list.

For H_other and eps use D_f<=Q_f; for H_in use (2) and D_f<=Q_f-(m-1)^2/3 per cubic; for H_out use the bound 21m per cubic (7m per root). The total Q on the first two charged groups is at most d times their root count plus R. The one-sign norm contribution is at most 6R-4d log(P/h), the matched quadratics contribute at most -(4d-6)C, remaining ordinary quadratics contribute <=0, and remaining special quadratics contribute W. Therefore for m>=20,

    d(H_other+eps)+(d-(m-1)^2/9) H_in + 7m H_out + W
      >= D + 4d log(P/h) - 7R + (4d-6)C.             (4)

Any odd degree r>=5 in H_other can additionally be charged the penalty (1) per COMPLETE mixed-sign factor copy. Incomplete mixed factors are not subject to the odd-trace argument; the complete copies are.

This is stronger than the old joint factor bound for m>=20: the cubic inner coefficient is strictly less than d, the outer coefficient 7m<d. The exact norm product and C,M,W are unchanged. The shift -(A+I) gives a second version with the same special quadratic grouping and the same cubic trace windows, but the one-sign versus mixed-sign class can change when a root lies in [-1,0]. We do NOT assume the cubic counts or the norm products for the two shifts are identical.

## 4. Consequences for actual Ramsey-band graphs

Use the previously established uniform estimates for simple C4-free G, min degree d=m^2, N=(d+j)^2+floor((d+j)/2)+eta with j fixed and eta=0,1:
    E/(Nd)=beta-2alpha+O(1/d), T/(Nd)=rho-1+O(1/d),
where beta=(N-1-d(d-1))/d, alpha is average degree surplus, rho=tr(A^3)/(Nd). Briefly, A^2-dI=J+diag(g-d-1)-L; max g=d+O_j(1), max leave degree=O_j(d). Compress off the Perron direction; the rank-one J compression has Frobenius norm O_j(1), because the normalized all-ones vector has nonprincipal projection O_j(1/d). The remaining squared Frobenius norm is sum leave degrees+O_j(d^2), and the degree ledger gives Nd(beta-2alpha)+O_j(d^2). The T formula follows from lambda0=d+O_j(1). Also R/(Nd)=O_j(d^(-1/2)), h<=O_j(d), and P>=1. W<=(d+1/2)M. The principal incomplete quadratic count eps is negligible.

Hence (4) implies the uniform asymptotic inequality

    (H_other+M+(8/9) H_in)/N
      >= 2(1-rho)-beta+2alpha+4C/N+4log(P)/N-O_j(d^(-1/2)).   (5)

It makes NO regularity assumption. The mass H_out has disappeared at leading order. All higher odd-degree penalties from (1) can be retained separately. At the nearest bands for triangle-free regular witnesses, the RHS is 1/2+4C/N+4log(P)/N-o(1). Thus if H_other+M=o(N), at least (9/16-o(1))N roots must be in the four inner-trace cubics. In particular a spectrum with only o(N) roots in higher-degree factors, special quadratics and inner-trace cubics is impossible when the triangle-edge fraction stays bounded below 1/4. This is a restriction on actual graphs under specified spectral hypotheses, not a universal forbidden-order theorem.

The disjoint factor packing gives H_other+H_in+H_out+M+4C<=N-1. Combining with (5) also yields
    8 C/N + H_in/(9N) + H_out/N
       <= beta-1+2rho-2alpha-4log(P)/N+O_j(d^(-1/2)).
In particular at triangle-free regular nearest bands the right side tends to 1/2 (or less with the norm term). This strengthens the earlier C/N<=1/16 packing cap in the presence of cubic factors.

Finite regular corollary: for m>=100, d=m^2, either nearest band and tau<=Nd/10, the exact prior estimates D>=0.297Nd and R<=0.0138Nd, W<=(d+1/2)M, h=1 imply
    H_other+M+(1-(m-1)^2/(9d)) H_in+(7/m)H_out
      >= N/5+(4-6/d) C.
Indeed the loss M/2<=N/2 costs <=0.00005Nd and 0.297-7*0.0138-0.00005>0.2. In the special case H_other=M=0, C=0, H_out<=N-H_in, the bound gives H_in>= (0.2-0.07)/(1-0.07) N = 13N/93 (using the weaker inner coefficient <=1). In particular spectra whose mixed factors are all outer-window cubics are excluded for both nearest bands under the finite triangle-density condition.

## 5. Controls and limits

Exact audit: complete odd factors from 94 genuine small C4-free graph controls and their reflected spectra, with reference m=1,2,3,20, integer Newton sums and rational sign-isolation. The large synthetic symmetric integer matrices with entries near m are not adjacency graphs. For example M=[[0,100,1],[100,-1,-1],[1,-1,99]] has irreducible mixed cubic x^3-98x^2-10101x+990199 and D_f=20196>2100, so the inner-window theorem is not a vacuous positivity prohibition on all cubics. No actual large Ramsey-band witness is claimed. No complete external novelty claim, no root solution, and no prize submission. The odd-degree argument applies more broadly than cubic, but the window classification above specifically uses r=3.

## 6. The cubic trace loss is asymptotically sharp for abstract integral factors

For m=9s^2, s>=3, define the monic integer cubic
    f_m(X)=X^3+(1-m)X^2+(-m^2-2m/3)X+m^3-m^2/3+2m/9-1.
Let a=m-1/3, b=-m-1/3, t=1/(3s)=1/sqrt(m). Then
    f_m(X)=(X-a)^2(X-b) - (X-a)/3 - 25/27.
In particular f_m(a)=-25/27<0, and
    f_m(a +/- t)=2 +/- t^3 -/+ t/3 -25/27>0
because 2-t^3-t/3-25/27>0 for t<=1/9. There are two real positive roots in (a-t,a) and (a,a+t), so the third root is real and, by the exact sum m-1, lies in (b-2t,b+2t). None of these intervals contains an integer since 2t<=2/9<1/3. The rational root theorem proves irreducibility over Q. This yields a complete mixed-sign irreducible cubic family of inner trace m-1.

Newton sums give exactly
    Q=3m^2-2m/3+1,
    V=m^2/3+32m/9+2,
    D_f=8m^2/3-38m/9-1.
Thus V/d ->1/3 and D_f/(3d)->8/9. In the abstract class of monic integer real-rooted cubics, the leading coefficient in (2) cannot be increased, and the 8/9 inner-root charge in (5) cannot be decreased. Additional graph structure is essential for improvement. The family is not claimed to be the adjacency polynomial of any graph; it only establishes sharpness for the scalar algebraic obstruction. The exact audit checks 101 members, sign brackets, irreducibility and Newton sums.
