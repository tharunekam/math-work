# Within-class fourth moment: strict improvement to 51/250

Continuation of involution_pair_hinge.md. The new obstruction uses an exact actual-graph fourth moment of the high-degree induced subgraph. It rules out saturation of the preceding universal 1/5 clipped energy bound and gives the explicit stronger coefficient 51/250=0.204. All notation and hypotheses from the earlier notes remain in force. The full Ramsey root remains open.

## Within-class fourth moment

Use P=P_H, U=sign(A) and R=UPU. Let p_N=|H|/N -> p. For each v in H write deg_H(v) for its induced degree. The adjacency A_H=PAP is padded by zero rows and columns. C4-freeness of the original graph gives the exact identity
  tr(A_H^4)=2 sum_{v in H} deg_H(v)^2-sum_{v in H} deg_H(v).
This follows by summing squares of its codegrees: diagonal contributions are deg_H(v)^2 and off-diagonal codegrees are binary, with sum equal to sum_v deg_H(v)(deg_H(v)-1).

Centered mixing gives sum_{v in H}(deg_H(v)-p_N*d)^2=O_j(Nd). Thus tr(A_H^4)/(Nd^2)->2p^3. Let M=(A_H-(d/N)J_H)/sqrt(d). Its operator norm is bounded by the previous centered adjacency norm bound. In A_H/sqrt(d)=M+V, the rank-one V=(sqrt(d)/N)J_H has its sole possible nonzero eigenvalue p_N sqrt(d). Each mixed term in the expansion of the fourth trace has a rank-one factor and at most three copies of V, so its trace is O_j(d^(3/2)); after division by N this tends to zero. The pure V term has normalized trace tending to p^4. Consequently tr(M^4)/N -> 2p^3-p^4.

From involution_covariance.md, ||U-A/sqrt(d)||_F=o(sqrt(N)); the rank-one centering difference has Frobenius norm at most sqrt(d), also o(sqrt(N)). Hence ||PUP-M||_F=o(sqrt(N)). Both matrices have bounded operator norm. A telescoping expansion of fourth powers followed by Hilbert-Schmidt Cauchy-Schwarz transfers the normalized trace limit from M to PUP. The finite squared singular values s_i^2 of PUP restricted to ran(P) are exactly the eigenvalues of PRP there. Therefore
  sum_i s_i^4 / N -> p^3(2-p).
The previous second moment remains sum_i s_i^2/N -> p^2.

## Quartic pointwise hinge bound

For 0<=s<=1 the following is exact:
  5s^2/4-125s^4/512-(3s/2-1/2)
    =(5s-4)^2(16-8s-5s^2)/512 >=0.
The quartic majorant itself is nonnegative. Thus max(0,3s/2-1/2) <= 5s^2/4-125s^4/512. This is a different majorant from 9s^2/8 and is stronger on appropriate moment profiles. Combining with the exact pair projection hinge gives
  t <= gamma(1-2p)+3b+gamma(5p^2/4-125p^3(2-p)/512).
This holds for every gamma>0, arbitrary p and mean surplus, including p>1/2. No factor assumption.

## Explicit optimization at gamma=1

As in the preceding notes, put x=lim(alpha-j), tau=3/2-2x, E=tau-t, and if x>=0 then p>=x, b<=p(1/2-x), x<=1/2. If x<0, E>=1/2. Define C=1/2-2x, a=1/2+3x, c=9/8, h=1/2+x, k=a/(2c)=2/9+4x/3>=x.
The preceding theorem gives E>=1/5+15(x-2/5)^2/8, E>=C+a*p-c*p^2 and E>=C+h*p. The new hinge gives E>=C+a*p-c*p^2+g(p), where
  g(p)=p^2(125*p*(2-p)/512-1/8).
For x<=1/3, the old square bound gives E>=1/5+1/120>51/250. If x>=1/3 and p>=k, the old linear bound is at least the old quadratic at its peak k, because h*k-(a*k-c*k^2)=k*(1/4-x/2)>=0. The peak exceeds the quadratic at x by c(k-x)^2>=1/18. This also beats 51/250.

It remains x>=1/3, x<=p<=k. The old quadratic is increasing on [x,k], and g(p)>=g(x): p^2 increases, p*(2-p) increases on [0,1], and the factor 125*x*(2-x)/512-1/8 is nonnegative for x>=1/3. Consequently
  E>=1/2-3x/2+7x^2/4+125*x^3*(2-x)/512.
Subtract 51/250 and set y=x-2/5, |y|<=1/10. The exact difference is
  -125*y^4/512+25*y^3/256+269*y^2/128+23*y/320+1/1000
  >= 2*y^2+23*y/320+1/1000 >0.
The last inequality follows by completing the square, since the constant after completing the square is 1/1000-2*(23/1280)^2>0.

Therefore liminf E_1>=51/250 at every fixed Ramsey offset, for regular and irregular graphs. In fact the proof has strict uniform slack, but we record the simpler rational constant. The nearest-band exceptional count satisfies liminf r_1/d>= (51/250)/(9/4)=34/375. Compared with 7/50 this is a 45.7% improvement in energy; the stronger 1/5 hinge bound is improved by 2%. The independent 1<=gamma<=2 hinge threshold from the preceding note remains valid. No claim of root proof, end-to-end Lean verification, or novelty relative to all literature. The five new Lean lemmas certify finite scalar steps; the actual graph fourth moment and asymptotic transfer are mathematical.
