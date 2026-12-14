# Near-optimal clipped energy: degree and exceptional-energy localization

Continuation of tilted_projection_hinge.md, retaining the actual graph hypotheses and all previous centering, projection and induced-fourth-moment results. Preserve W103 attribution; no root proof or external novelty claim.

## New theorem

For any growing sequence of C4-free graphs with minimum degree >=d at N=(d+j)^2+floor((d+j)/2)+eta, fixed j and eta, the stronger universal conclusion is
  liminf E_1 >= 2591/12500 = 0.20728.
This improves 207/1000. It implies r_1/d >= (2591/12500)/(2j+3/2)^2 asymptotically, in particular 2591/28125 at j=0.

More importantly, suppose along a subsequence the limiting E_1 <= 26/125 = 0.208. Then with notation x=lim(mean degree surplus-j), p=lim fraction of vertices of degree >=d+j+1, F=((dI-A^2)(I-E))^2/d, T=min(F,I), P=P_H, U=sign(A), R=UPU and K=P+R, the following necessary conditions hold:
  19/50 <= x <= 421/1000;
  0 <= p-x <= 1/625.
At most 1/625+o(1) of vertices have degree outside {d+j,d+j+1}. Moreover
  limsup tr(P(F-T))/N <= 81/312500.
Thus at most 81/64775 (<0.0013) of all excess energy is on the higher-degree class in this near-optimal regime.

Let s_i be singular values of PUP on ran(P), and let W be the orthogonal projection onto the eigenspaces of K with eigenvalues strictly less than 18/25. Then
  limsup (1/N) sum_i dist(s_i,{0,2/3,1})^2 <= 108/21875,
  limsup ||T-W||_F^2/N <= 27/1250,
  limsup tr(T-T^2)/N <= 27/1250.
In particular, at most 72/625+o(1) of all nonprincipal adjacency eigenvalues have their f_mu=(d-mu^2)^2/d in [1/4,3/4]. These are necessary properties for actual graphs in the stated energy regime. They do not exclude all arbitrary spectra or assert existence.

## Exact nonnegative slack ledger

Retain c=25/18 and Q(s)=11s^2/8-3s^4/8; define
  delta(s)=Q(s)-(c*s-c+1)_+ >=0,
  S_N=sum_i delta(s_i)/N,
  V_N=[tr((I-cK)_+)-tr((I-cK)T)]/N >=0.
The nonnegativity of V_N follows by diagonalizing K and using 0<=T<=I. It is important that T need not commute with K. The exact projection decomposition gives
  tr(T)/N = 2c tr(PT)/N +1-2p_N + (11/8)sum s_i^2/N
               -(3/8)sum s_i^4/N -S_N-V_N.
All normalized quantities are bounded; pass to convergent subsequences. Actual induced-subgraph second and fourth moments give limits p^2 and p^3(2-p). The earlier graph degree cap gives b=lim tr(PT)/N <= b_F=lim tr(PF)/N <= p(1/2-x) for x>=0. Put B=p(1/2-x)-b >=0. With C=1/2-2x and H(p)=(11/18+25x/9)p-11p^2/8+3p^3(2-p)/8 the exact limiting identity is
  E_1=C+H(p)+(25/9)B+S+V.

For x<0 the trivial bound is E_1>=1/2. For x>=0 use x<=p<=1, x<=1/2. If p>=x+1/4 the previous low-class trace bound yields E_1>=1/4. In the other range x<=p<=x+1/4, the preceding derivative monotonicity gives H'(p)>=H'(x+1/4), which equals
  47/1152+(25/9-61/32)x+x^2(9/8-3x/2)>=47/1152.
The earlier quartic expansion, retaining its square-completion remainder, gives
  C+H(x)>=2591/12500+(9/5)(x-2/5-1/1350)^2.
Indeed the exact extra constant after square completion beyond 2591/12500 is 2/253125>0. Together these prove the universal new coefficient.

In the near-optimal regime, subtract 2591/12500 from the upper bound 26/125 to get the error budget D=9/12500. The preceding identities imply
  (9/5)(x-2/5-1/1350)^2+(47/1152)(p-x)+(25/9)B+S+V <= D.
The square bound gives |x-2/5-1/1350|<=1/50, so 19/50<=x<=421/1000. Initially p-x<=2592/146875<9/500, so p<=11/25. On all r in [x,p] the sharper local derivative is
  H'(r)>=11/18+25x/9-11r/4 >=137/300>9/20
because the cubic derivative contribution is nonnegative. Thus the coefficient 47/1152 in the ledger can be replaced by 9/20. This gives p-x<=D/(9/20)=1/625.

As in the earlier graph proof, x>=0 implies the proportion with surplus u>=j+2 tends to zero. For the limiting degree distribution, p-x is exactly the mean integer deficit j-u on the lower class u<=j, hence bounds the proportion with u<j. This proves the two-degree concentration. And tr(P(F-T))/N -> b_F-b <= B <= 9D/25=81/312500. Since tr(F-T)/N=E_1>=2591/12500, the ratio is at most 81/64775.

## Contact and matrix stability

For s<=7/25, delta(s)=Q(s)>=s^2. For 7/25<=s<=5/6,
  delta(s)=(1-s)(3s+7)(s-2/3)^2/8 >= (7/48)(s-2/3)^2.
For 5/6<=s<=1, (s-2/3)^2 >= (1-s)/6, so delta(s)>=(7/48)(1-s)^2. In all ranges delta(s)>=(7/48)dist(s,{0,2/3,1})^2. Summing gives the claimed 48S/7 <=108/21875.

Diagonalize K with eigenvalues k_i. Let w_i=1_{k_i<18/25} be diagonal entries of W, t_i those of T in this basis, and e_i=1-t_i if w_i=1, t_i otherwise. Then e_i in [0,1] and
  NV_N=sum_i |1-c*k_i| e_i,
  ||T-W||_F^2 <= sum_i e_i,
  tr(T-T^2) <= sum_i e_i.
For the second inequality use tr(T^2)<=tr(T); for the third subtract ||T-W||_F^2 from sum_i e_i. Modes with |1-c*k_i|>=1/8 contribute at most 8NV_N. All other modes have k_i between 63/100 and 81/100 and are necessarily lower-branch two-projection eigenvalues k_i=1-s_i with 19/100<s_i<37/100. There is one such branch per singular value. For these singular values delta(s_i)>=1/30: if s_i<=7/25 then delta>=s_i^2>=361/10000>1/30; otherwise use the factorization and lower bound (1-s_i)>=63/100, |s_i-2/3|>=89/300 and 3s_i+7>=7. Hence there are at most 30NS_N of these modes and their total e_i contribution is at most 30NS_N. We obtain both matrix bounds by
  (8V_N+30S_N) -> 8V+30S <=30D=27/1250.
The principal zero mode contributes nothing to tr(T-T^2). Each f_mu in [1/4,3/4] contributes at least 3/16, so their normalized count is <= (16/3)(27/1250)=72/625.

These are actual-graph stability consequences of the previous graph transfer plus finite exact algebra, not a universal forbidden-order contradiction. The eight TiltedStability.lean declarations certify scalar inequalities; matrix and asymptotic arguments remain mathematical. No canonical submission is warranted.
