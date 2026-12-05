# At least 31 positive-weight short directions

**Conditional theorem.** In the regular elementary-abelian translation model (v,k,m)=(2187,3,27) on F_3^7, at least 31 projective short directions belong to more than one vector host. This is an exact mathematical/finite certificate, not the unrestricted MO 460505 existence theorem and not a Lean-kernel result. It uses the established CAP-SECTIONS hypotheses (112 shorts forming a cap, 109 hosts of vector dimension three, four shorts per host, and each nonshort in exactly one host). It does not require the previous hyperplane weight upper bound 75, any Bose embedding, symmetry class, or reserved construction interval.

## Degrees and incidence

Write d(s)=1+3w(s) for the number of hosts through short direction s. The nonnegative integer weights sum to 108. Every short has 3d(s)=3+9w(s) distinct hosted short partners because two hosts cannot share two independent directions. Thus w<=12.

Let T be the positive-weight support, n=|T|, p the number of hosted pairs both in T, q the number both outside T, and M=C(n,2)-p the missing positive pairs. Each zero-weight point has one host. The difference of the degree sums gives
p-q=318+3n and M+q=C(n,2)-318-3n.
This excludes n<=28. For n=29, q=0 or 1. If q=0 there are 83 three-positive hosts and 26 four-positive hosts, and all positive pairs except one are hosted. If q=1 there are one two-positive host, 81 three-positive hosts, 27 four-positive hosts, and all positive pairs are hosted. At a positive point write r_j for its incident hosts having j positives, h for its positive partners and d=1+3w. Then sum r_j=d, h=sum(j-1)r_j. In the first case r3+r4=d, 2r3+3r4=27 or 28 imply 3<=w<=4. In the second r2 in {0,1}, r2+r3+r4=d, r2+2r3+3r4=28 imply the same. Thus exactly 21 weights equal four and eight equal three.

For each hyperplane E the established identity is W(E)=24+3A(E) where A(E) counts contained hosts. Let a,b count the weight-four and weight-three points of E. Then a is divisible by 3 and 4a+3b>=24. Any at most three distinct shorts are independent; hence the hyperplane moments for i+j<=3 equal C(21,i)C(8,j)(3^(7-i-j)-1)/2. The polynomial
F=-2160+513b+620a-36C(b,2)-123ab-120C(a,2)+6a C(b,2)+15 C(a,2)b+12 C(a,3)
is nonnegative on every admissible pair, even without an upper hyperplane weight bound. Its sum by these moments is -11736. Both exact replays check this polynomial. Thus n>=30.

## Exact histogram restriction at n=30

Assume n=30, so M+q=27. For positive s set m_s=29-h(s), its missing positive partners. For w<=2, m_s>=26-9w. Let l count these low points, L=sum_low(26-9w). Each missing pair contributes at most once to the low-point degree sum except for pairs with both ends low, so M>=ceil(L/2) and M>=L-C(l,2).

For w>=5, 2d-h=2r1+r2-r4>=6w-27. Let g count these high points, G=sum_high(6w-27). If R_j counts hosts with j positives, q=6R0+3R1+R2. Summing 2r1+r2 over high points gives at most 2R1+2R2<=2q, and also at most 2R1+R2+C(g,2)<=q+C(g,2), because each two-positive host with two high points uses a different high pair. Hence q>=ceil(G/2) and q>=G-C(g,2). Necessarily L+G<=54 and
max(ceil(L/2),L-C(l,2))+max(ceil(G/2),G-C(g,2))<=27.

All 30-entry positive integer lists in [1,12] summing to 108 with L+G<=54 give 588 multiplicity histograms. The stronger inequality excludes 461, leaving 127. The Python replay enumerates nondecreasing partitions; the independent JS replay directly enumerates multiplicities.

## Host composition certificates

Group shorts by weight including the zero class of size 82. Let sizes s_i, weights w_i. For a host composition c, sum c_i=4 and 0<=c_i<=s_i. Let y_c>=0 count hosts of this composition. Necessary equalities and inequalities are
sum_c c_i y_c=s_i(1+3w_i);
sum_c P_ij(c)y_c<=P_ij(s), where P_ii(t)=C(t_i,2), P_ij(t)=t_i*t_j for i<j.
The latter holds by uniqueness of a hosted short pair.

For 122 of the 127 histograms there is an exact signed integer linear combination of these equalities and nonnegative integer combination of the inequalities with every weighted column nonnegative and weighted RHS negative. In matrix notation 0<=lambda^T A y<=lambda^T b<0. The two replays check 6992 host columns and disjoint histogram coverage. Five patterns remain (listed as counts of weights 2,3,4,5,6):
(0,12,18,0,0), (0,13,16,1,0), (0,14,14,2,0), (0,14,15,0,1), (1,10,19,0,0).

## Coupling fourth hyperplane moments to missing pairs

Write S and W for the positive class sizes and weights. Let X_x>=0 count hyperplanes with count vector x, where 0<=x<=S, 24<=W dot x<=108, W dot x=0 mod 3. For every multiindex alpha of total degree <=3,
sum_x X_x product C(x_i,alpha_i)=product C(S_i,alpha_i)(3^(7-|alpha|)-1)/2.

Four distinct shorts have rank 3 or 4. A PG(2,3) cap has at most four points: normalize three independent points to the axes and a fourth to (1,1,1). Any additional point has all coordinates nonzero and two equal after normalization, making it collinear with the fourth and an axis. For a composition alpha of four positives, write Q_alpha for the number of coplanar quadrangles, B_alpha=product C(S_i,alpha_i), Y_alpha=y_(0,alpha). Rank-4 sets are in 13 hyperplanes, rank-3 sets in 40. Thus
F_alpha := sum_x X_x product C(x_i,alpha_i) =13B_alpha+27Q_alpha, and Q_alpha>=Y_alpha.

Every coplanar quadrangle not itself the four shorts of a host has at least three missing pairs: each of its three opposite-pair matchings consists of two secants meeting at a nonshort. If both pairs were hosted, uniqueness at that nonshort forces the hosts to coincide, which contains the quadrangle and its whole rank-three plane, a contradiction. Thus at least one pair in each matching is missing.

For a fixed missing pair of type (i,j), any two distinct quadrangles through it have disjoint other two points: the pair and a third short span a unique plane, with at most four shorts. For beta=alpha-e_i-e_j with no negative entries, the number through the pair is at most L_alpha,ij=min_{k:beta_k>0} floor((S_k-delta_ki-delta_kj)/beta_k); use zero if beta has a negative entry. The class-type missing count D_ij=P_ij(S)-sum_c P_ij(c_positive)y_c. Therefore
3(Q_alpha-Y_alpha)<=sum_ij L_alpha,ij D_ij.
The total version is 3(Q-sum Y_alpha)<=14M, because the remaining 28 positives can supply at most 14 disjoint pairs through any fixed missing pair.

Substitute 27Q_alpha=F_alpha-13B_alpha. The joint system has all preceding host equations and pair inequalities, all degree<=3 moments, and the following rows:
* -F_alpha+27Y_alpha<=-13B_alpha.
* 3F_alpha+27 sum_ij L_alpha,ij sum_c P_ij(c_positive)y_c-81Y_alpha<=39B_alpha+27 sum_ij L_alpha,ij P_ij(S).
* 3 sum_x X_x C(sum x,4)+27 sum_c(14C(4-c_0,2)-3[c_0=0])y_c<=39C(30,4)+27*14C(30,2).

For each of the five remaining patterns the certificate bundle gives exact signed integer multipliers on the equalities and nonnegative integer multipliers on the upper rows. The negative weighted RHS values are respectively -5273574, -1485772, -57709, -11138, -6207322. Both independently written verifiers regenerate every column and check that all weighted columns are nonnegative. The discovery used SciPy/HiGHS only to find separators; verification uses no optimizer, and no floating-point arithmetic. Hence all 588 support-30 histograms are excluded. Together with n<=29 this proves n>=31. No unrestricted root solution is claimed.

## Exact replay and publication

The two JSON certificate files are byte-for-byte bundled in CERTIFICATE-BUNDLE.json.gz.b64. Unpack from this directory:

    python -c "import gzip,base64,json,pathlib; d=json.loads(gzip.decompress(base64.b64decode(pathlib.Path('CERTIFICATE-BUNDLE.json.gz.b64').read_text()))); [pathlib.Path(k).write_bytes(base64.b64decode(v)) for k,v in d.items()]"

Then run python verify-support31.py and node verify-support31.mjs. Both exact local runs exited zero; the Python partitions and JS multiplicity enumerations independently establish 588, 461 analytic exclusions, 122 host exclusions, 5 joint exclusions, no remaining histograms. The five joint hyperplane/host column counts are 79/15, 150/25, 205/31, 160/25, 134/25.

SHA256:
- bundle d466c0b7041ef9f7597697a26a54bd95768f131a4b1a526c45e921a5c2d83954
- host JSON f31cf383392d8ebb1b26fd2270312bbc20b6fa8a95913948170dfeda6929c4af
- joint JSON ed29dcb8c51f7c0d7f2addb1c89fc0a40520bc7730fc19590969ed582433036c
- Python 7d4b5f1219723b5b5a3e969059033a6db4ddd942c702234dda7836814adddf4b
- JS 2a4ffdd0dc418758330060d9d9802160501b2cacc2b818d0b75b202e41e7939a

The remote bundle and both source blob hashes were read back and match locally executed bytes. The result is independent of the currently reserved constructive branches. Neither their frontier nor W124's work is changed.
