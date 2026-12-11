# Square-subfield saturation and equality rigidity for odd polarity surgery

Generation 42, existing W9061569/W103 forbidden-order support. Retains the classical affine polarity graph and the repair theorem in ODD-FIELD-POLARITY-SURGERY.md, as well as the spectral bound in PARTIAL-DEGREE-SURGERY.md. No unrestricted forbidden-order assertion.

## Sharp discrete family

Let Q=s², s an odd prime power, F=F_Q and E=F_s. Suppose w in E satisfies w²-w+1=0. Let U be an additive subgroup of E invariant under multiplication by w, with size u. For example if s=p^m and p=3 or p=1 mod 6, w is in F_p and u=p^d for any 0<=d<=m. Choose v outside E and put H=E+vU. Then for every positive even k<=K=(s+1)(s-u), all orders
    (k+1)Q-su <= N <= (k+1)Q
are attainable by simple k-regular C4-free graphs. At k=K>0 this deletion bound is optimal in the precise surgery of ODD-FIELD-POLARITY-SURGERY.md.

Proof: H is an additive subgroup of size h=su and is w-invariant. Every nonzero element of E is a square in F, and -1 is square. Let chi be the quadratic character extended by chi(0)=0. Partition F* into E* and the disjoint sets (v+a)E* indexed by a in E. Multiplicativity and sum of chi over F*=0 imply sum_{a in E} chi(v+a)=-1. The intersection of H with E* has s-1 points. Each other line (v+a)E* meets H in (v+a)(U minus {0}), because v and 1 are an E-basis. Therefore sum_{x in H} chi(x) = (s-1)+(u-1)(-1)=s-u. Choose nonsquare alpha, so H'=alpha H has character sum -(s-u).

For the whole difference set H', there are exactly (h-1-(s-u))/2 nonzero squares, each giving exactly two bad labels via -b². Since H' is stable under multiplication by w², the bad-label set is stable under multiplication by w. Consequently every entire good w-cycle can be perfectly paired along successive powers of w (cycles have length 2 in characteristic 3, otherwise 6). The number of available labels is exactly
    Q-1-(h-1-s+u)=Q-h+s-u=(s+1)(s-u).
For any even k<=K choose k/2 pairs. Every symmetric subset D of H' has D+D contained in H', so those pairs work simultaneously for every such D. H' is closed under negation, has odd size h, and admits symmetric subsets of every size 0..h via the zero singleton and nonzero two-element pairs. Apply the established polarity repair theorem. At k=K>0 the previous spectral bound r<=s+(Q-1-k)s/(s+1) gives exactly h=su; hence optimal in that construction. The u=1 square-subfield construction is the earlier full-degree case; the new part is u>1. When w is not in E the u=1 case still follows separately from the earlier no-bad-label theorem; this argument does not claim other u in that situation.

Example Q=2401, s=49, u=7, k=2100: h=343, giving 344 consecutive orders [5044158,5044501]. The unrefined L=0 coset capacity for h=343 is 2058, whereas the character imbalance permits 2100. This example is verified at the field and matching level, not by constructing the full multi-million-vertex graph.

## Equality rigidity at partial degree

Suppose Q=s², and a symmetric nonempty deletion set D in the specified surgery attains equality in the previous spectral bound at positive degree k<Q-1:
    r=|D|=s+(Q-1-k)s/(s+1).
Then D is an additive subgroup of F, r=s u where u is a positive power of the characteristic p (u>1), and k=(s+1)(s-u). This necessity is independent of the subfield-line construction above.

Write B for the number of nonzero squares in D-D and A for the matrix A_xy=chi(x-y). The correlation identity A²=QI-J and the indicator-vector argument in PARTIAL-DEGREE-SURGERY.md give
    -s(r-r²/Q) <= sum_{x,y in D} chi(x-y) <= 2Br-r(r-1)
    2B<=Q-1-k.
At equality of the final bound every intermediate inequality is equality. In particular 2B=Q-1-k and every square difference appearing in D-D occurs exactly r times among ordered pairs in D: the upper bound on the character sum is the sum of those individual representation bounds. Thus every such difference a is a period, D+a=D. Let P={a:D+a=D}, an additive subgroup. Nonzero square differences lie in P, hence |P|>=B+1. D is a union of P-cosets; conversely every element of P lies in D-D since D is nonempty. If D contains more than one P-coset, a difference between two distinct cosets is a whole coset b+P outside P, and every element in that coset must be nonsquare.

The equality formula and gcd(s,s+1)=1 imply s divides r, write r=su with integer u>1. Then 2B=(s+1)(u-1). If u>=3, |P|>=B+1>=s+2. If u=2, |P|>s/2 and |P| is a p-power dividing r=2s; since p is odd, |P|<=s, and any smaller p-power is <=s/p<=s/3. Thus |P|=s. In either case |P|>=s.

No coset outside P can be entirely nonsquare if |P|>=s. Indeed put h=|P| and T(y)=sum_{a in P}chi(y+a). The elementary quadratic character correlation sum_y chi(y+a)chi(y+b) equals Q-1 for a=b, and -1 otherwise (ratio substitution). Expanding gives sum_y T(y)^2=h(Q-h). Since T is constant on cosets, sum over cosets T²=Q-h. A coset entirely nonsquare would contribute h²>=Q>Q-h, contradiction. Thus D is a single P-coset. Because D=-D and p is odd, if D=b+P then 2b in P implies b in P. Therefore D=P. Its size is a p-power, and since s=p^m divides r, u is a p-power as claimed. At full degree u=1 this argument does not force D to be an additive subgroup; the older full-degree sharpness remains valid.

This equality classification restricts the attainable equality cases of the spectral estimate for the stated surgery only. It is not a classification of all regular C4-free graphs, nor a solution of H2.

## Exact regression

The committed square-subfield-saturation_audit.mjs was executed as its exact function body in the connector runtime. It builds ten explicit quadratic extensions, checks 24 invariant subspace profiles, 48 scalar capacities, 196944 labels and 34936 w-orbits, including 14 positive-degree spectral equality cases. 23 concrete repaired graphs, 36935 vertex degrees and 554025 common-neighbor wedges passed. Extension-field construction uses a nonsquare quadratic polynomial over the base, with explicit irreducible base polynomial x³-x-1 in characteristic 3, and nonsquare quadratic bases. A field for which the root is not in the subfield is included as a guard; unstable profiles are skipped. General proof above is mathematical, independent of the finite tests. Full Lean graph assembly and independent owner review remain required.
