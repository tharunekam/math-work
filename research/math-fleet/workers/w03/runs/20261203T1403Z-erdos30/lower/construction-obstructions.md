# Two precise restrictions on prime-gap-free Sidon constructions

Prepared 2026-12-03 14:14 UTC for the claimed full target `Erdos30.erdos_30`.

## Outcome and scope

The requested lower half is, for every positive epsilon, an all-N construction with at least sqrt(N) - O_epsilon(N^epsilon) marks. Neither argument below proves that lower bound, disproves it, or implies any claim about actual prime gaps. They give complete elementary restrictions on two concrete proposed ways of avoiding the prime-gap input: tensoring existing constructions and cropping a larger perfect difference set. These arguments were not present in the supplied agent brief. No claim of novelty in the literature is made.

The mathematics below was independently checked by the `prize_scout` agent on 2026-12-03. No Lean compilation or official checker execution has been performed.

## 1. Dense tagged tensor constructions need a large tag group

Let G, K, H be abelian groups, with H finite of order r. Let A be a set of a distinct elements of G and B a set of b distinct elements of K. Let E be a subset of A x B and assign one tag tau(x,y) in H to each occupied cell. Suppose

    C = {(x,y,tau(x,y)) : (x,y) in E}

is a Sidon set in G x K x H. Write m = |E|. If a,b are positive, then

    m^2 / b - m <= r a(a-1),
    m^2 / a - m <= r b(b-1).

The sets A and B need not themselves be Sidon for these necessary inequalities.

### Proof

Fix two distinct rows x,x'. If y and y' are distinct common occupied columns and

    tau(x,y) - tau(x',y) = tau(x,y') - tau(x',y'),

the two distinct ordered pairs of C have the same nonzero difference

    (x-x', 0, tau(x,y)-tau(x',y)).

This contradicts the Sidon property. Therefore the tag differences over the common occupied columns are injective into H. Every pair of distinct rows has at most r common columns.

If d_y is the number of occupied cells in column y, double-counting gives

    sum_y d_y(d_y-1) <= r a(a-1).

Cauchy-Schwarz gives sum_y d_y^2 >= m^2/b. Combining proves the first inequality. Interchanging rows and columns proves the second.

### Consequences

If r=1, an untagged subset C of A x B is necessarily a rectangle-free bipartite graph. Its cardinality satisfies

    m <= (b + sqrt(b^2 + 4ba(a-1)))/2,

and the transposed bound. In particular, when a=b=t,

    m <= (t/2)(1+sqrt(4t-3)) = t^(3/2) + O(t).

Thus a product of t-by-t existing constructions cannot retain t^2-o(t^2) marks merely by deleting offending cells.

More generally, if 0<=eta<=1, m >= (1-eta)ab, and a>1, the first inequality implies

    r >= ((1-eta)^2 ab - (1-eta)b)/(a-1).

There is a symmetric inequality with a and b exchanged. As min(a,b) tends to infinity and eta tends to zero,

    r >= (1-o(1)) max(a,b).

For the full grid, with a,b>=2, the exact conclusion is r>=max(a,b).

For completeness, the substitution of the lower bound on m is valid even when eta is close to one. Put u=(1-eta)ab. If u<=b, the proposed lower bound on r is nonpositive and is automatic. If u>b, the function z^2/b-z is increasing for z>=u, so m>=u implies m^2/b-m>=u^2/b-u. Dividing the incidence inequality by a(a-1) gives the displayed formula.

If A and B are themselves modular Sidon sets, their ambient group orders are at least a(a-1)+1 and b(b-1)+1. A full tagged tensor then has ab marks in a product group of order at least

    [a(a-1)+1][b(b-1)+1] max(a,b).

Its density relative to the square root of this ambient order is at most (1+o(1))/sqrt(max(a,b)), tending to zero when the factors grow. The same conclusion holds for m=(1-o(1))ab: the near-full incidence bound still forces r>=(1-o(1))max(a,b), while m<=ab. An explicit finite version is useful: if a,b>=4 and m>=(3/4)ab, then r>=max(a,b)/2 and, writing Q for the product ambient order,

    m/sqrt(Q) <= 4 sqrt(2)/(3 sqrt(max(a,b))).

Indeed, ((3/4)^2 a-3/4)/(a-1)>=1/2 for a>=4, and a(a-1)+1>=(3/4)a^2, with the analogous bounds for b. A standard mixed-radix encoding that consumes this product ambient inherits the loss. This last observation does not exclude a new, nonseparable encoding that compresses the particular tagged set much more efficiently.

### Exact characterization in the untagged case

If A and B are Sidon, an untagged subset C of A x B is Sidon if and only if its occupied cells contain no full 2-by-2 rectangle. A nontrivial equality of two sums forces the coordinate pairs to agree separately, by the two Sidon hypotheses. Different ways of matching the coordinates produce precisely the four corners of such a rectangle. Conversely, the opposite corners of a rectangle have the same sum.

For integer tags restricted to an interval of R+1 integer values, the tag difference takes at most 2R+1 values. The same argument applies with r replaced by 2R+1. A full a-by-b grid therefore requires R >= (max(a,b)-1)/2.

## 2. Uniform cropping bound for every affine copy of a perfect difference set

Let q>=2 and v=q^2+q+1. Let D be a (v,q+1,1) cyclic perfect difference set: each nonzero residue occurs exactly once as an ordered difference of two distinct elements of D. Let I be any cyclic interval of L sites, 0<=L<=v. Define H_M=sum_{j=1}^M 1/j and E_q=sqrt(q) H_{(v-1)/2}. Then

    | |D intersect I| - (q+1)L/v | <= E_q.

The bound holds with the same constant for every translate and every unit dilation of D. In particular, it applies to every affine copy of a Singer perfect difference set, not just its displayed placement.

### Proof

Use the unnormalized Fourier transform on Z/vZ. For any nontrivial character chi,

    |sum_{d in D} chi(d)|^2
      = (q+1) + sum_{g != 0} chi(g)
      = q.

The nonconstant Fourier coefficients of D therefore all have magnitude sqrt(q). Fourier inversion bounds the discrepancy by

    (sqrt(q)/v) sum_{t=1}^{v-1} |Ihat(t)|.

The geometric-series formula gives

    |Ihat(t)| <= 1 / |sin(pi t/v)|.

The number v is odd. Pair t with v-t and use sin(pi t/v)>=2t/v for 1<=t< v/2. Consequently

    sum_{t=1}^{v-1} |Ihat(t)|
      <= 2 sum_{t=1}^{(v-1)/2} v/(2t)
      = v H_{(v-1)/2}.

This proves the claim. Translation changes only the phases of the Fourier coefficients; a unit dilation permutes them.

### Quantitative implication near a desired square

Put x=sqrt(L) and Delta=q-x. Assume 0<=Delta<=q/2. The exact difference between the desired cardinality x and the mean crop size is

    x - (q+1)L/v
      = (q-Delta)[(q+1)Delta+1]/v
      >= Delta/3.

Therefore every such crop has at most

    sqrt(L) - Delta/3 + E_q

marks. Additional deletions only reduce this number. If Delta>=6E_q, every crop has at most sqrt(L)-Delta/6 marks. More generally, achieving at least sqrt(L)-L^epsilon within this family requires

    Delta <= 3(E_q + L^epsilon).

Since E_q <= sqrt(q)[1+log((v-1)/2)], unit dilation, translation, interval selection, and deletion cannot eliminate the first-order order-gap loss when q-sqrt(L) is much larger than sqrt(q) log q. If Delta=o(q), the exact mean loss is (1+o(1))Delta, so the loss is asymptotically the gap itself outside the discrepancy scale.

This is a conditional restriction on a construction family. It does not assert that polynomially large prime-power gaps occur. It also does not cover moving retained marks by different amounts, a different non-affine embedding, or a different modular Sidon construction lacking the perfect-difference-set hypothesis.

## What remains genuinely unresolved

The tensor obstruction points to the need for nonseparable coordinates, rather than a nearly full product repaired with small labels. The crop obstruction leaves nonuniform compression or alteration of the retained marks as a possible direction. I found no construction proving that such an alteration preserves every difference while reducing the diameter to k^2+k^(1+o(1)). Establishing that existence would be substantive new progress; treating it as a harmless rounding step would leave the central gap unproved.

The recent primary survey is consistent with this assessment: Imre Z. Ruzsa, *Sidon sets from Erdos and Turan to yesterday*, Journal of the London Mathematical Society 114 (2026), e70702, https://doi.org/10.1112/jlms.70702. It discusses the dependence of interval lower bounds on modular constructions and nearby prime powers. The supplied brief already records the current all-N Singer-plus-prime-gap route and its limitations; no unchanged finite ruler checks or old dyadic-gluing arguments were repeated here.
