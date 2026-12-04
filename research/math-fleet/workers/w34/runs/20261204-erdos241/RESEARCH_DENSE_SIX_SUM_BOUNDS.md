# Four positive and two negative summands

Worker w34, Erdos 241. This is a written finite and limiting consequence of the B3 property, including the interval R4 bound already checked in W34R4Interval. The coefficient-one asymptotic for the maximum B3 set remains open.

## The finite pair identity

Let A be a finite set of m distinct real labels with span H, such that equal sums of three members with repetitions have equal multisets. Fix t. A proper block is a pair (P,Q) of disjoint subsets with |P|=4, |Q|=2 and sum P - sum Q=t. Let F be the number of blocks. Every block contributes exactly 4!*2!=48 ordered representations. Two distinct blocks share at most two coordinates with the same sign. Indeed, equal signed sums give an equality of two six-term sums formed from P,Q' and P',Q. Cancel three shared occurrences, leaving equal three-term multisets by B3. Restore the cancellations. Multiplicities and disjointness on each side then force P=P' and Q=Q'.

For distinct a,b in A let n_ab count the blocks with both a,b positive. The two other positive coordinates in each such block give a set U_ab of 2n_ab distinct labels. The two negative coordinates give another set V_ab of 2n_ab distinct labels. Distinctness across blocks follows respectively from the pure +++ and mixed ++- intersection bounds. Both sets lie in A minus {a,b}. Write M+ and M- for their respective complements there. These two complements each have cardinal d_ab=m-2-2n_ab, and
     
    n_ab (a+b-t) = sum(M+) - sum(M-).

This follows by summing the block relation and subtracting the two covered sums from the same total. In particular n_ab |a+b-t| <= d_ab H. For m>=3 and H>0, write r_ab=|a+b-t|/H. Then

    d_ab/(m-2) >= r_ab/(2+r_ab).

Each block uses six unordered positive pairs, four pure +++ triples and twelve ++- triples. The pure and mixed universes have binom(m,3) and 3 binom(m,3) elements, respectively. The missing fraction in either universe equals the pair average

    D = average_(a!=b) d_ab/(m-2) = 1 - 24F/[m(m-1)(m-2)].

Consequently the pair inequality controls a proportion of the actual unused slots. If A lies in [1,N], H can be replaced by N throughout these lower bounds.

## Ordered counts, repeated coordinates and signed reflection

For integer A write E42(t) for the ordered count a+b+c+d-u-v=t. Uniformly in t the tuples with a repeated coordinate number at most 78m^2. Each of eight positive-negative matches allows a free common label and a free remaining negative label, followed by at most six orderings of the unique remaining positive triple. Equal negatives likewise cost at most 6m^2. For any of six equal-positive pairs write the equation a+a+b+c-u-v=t. Over m^2 choices of (a,b), the signed fiber u+v-c=2a+b-t has size at most 2 outside A and at most 2m-1 on A. At most m pairs hit A, as (a,b) -> 2a+b is injective by B3 with repetitions. This gives at most 4m^2 per equal-positive pair. The union bound proves the claim.

A shorter route to the full count uses the already formally checked R4 interval theorem. Write R4(d) for the ordered count c+d'-u-v=d. Exactly

    E42(t) = sum_(a,b in A) R4(t-a-b).

At most 6m ordered pairs have t-a-b in A-A. Indeed, adjoining a representative c-u of a difference gives a+b+c-u=t or the same formula with c,u exchanged. Each u allows at most six ordered positive triples. At most two pairs have zero residual, by B2. Their contribution is at most 4m^2 using R4(0)=2m^2-m. Every other nonzero difference contributes R4(d)=4m-4. For residuals outside A-A the theorem W34R4Interval supplies (2H+|d|)R4(d)<=4mH with all coordinate repetitions retained. If A lies in [1,N] and N>0 this proves

    E42(t) <= 4m sum_(a,b in A) 1/(2+|t-a-b|/N) + 28m^2.

Write S=A+A-A, J={2a-b:a,b in A}, and g for the ordered signed-triple count. The B3 identity g=2 1_S-1_J+(2m-2)1_A and |J|=m^2 imply

    4 |S intersect (t-S)| - 4m^2 <= E42(t)
      <= 4 |S intersect (t-S)| + 16m^2.

Indeed E42(t)=sum_x g(x)g(t-x). For the lower estimate put B=2 1_S-1_J>=0 and drop all nonnegative terms with 1_A; the two cross terms involving J cost at most 4m^2. For the upper estimate B<=2 1_S, the two terms with one 1_A cost at most 4(2m-2)m, and the term with two 1_A costs at most 2(2m-2)^2 by B2. The empty set is immediate.

## A limiting coefficient strictly below 1.81 when lambda >= 2

Assume N_j -> infinity, m_j^3/N_j -> lambda>0, and the empirical probabilities on A_j/N_j converge weakly to mu. Its convolution mu*mu has an L2 density q with I=integral q^2 <= 2/lambda by the scalar B3 bound. For any subsequential finite limit t_j/N_j -> s, weak convergence of pair measures and the finite bound imply

    limsup E42(t_j)/m_j^3 <= 2(1-delta_s),
    delta_s = integral [|x-s|/(2+|x-s|)] q(x) dx.

There is no lost factor for unordered positive pairs: their empirical pair-sum law has the same limit, since the diagonal has mass 1/m. For shifts outside the entire six-term support [-2N,4N] the count is zero; hence compact subsequence extraction gives bounds uniform in all integer shifts.

For every L>0 and r>=0, r/(2+r)>=min(r,L)/(2+L). Cauchy-Schwarz and integral (L-|x-s|)_+^2 dx=2L^3/3 show

    delta_s >= [L-sqrt(2 I L^3/3)]/(2+L).

Taking L=2/(3I) gives delta_s>=1/(9I+3)>=lambda/(18+3lambda). A stronger elementary estimate at lambda>=2 uses the exact truncated kernel: with a=1/4 and w(r)=r/(2+r),

    delta_s >= a - sqrt(I) * [2 integral_0^(2/3) (a-w(r))^2 dr]^(1/2)
            = 1/4 - sqrt(I [7/4 - 6 log(4/3)]).

Here I<=1. The last expression is at least 0.0953792857... and is strictly greater than 19/200. For a rational certificate, log(4/3)>2(1/7+1/(3*7^3)+1/(5*7^5)) from the positive atanh series; substituting gives 7/4-6log(4/3)<(31/200)^2. Hence

    limsup sup_t E42(t)/m_j^3 <= 3/2 + 2 sqrt(7/4-6 log(4/3)) < 181/100 < 11/6.

The full density-dependent bound replaces the square root term by sqrt((2/lambda)[7/4-6log(4/3)]), or uses the maximum of the available lower bounds on delta_s. This concerns unbalanced four-against-two sums in a positive-density interval sequence.

## The same coefficient for three positive and three negative summands

For each nonzero integer t the checked identity W34Energy.energy6_eq_sum_pairs gives E6(t)=sum_(a,b in A) R4(t+b-a). There are at most R4(t)<=4m ordered exceptional pairs with t+b-a in A-A: adjoining a selected difference representative gives an ordered quadruple with difference t. For t!=0 at most one such pair has t+b-a=0, by uniqueness of nonzero ordered differences in a B2 set. The total exceptional contribution is therefore at most 2m^2 + 4m * 4m = 18m^2. For every nonzero t this gives

    E6(t) <= 4m sum_(a,b in A) 1/(2+|t+b-a|/N) + 18m^2.

The limiting pair-difference law mu*mu-tilde has an L2 density with the same squared norm I as the pair-sum law by Plancherel. The entire preceding kernel calculation therefore applies to E6(t_j) for every sequence of nonzero lattice shifts, including t_j/N_j -> 0. Its leading coefficient is likewise strictly below 1.81 at lambda>=2. Combined with the signed autocorrelation lower bound 4|S intersect (S+t)|<=E6(t)+4m^2, this gives a uniform positive normalized loss under nonzero translations on these dense sequences.

## An implication for the original interval

Put t=N+1, write beta_j=|[1,N] minus S_j|/N, and let delta_1 be the pair-sum integral at s=1. Reflecting the core around its midpoint gives |S intersect (t-S)| >= N(1-2 beta_j). Thus

    liminf beta_j >= max(0, [1-(lambda/2)(1-delta_1)]/2).

For example lambda=2 gives liminf beta_j >= 0.04768... from the explicit kernel alone. At lambda=2/c_* the lower bound using the displayed universal kernel estimates gives zero.

Suppose now beta_j -> 0. There is a more precise conditional flag statement. Use ordered distinct base pairs (a,b), scale labels by N, and divide each missing list M+ or M- by m-2. Pass to weak limits of the resulting measures on [0,1]^3. Both are dominated by mu^3. Disintegrate over base labels (x,y) relative to mu^2; their conditional measures nu_+,nu_- are dominated by mu and have the same mass v=v(x,y). Write s=x+y. The exact finite first-moment identity passes to

    integral z (dnu_+ - dnu_-) = (s-1)(1-v)/2.

For s>1, nu_+ is supported on z>=2-s and nu_- on z<=s-1. For s<1, nu_+ is supported on z<=1-s and nu_- on z>=s. To justify these support assertions, an absent proper mixed flag (a,b,c) with a+b-c in the core would give a proper block whenever its reflected value t-(a+b-c) has a compatible signed representation. Values missing from the core cost O(beta_j N) flags because each signed value of a distinct-label mixed flag has a unique unordered representation by B3. All incompatible completions give one of the repeated-coordinate exceptional tuples already bounded by O(m^2), with boundedly many flag projections. For a pure flag (a,b,k) use the target a+b+k-t in the core and uniqueness of the unordered positive triple; the exceptional and missing counts are the same orders. Dividing by m^3 makes these losses vanish. Testing compact subsets of the open forbidden regions before taking limits yields the asserted closed supports, without pointwise claims for individual finite pairs.

In particular for r=|s-1|<1/2 and mu^2-almost every base pair,

    r/(2+r) <= v <= r/(2-3r),
    v <= min(mu([0,r]),mu([1-r,1])).

The upper bound uses the separation of the two endpoint ranges, hence |integral z(dnu_+-dnu_-)| >= v(1-2r). This pins v to r/2+O(r^2) near centered pair sums and imposes endpoint mass conditions. These conditional implications are compatible with positive endpoint mass concentrations.

## Relation with the four-term envelope

For the same interval sequence, the checked R4 estimate away from A-A directly gives lambda c4(z)<=4/(2+|z|), where c4 is the density of mu*mu*mu-tilde*mu-tilde. Exceptional differences contribute total O(m^3) by R4(0)=2m^2-m and R4(d)=4m-4 for nonzero d in A-A. This vanishes after division by m^4. Test nonnegative continuous functions and use the Riemann sums over lattice shifts. Since I<infinity, c4 is continuous by Fourier inversion of |mu-hat|^4, so the inequality holds at every z. At scalar saturation c4(0)=2/lambda it yields liminf_(z->0) [c4(0)-c4(z)]/|z| >= 1/lambda. In particular integral |xi| |mu-hat(xi)|^4 dxi diverges, since finiteness would give a differentiable even c4 with derivative zero. No differentiability at the cusp is assumed.
