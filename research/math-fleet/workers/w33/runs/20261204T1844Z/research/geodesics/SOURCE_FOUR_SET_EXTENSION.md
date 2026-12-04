# All-open four-sets with a dominant root source

## Scope

This extends the mixed-four-set argument by counting all-open root four-sets
whose root tournament has a dominant source. The three lower root vertices
may themselves be transitive or cyclic. This distinction matters: counting
only fully transitive root four-tournaments misses the second type.

The argument here is ordinary mathematics, with finite Boolean checks to be
audited separately. It does not claim a Lean formalization of the counting
or limiting argument, literature novelty, or a solution of Erdős86.

## 1. Local classification

Use the definitions of eligible two-step defects and initial losslessness
from `MIXED_FOUR_SET_LOSS.md`. The root tournament on its open set A is T.
For each i in A, its open root outneighborhood U_i=N_T^+(i) supports the
local tournament R_i: for j,k in U_i, put j->k in R_i precisely when the
third-layer edge {i,j}->{i,j,k} is retained. Initial singleton losslessness
and square-freeness make this a complete tournament.

Consider a root four-set {i,j,k,l} contained in A, with i dominating j,k,l
in T. Then this four-set has no second-layer defect if and only if
R_i restricted to {j,k,l} is cyclic. In that case the terminal edge from
{j,k,l} is absent, while all three terminal edges from triples containing i
are present.

### Lower root triple transitive

Relabel j->k, j->l, k->l. The complete root four-tournament is transitive.
Its first three layers are exactly those of the transitive mixed-four-cube
table, with l playing the root-closed role in that table: the extra root
edge toward l here has no continuation inside this four-set, so it changes
none of the relevant pair or triple edges. The table forces the three tags
on R_i to form a directed cycle and the terminal bits to be0 from {j,k,l}
and1 from the other triples.

### Lower root triple cyclic

Relabel j->k->l->j. Initial losslessness forces all three third-layer edges
from {j,k},{k,l},{j,l} into {j,k,l} to be1. Also their edges adding i are
all1, since i beats each possible predecessor in the root tournament.

Let t_i be the terminal edge from {j,k,l}, and t_j,t_k,t_l the terminal
edges from the other triples. Zero loss at the three pair vertices not
containing i gives

    t_i+t_j=t_i+t_k=t_i+t_l=1.

If t_i=1, the other three terminal bits are zero. The tournament R_i has
an arc, so at least one eligible pair above a vertex {i,j} has both routes
fail, a contradiction. Therefore t_i=0 and t_j=t_k=t_l=1.

At each pair vertex {i,j}, zero loss now says that a positive outdegree
inside R_i[{j,k,l}] must equal1. A three-vertex tournament with no vertex
of outdegree2 is cyclic. Conversely a cyclic R_i and the stated terminal
bits satisfy all six rank-two constraints, independently of the lower root
cycle orientation.

In either case, a transitive triple of R_i forces a second-layer defect in
the corresponding all-open root four-set.

## 2. Exact counting and charging

Write u_i=outdegree_T(i). Let T_min(s) be the minimum number of transitive
triples in a tournament on s vertices, proved in `THREE_LAYER_LEMMA.md`:

    T_min(2r)   = r(r-1)^2,
    T_min(2r+1) = (2r+1)r(r-1)/2.

Every root four-set with a dominant source has a unique such source. Thus
the forced bad all-open four-sets counted by different i are distinct, and
their number is at least

    sum_i T_min(u_i).

T_min has a convex piecewise-linear extension and sum_i u_i=d(d-1)/2.
Define

    J(2r+1) = (2r+1) T_min(r),
    J(2r)   = r[T_min(r)+T_min(r-1)]  (r>=1),
    J(0)=0.

Discrete convexity gives sum_i T_min(u_i)>=J(d).

For a graph with earlier defects, complete the partial root tournament and
each partial R_i arbitrarily. A root AA defect contaminates at most
binom(d-2,2) all-open four-sets. A singleton AAA defect contaminates at most
d-3. All other initial defect types are irrelevant. Removing contaminated
sets leaves the local classification valid. Each remaining bad set charges
a rank-two defect incidence with root path weight1, and its four-set is
uniquely reconstructed from that incidence. Therefore, for d>=3,

    D2open + binom(d-2,2)b0AA + (d-3)b1AAA >= J(d).         (1)

For d<3 the right-hand side and the counted four-sets are zero.

## 3. Add the mixed mechanism without increasing the coarse cost

Mixed and all-open defect incidences are disjoint. Add (1) to the finite
mixed inequality. With c=m-d this gives

    D2open+D2mixed
      + [binom(d-2,2)+c(d-2)] b0AA
      + binom(d-1,2) b0AC
      + (m-3)b1AAA + (d-2)b1AAC
        >= J(d)+cH(d).                                  (2)

The combined root-AA coefficient is

    (d-2)(2m-d-3)/2 <= m^2/2,

because m^2-(d-2)(2m-d-3)=(m-d)^2+4m+d-6>=0 for m>=4,d>=3.
The AC coefficient is also at most m^2/2. Both singleton coefficients are
at most m. Consequently the coarse normalized left side is exactly the
same as in the mixed-only recurrence:

    b_t/2+b_(t+1)+b_(t+2).

Only its lower bound improves. This does not double the earlier-defect cost:
the coefficients are combined by type before applying their common bounds.

## 4. Uniform finite polynomial lower bound

The exact values of J give the following convenient uniform estimate:

    J(d) >= d^4/64-11d^3/64.                             (3)

Here is a derivation keeping track of small d. For d>=4 set mu=(d-1)/2.
In the balanced degree sequence defining J, the sum of centered cubes is
zero and the degree variance W is nonnegative. Since

    T_min(s) >= s(s-1)(s-3)/8,

we obtain

    J(d) >= d*mu*(mu-1)*(mu-3)/8 + (3mu/8-1/2)W
          >= d(d-1)(d-3)(d-7)/64.

The coefficient of W is nonnegative for d>=4. Expansion of the final
polynomial gives d^4-11d^3+31d^2-21d, and the last two terms are
nonnegative for integer d>=1. For d=0,1,2,3, the right side of (3) is
nonpositive, so nonnegativity of J establishes (3) directly.

Combine (3) with H(d)>=d(d-1)(d-5)/16. At a prefix with m remaining
directions and q=d/m, put

    g(q)=q^3(4-3q)/64.

Then

    [J(d)+(m-d)H(d)]/m^4
      >= g(q)-q^2(24-13q)/(64m)
      >= g(q)-11/(64m).                                 (4)

The omitted term from H is nonnegative. The final scalar bound holds for
0<=q<=1; for example,

    11-q^2(24-13q)=(1-q)(11+11q-13q^2)>=0,

and the second factor is at least11-2q>=9.

## 5. Scalar identity and resulting recurrence

Retain all definitions and the exact recurrence from
`MIXED_SCALAR_RECURRENCE.md`. Equation (2), summed over retained prefixes
and normalized exactly as in that note, gives

    b_t/2+b_(t+1)+b_(t+2) >= <g(q)>_t-11p_t/(64m).         (5)

For x=q-2/3 there is the exact identity

    g(q)+x^2/3-55/6372
      = (59/192)(x+8/177)^2
          + x^2(1-3x)(3x+5)/192.                        (6)

For -2/3<=x<=1/3 both terms are nonnegative. Hence (5) becomes

    b_t/2+b_(t+1)+b_(t+2)+V_t/3
      >= [55/6372-11/(64m)]p_t.                         (7)

The loss-coefficient comparison from the mixed-only derivation is unchanged:

    (4/9)L_t+(2/3)L_(t+1)+L_(t+2)
      >= (2/3)[b_t/2+b_(t+1)+b_(t+2)+V_t/3].

The positive one-step recurrence errors are still at most
19p_t/[72(m-3)]. Combining these estimates gives, for m>=4,

    F_(t+3) <= (8/27)F_t
                 - [55/9558-109/(288(m-3))]p_t.           (8)

The subtracted coefficient is nonnegative for m>=69, since its exact
threshold is m>=60519/880, approximately68.7716. Using p_t>=3F_t/4 gives

    F_(t+3) <= [3721/12744+109/(384(m-3))]F_t
                    whenever m>=69.                    (9)

All degree deviations are still included in V_t; no bounded-rounding or
regular-root hypothesis enters this recurrence.

## 6. Uniform iteration

For a fixed integer cutoff N>=69 put

    kappa_N = 3721/12744+109/[384(N-3)].

This lies strictly between0 and8/27. The same fixed-cutoff iteration and
monotone treatment of the final suffix as in the mixed-only note gives

    M(n)/n! <= 4*kappa_N^floor((n-N)/3)  for n>=N.

Thus the ordinary derivation gives the stronger research bound

    limsup_n [M(n)/n! ]^(1/n)
      <= (3721/12744)^(1/3)
      = approximately0.6634140054427007.                  (10)

The exact scalar identity (6), rational constant3721/12744, and the
threshold60519/880 were expanded independently with SymPy. Numerical
approximations are not used in the proof. The finite classification,
charging, and asymptotic bridges still require Lean formalization before
any upstream proof-completion claim.

## 7. Further compatibility available in the same local tournament

There is a stronger tradeoff available, not used in (10). Let U=U_i have
size u, and let the local tournament on U union C be R. For z in C, label
j in U by whether j->z. A mixed transitive root triple with source i is
lossless precisely when its lower triple {j,k,z} is cyclic in R. Therefore
the total relevant number of good lower triples is

    cyclic_triangles(R[U])
       + sum_{z in C} directed_cut_R[U](zero_labels(z),one_labels(z)).

The all-open and mixed estimates above bound these two summands separately.
Their extremizers generally conflict. An exact identity exposing that
conflict is as follows. Write

    e_j=outdegree_R[U](j)-(u-1)/2,
    a_j=# {z in C:j->z},
    b_z=# {j in U:z->j},
    delta_j=outdegree_R(j)-(u+c-1)/2.

The mixed cyclic count G satisfies

    G = (1/2)sum_z b_z(u-b_z)-sum_j a_j e_j,
      = c*u^2/8 -(1/2)sum_z(b_z-u/2)^2
          + u(u^2-1)/12 -2*cyclic_triangles(R[U])
          -sum_j delta_j e_j.

This follows from the cut imbalance identity and
sum_j e_j^2=u(u^2-1)/12-2*cyclic_triangles(R[U]). It is exact. In particular,
if the full local degrees are balanced (delta_j=0), it quantifies the
additional loss beyond separate cycle/cut bounds. For arbitrary degrees,
the final bilinear term can be paired with second-layer degree variance.
No resulting stronger unrestricted scalar recurrence is claimed in this
section.
