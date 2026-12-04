# Joint cyclic-triangle and directed-cut bound

## Scope

This note combines the all-open dominant-source and mixed-transitive
four-set constraints in the same local tournament. It assumes no regularity
of that tournament. All earlier-defect contamination terms are retained
exactly. The resulting counting, convexity, and limiting arguments are
ordinary mathematics pending Lean formalization; neither literature novelty
nor a solution of Erdős86 is claimed.

## 1. Count the two types together

Use the completed root tournament T on A and the notation from
`SOURCE_FOUR_SET_EXTENSION.md`. For a root-open source i, let

    U=N_T^+(i),  u=|U|,  C=root-closed directions,  c=|C|.

Its local tournament on U union C is R_i. For an initially lossless
neighborhood it is supplied by the third-layer edges. In the presence of
earlier defects, define it by the actual successful two-step order whenever
both relevant first edges are present and one order succeeds; complete all
remaining pairs arbitrarily. Square-freeness prevents contradictory forced
orientations.

The local four-cube classifications give two facts:

* An all-open four-set with dominant source i is lossless exactly when its
  lower triple in U is cyclic in R_i.
* A mixed four-set whose three open root vertices have source i is lossless
  exactly when its lower triple, with two vertices in U and one in C, is
  cyclic in R_i.

For the second fact, if j->k in the local tournament on U, cyclicity with
z in C is the pattern j->k->z->j. This is exactly the strong transitive
mixed-table condition; it includes the required orientation of the
source-triple tag, beyond merely requiring different two-color labels.

Let R=R_i[U]. For each z in C, partition U into

    X_z={j:z->j},  Y_z={j:j->z}.

Then cyclic triples with lower vertices j,k,z are exactly the arcs of R
directed from X_z to Y_z. Hence the number of forced bad four-sets counted
at source i is

    N_i = binom(u,3)+c*binom(u,2)
            - Cyc(R) - sum_{z in C} Cut_R(X_z,Y_z),       (1)

where Cyc counts directed triangles and Cut counts directed arcs across
the indicated cut. Root four-sets with a dominant source have a unique
source, as do mixed four-sets whose open triple is transitive. Thus these
counts are disjoint across sources. Root four-sets of other types are
simply not used by this inequality.

## 2. Exact cycle/cut identities and a joint upper bound

For a tournament R on u vertices set

    e_v=outdegree_R(v)-(u-1)/2.

The standard transitive-triple count gives the exact identity

    Cyc(R)=u(u^2-1)/24-(1/2)sum_v e_v^2.                 (2)

For any cut X union Y=U with |X|=a,|Y|=b, and k arcs X->Y,

    sum_{v in X}e_v = k-ab/2,
    sum_{v in Y}e_v = -(k-ab/2).

If a,b>0, Cauchy-Schwarz on the two parts gives

    sum_v e_v^2 >= u(k-ab/2)^2/(ab).                     (3)

The empty-part case has k=0 and is handled directly. Since each of the c
cuts in (1) is at most a maximum directed cut of R, it is enough to bound
Cyc(R)+c*k for one maximizing cut. Put p=ab. Equations (2),(3) give

    Cyc(R)+c*k
      <= u(u^2-1)/24+c*k-u(k-p/2)^2/(2p).                (4)

Maximize the displayed quadratic over 0<=k<=p, and then use p<=u^2/4.

* If c>=u/2, its unconstrained optimum lies at or beyond k=p. The bound
  is u(u^2-1)/24+(c-u/8)p, maximized by p=u^2/4.
* If c<=u/2, its optimum is k=p(1/2+c/u). The bound is
  u(u^2-1)/24+(c/2+c^2/(2u))*p, again maximized by p=u^2/4.

No balanced-degree assumption has been used: degree imbalance is included
by the exact identity (2), and then charged through (3).

Subtract the resulting bound from the total number of candidate four-sets
in (1). Define

    h(u,c) = 5u^3/32+c*u^2/4                    if u<=2c,
             u^3/8+3c*u^2/8-c^2*u/8            if u>=2c,

and

    L(u,c)=h(u,c)-u^2/2-c*u/2+3u/8.

Both branches agree at u=2c, as do their first derivatives. We have proved

    N_i >= L(u_i,c),  and hence N_i>=max(0,L(u_i,c)).      (5)

The formulas are interpreted as zero at u=0, without dividing by p or u.

At c=u, the leading lower bound is13u^3/32. The separate all-open and mixed
bounds gave3u^3/8. The joint bound improves that leading coefficient by a
factor13/12. This is an extremal tradeoff: a local tournament with many
cyclic triples cannot simultaneously have all its directed cuts extremal.

## 3. Sum over arbitrary root degree sequences

The root outdegrees u_i sum to d(d-1)/2. Let mu=(d-1)/2.

For integer c>=2, L is convex on u>=0. Its second derivatives are

    15u/16+c/2-1       on u<=2c,
    3u/4+3c/4-1        on u>=2c,

both nonnegative in their stated regions. The first derivatives match at
the boundary. Therefore max(0,L) is convex as well.

For c=1, on 0<=u<=2 we have

    L(u,1)=u(u-2)(5u+2)/32<=0.

For u>=2, L(u,1)=u(u-2)(u+1)/8 is nonnegative and convex, with right
derivative3/4 at2. Thus max(0,L) is again convex, being zero on[0,2].

Jensen applied to (5) gives, for c>=1 and d>=1,

    sum_i N_i >= d*max(0,L(mu,c)) >= d*L(mu,c).           (6)

For c=0 and m>=4, d=m>=4. The all-open balanced-degree bound from the
source-four-set note gives

    J(d)>=d*mu*(mu-1)*(mu-3)/8=d*L(mu,0),

so (6) holds in this case too. The case d=0 is interpreted as the trivial
zero lower bound and never requires evaluating h at negative u.

This treatment includes every root degree sequence. There is no regular
root or regular local tournament hypothesis and no omitted degree-variance
term.

## 4. Retain every earlier-defect charge

Construct the completed tournaments described in Section1 and mark the
bad four-sets counted by (1). The same contamination analysis as before
applies. A mixed or all-open marked four-set is discarded if it contains a
root or singleton defect that makes its completed local pattern unreliable.
The exact multiplicities are

    root AA:        binom(d-2,2)+c(d-2),
    root AC:        binom(d-1,2),
    singleton AAA:  (d-3)+c=m-3,
    singleton AAC:  d-2.

All other initial defect types contaminate none of the counted four-sets.
Every undiscarded bad four-set charges one distinct second-layer defect
incidence of path weight1; different four-sets reconstruct from different
incidences. Therefore for d>=3,

    D2open+D2mixed
      +[binom(d-2,2)+c(d-2)]b0AA
      +binom(d-1,2)b0AC
      +(m-3)b1AAA+(d-2)b1AAC
        >= d*L((d-1)/2,c).                              (7)

For d<3, there are no relevant source-marked four-sets and the same coarse
inequality used below follows from nonnegativity; for m>=4 the finite
right side in (7) is nonpositive or zero there.

As already proved in the source-four-set note, the two root coefficients
are at most m^2/2 and both singleton coefficients at most m. Thus the
normalized loss cost is unchanged:

    b_t/2+b_(t+1)+b_(t+2).

## 5. A uniform finite error of11/(64m)

Define the leading scalar function

    G(q) = q^3(16-11q)/256                         if0<=q<=4/5,
           (-9q^4+14q^3-4q^2)/64                  if4/5<=q<=1.

Then for d>=1, q=d/m, c=m-d,

    d*h(d/2,c)=m^4 G(q).

The leading h is globally convex in u: its second derivatives are
15u/16+c/2 and3u/4+3c/4, and both first derivatives agree at2c. Put
u0=d/2 and mu=u0-1/2. Convexity gives

    h(u0,c)-h(mu,c) <= h_u'(u0,c)/2.

Dropping only favorable lower-order terms in L, we therefore have

    d*L(mu,c)
      >= m^4G(q)-[d*h_u'(d/2,c)/2+d^3/8+c*d^2/4].       (8)

The bracket divided by m^3 is

    R1(q)=q^2(96-49q)/256                 if q<=4/5,
    R2(q)=(-21q^3+36q^2-4q)/64            if q>=4/5.

R1 is increasing on[0,4/5], since its derivative is q(192-147q)/256.
At4/5 it equals71/500<11/64. For the other branch,

    11-(-21q^3+36q^2-4q)
       =(1-q)(11+15q-21q^2)>=0,

because the second factor is at least11-6q>=5. Thus (8) implies the
uniform finite estimate

    d*L((d-1)/2,c)/m^4 >= G(q)-11/(64m).                 (9)

The d=0 case is trivial with G(0)=0. No degree-ratio asymptotic assumption
is needed. The same finite error as in the previous source-only extension
is retained.

## 6. Explicit scalar lower bound

Write x=q-2/3 and let

    lambda=8849/960336.

On the low branch G1(q)=q^3(16-11q)/256, there is the exact identity

    G1(q)+x^2/3-lambda
      =(247/768)(x+112/2223)^2
         +x^2(1-3x)(11x+17)/768.                        (10)

It is nonnegative for0<=q<=1, so certainly for the low branch. For the
high branch G2,

    G2(q)-9/625
      =(5q-4)[49+(1-q)(1125q^2+275q+95)]/40000.           (11)

This is nonnegative on[4/5,1], and9/625>lambda. Therefore, on the entire
unit interval,

    G(q)+(q-2/3)^2/3 >= lambda.                         (12)

Both identities were independently expanded as exact rational polynomials.

## 7. Recurrence and uniform suffix handling

Use the unnormalized prefix averages, b_t,V_t,F_t, and exact one-step
recurrence from `MIXED_SCALAR_RECURRENCE.md`. Summing (7), normalizing, and
using (9),(12) gives

    b_t/2+b_(t+1)+b_(t+2)+V_t/3
      >= [lambda-11/(64m)]p_t.

The same loss-coefficient comparison and positive-error estimates then give

    F_(t+3) <= (8/27)F_t
               -[(2/3)lambda-109/(288(m-3))]p_t.

The subtracted coefficient is nonnegative for m>=65, its exact threshold
being2286951/35396, approximately64.61044. Using p_t>=3F_t/4 yields

    F_(t+3) <= [560239/1920672+109/(384(m-3))]F_t
                      whenever m>=65.                  (13)

Fix any N>=65 and set

    kappa_N=560239/1920672+109/[384(N-3)].

It lies in(0,8/27). The fixed-cutoff iteration and monotone final-suffix
argument already proved in the mixed-only note apply without modification:

    M(n)/n! <=4*kappa_N^floor((n-N)/3)   for n>=N.

Hence this ordinary derivation gives the research bound

    limsup_n [M(n)/n! ]^(1/n)
      <=(560239/1920672)^(1/3)
      =approximately0.6631931690958273.                 (14)

This strengthens the preceding local counting constants. It remains an
ordinary mathematical result until the general graph counting and
asymptotic bridges are formalized and checked. It is not a claimed proof
of the target density conjecture.
