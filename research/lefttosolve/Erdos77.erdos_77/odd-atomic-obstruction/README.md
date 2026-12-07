# The exact atomic-event criterion at the odd binary profile order

For odd k≥5 let K=k(k−1)/2. Put n=13 for k=5. For odd k≥7 put h=k−2, u=(k−5)/2 and n=(3k−5)(2^u+1)+1. This is the order required for the mixed-fiber upper bound on rank k−3 to force a contradiction by a Ramsey lower bound. On the complete graph of order n, independently color every edge red with the same probability p in (0,1). Take one all-red event and one all-blue event for every k-set, joining opposite events exactly when the underlying k-sets overlap in two or more vertices. Their per-color degree is

    D = C(n,k) − C(n−k,k) − k C(n−k,k−1) ≥ K C(n−k,k−2).

The lower bound counts intersections of exactly two vertices. These are the ordinary lopsided local lemma inequalities for mutually inconsistent atomic events (Erdős–Spencer). The 1977 Ramsey lower bound using the ordinary local lemma is due to Spencer. The argument below examines feasibility of the inequalities at these orders. It places no upper bound on the actual Ramsey numbers.

## Symmetrizing arbitrary individual charges

Give each red or blue event a charge in (0,1). The event inequalities have the form P(R)≤x_R∏_{B∼R}(1−y_B) and P(B)≤y_B∏_{R∼B}(1−x_R). Multiply all red inequalities and take the geometric mean over red events. Each blue charge occurs exactly D times and the two classes have equal sizes. By AM–GM, replacing the two geometric means by their arithmetic means gives

    p^K ≤ x(1−y)^D,       (1−p)^K ≤ y(1−x)^D,

where x and y are the respective mean charges. The same reasoning on the blue inequalities supplies the second inequality. Conversely the two constant charges realize these inequalities event by event.

## Optimization over all uniform edge biases

For K≥2 and D>1 integers, some p and two charges are feasible precisely when

    2^(−K) ≤ D^D/(D+1)^(D+1).

Write a=1/K and b=D/K. For fixed x,y in (0,1) the two closed upper bounds on p and 1−p have a common feasible p exactly when

    F(x,y) = x^a(1−y)^b + y^a(1−x)^b ≥ 1.

On the square boundary F≤1. If a feasible interior point exists, either F has maximum >1 attained inside, or the feasible point itself is an interior maximum of value 1. We show every interior local maximum is symmetric. At an interior critical point, multiply the two first-derivative equations to get (1−x)(1−y)=D²xy. Interchanging x,y if needed, we can parametrize its location by t≥0, with x/(1−x)=exp(t)/D and y/(1−y)=exp(−t)/D. Set L=log((1−y)/(1−x)). Then L(0)=0, L′=x+y, L″=(x−y)(1−x−y)>0 for t>0. Indeed the product of the two odds is less than one. It follows that L(t)/t is strictly increasing on t>0.

Along this curve let A=x^a(1−y)^b and B=y^a(1−x)^b. The derivative divided by a is A[(1−x)+Dy]−B[(1−y)+Dx]. The ratio of the latter bracket to the former is exp(t), and A/B=exp(2at+(b−a)L). Thus at t>0 the derivative has the same sign as (b−a)L(t)/t−(1−2a), which strictly increases. A stationary point there is a strict minimum on this curve. Consequently an interior maximum has t=0 and x=y=1/(D+1). Substitution proves necessity, and p=1/2 with these charges proves sufficiency, including equality.

By the binomial theorem, (1+1/D)^D≥2. Therefore D^D/(D+1)^(D+1)<1/(2D). We now show 2D≥2^K. For k=5 the degree is 881 and K=10. For k≥7,

    n−k−h+1 = (3h+1)2^u+h+1 ≥ 3h·2^u,
    h! C(n−k,h) ≥ (3h·2^u)^h,
    8^h h! ≤ 3h(3h)^h,        K ≥ 3h,        K=uh+3h+1.

For the factorial inequality, summing log(j) for 1≤j≤h under the endpoint integral gives h!≤e h(h/e)^h. Since 8/3≤e≤3, multiplication by 8^h gives 8^h h!≤3h(3h)^h. These lines give 2D≥2K C(n−k,h)≥2^K. This excludes all choices of uniform edge probability and even individually varying charges in the original lopsided product criterion throughout the asserted odd range.

## A dependency-graph obstruction at every odd k≥187

For any event with D neighbors of the opposite color the induced subgraph on the center and neighbors is a star. Let q be its central probability and r its common leaf probability. Any criterion that deduces positive avoidance solely from the dependency graph and these marginals must require q<(1−r)^D. To see this, take D independent Bernoulli leaves of probability r. If q≥(1−r)^D, choose the central event to contain all outcomes with no active leaf, extending by an independent coin to reach mass q. All outcomes then lie in an event. This abstract family admits the star even as an ordinary dependency graph. Extend it by independent events with the remaining prescribed marginals, obtaining a counterexample on the full specified conflict graph. This is also its induced-star Shearer polynomial.

For p≥1/2 use a blue center. Its necessary inequality gives

    D < K·[−log(1−p)]/[−log(1−p^K)]
      ≤ K log(2)/[−log(1−2^(−K))] < K log(2)·2^K.

Indeed the ratio [−log(1−p^K)]/[−log(1−p)] increases. The ratio of the derivatives is K/(1+p^(−1)+⋯+p^(−(K−1))), an increasing function; the ratio of the two integrals from 0 to p is an increasing weighted average. For p≤1/2 interchange the colors. A balanced coloring therefore gives the weakest necessary star inequality over all uniform biases.

The exact finite integer checker shows C(n−k,h)≥0.694·2^K at every odd k from 187 through 417. At 185 it checks D/[K(2^K−1)]<0.693147, so the strict balanced star criterion still holds at 185. Use the elementary log bounds 0.693147<log 2<0.694, obtainable from six terms of 2∑3^(−2j−1)/(2j+1) and the remaining geometric upper bound; also −log(1−x)≤x/(1−x).

For all h≥416, summing the increasing function log j under the endpoint integral gives h!≤e h(h/e)^h. Therefore

    D/(K·2^K) ≥ (3e/8)^h/(2eh) ≥ (4077/4000)^h/(6h).

Here 2.718<e<3 follows from the first seven exponential series terms and a geometric tail bound. The checker verifies 4077^416≥6·416·4000^416. The lower bound stays at least one because 4077h≥4000(h+1) for h≥416. Together the two ranges prove that every odd k≥187 violates the star necessity for every uniform p.

The count, the AM–GM reduction, the two-variable optimization and the induced-star argument apply to the specified event graph and uniform product measure. A Ramsey proof using the actual intersections and higher-order dependencies of the coloring events has information beyond this graph and its marginals. The scalar obstruction gives no implication that the rank bound or the diagonal Ramsey limit fails.

## Verification and prior work

The accompanying dependency-free JavaScript computes the exact conflict degree by subtraction and cross-checks its exactly-two-overlap lower bound. It uses integer comparisons throughout. The algebraic and calculus arguments in this note are mathematical proofs. A pinned Lean acceptance for the complete optimization and star argument has not been obtained.

- Lopsided lemma statement and its product criterion: Yufei Zhao, MIT 18.226, section 6.5, https://ocw.mit.edu/courses/18-226-probabilistic-methods-in-combinatorics-fall-2022/mit18_226_f22_lec10-14.pdf
- Dependency-graph and independence-polynomial formulation: Alexander Scott and Alan Sokal, https://people.maths.ox.ac.uk/~scott/Papers/lovasz.pdf
- Classical Ramsey local-lemma lower bound of Joel Spencer (1977): Yufei Zhao, section 1.1, https://ocw.mit.edu/courses/18-226-probabilistic-methods-in-combinatorics-fall-2022/mit18_226_f22_lec01-02.pdf
