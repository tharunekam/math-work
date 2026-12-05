# Rational approximation forced by quadratic and cubic correlations of B3 triples

Let A be a nonempty integer B3 subset of [1,N], m=|A|, L=m^3/N,
e(t)=exp(2 pi i t), and F(theta)=m^(-1) sum_A e(a theta).
Give the three input labels arbitrary complex weights f,g,k of modulus at
most one. They may depend on N. Write

    T(P)=E_{a,b,c in A} f(a)g(b)k(c) e(P(a+b-c)).

We give a finite rational-approximation conclusion. It uses the exact B3
property and applies throughout positive cubic density, including sequences
away from White's scalar threshold.

**Quadratic conclusion.** If |T(alpha t^2+beta t+const)|>=eta>0, put

    gamma=L eta^9/512000,     tau=L gamma^3/12.

For 3N>=64/tau^2 and 3 eta/(14N)<=tau/16, some integer q satisfies

    1<=q<=2/tau,     ||2q alpha|| <= 32 eta/(14 tau^2 N^2).            (1)

Here || || is distance to the nearest integer. In particular, if L stays
bounded below and eta is fixed, a detected leading coefficient lies within
O_eta,L(N^-2) of a rational of bounded denominator. The uniform orders
from (1) are q=O(L^-4 eta^-27) and
||2q alpha||=O(L^-8 eta^-53 N^-2). The linear coefficient beta is arbitrary.

**Cubic conclusion.** If L stays bounded below, eta>0 is fixed, and
|T(alpha t^3+beta t^2+xi t+const)|>=eta along a sequence N->infinity,
some 1<=q<=C(eta,inf L) satisfies

    ||6q alpha|| <= C(eta,inf L) / N^3 .                               (2)

The argument supplies finite recursive constants and is uniform in the
other polynomial coefficients and in the three bounded label weights.
In particular every fixed irrational leading coefficient gives vanishing
correlation for both degrees at every positive limiting cubic density.
These estimates limit the use of such phases to the indicated rational
scales when studying the original interval upper bound.

## A finite Fourier covering and a concentration test

By B3, every three-sum has at most six ordered representations. Orthogonality
therefore gives integral_T |F|^6 <=6/m^3. The function F is 2 pi N-Lipschitz,
in particular 7N-Lipschitz. For delta in (0,1], choose a maximal family of
peaks |F|>=delta at mutual distance at least 2r, r=delta/(14N). Their
radius-r arcs have disjoint interiors and |F|>=delta/2 inside. Hence there
are at most 2688/(L delta^7) such arcs, and by maximality their radius-2r
enlargements cover the entire delta-large spectrum. The weaker bound
3000/(L delta^7) will suffice. A finite maximal family exists by circle
packing; empty large spectrum needs no arcs.

Suppose P_{a,b in A}(||theta(a-b)-v||<=R)>=gamma>0. Fix one b for which
the conditional proportion is at least gamma, giving a subset E of at least
gamma m labels with all phases theta a in one radius-R arc. Its signed
sumset has cardinality n binom(n,2)+n for n=|E|: each choice of the
negative label and an unordered positive pair outside that label gives one
distinct outside value, and all members themselves occur. This is at least
n^3/4. Therefore at least tau times 3N integers in [1-N,2N] have theta
phases in one radius-w arc, with

    tau=L gamma^3/12,      w=3R.

Here [1-N,2N] has exactly 3N integer sites.

For any interval of length D in integer sites with a tau proportion of hits
in one radius-w arc, suppose D>=64/tau^2 and w<=tau/16. Two consecutive
hits have a positive gap q<=2/tau by the average gap bound. Put
delta_0=||q theta||<=2w. If delta_0=0 the desired rational approximation is
exact. Otherwise choose a residue modulo q containing at least tau D/q
hits. Let d=D/q. Across this arithmetic progression the unwrapped phase
moves monotonically by delta_0 per site over length at most d delta_0.
It crosses at most d delta_0+3 translates of the target interval of width
2w, with at most 2w/delta_0+1 hits per translate. Consequently

   tau d <= (d delta_0+3)(2w/delta_0+1) <= 4dw+6w/delta_0+3.

Since d>=32/tau and w<=tau/16 this implies
delta_0<=12w/(tau d)<=24w/(tau^2 D). In particular our difference-sampling
concentration implies the following deliberately rounded estimate:

    1<=q<=2/tau,    ||q theta|| <= 32R/(tau^2 N).                      (3)

## Proof of (1)

Cauchy-Schwarz over the two positive inputs removes their bounded weights.
Expanding the square over c,d and taking absolute values gives

    |T|^2 <= E_{c,d} |F(2 alpha(c-d))|^2 .

Indeed the two positive variables now have independent linear phases at
that same frequency. Set delta=eta/2. A proportion at least 3eta^2/4 of
the pairs land in the large spectrum, and that spectrum has a cover of at
most 3000*128/(L eta^7) arcs of radius R=eta/(14N). Thus some arc carries
proportion at least L eta^9/512000. Apply (3) with theta=2alpha. This proves
every constant in (1).

## Proof of (2)

Two applications of Cauchy-Schwarz give

    |T|^4 <= E_{c,c',b,b'} |F(6 alpha(c-c')(b-b'))| .                   (4)

For clarity, first remove f,g as above and expand the square. For fixed
c,c' the remaining average over a,b has a quadratic phase in a+b, whose
leading coefficient is plus or minus 3alpha(c-c'). Jensen in c,c', followed
by Cauchy-Schwarz removing the a average from the outside of the remaining
square, gives a correlation linear in a after expanding b,b'. The two
unrestricted weights on c,c' have modulus at most one. Taking absolute
values yields (4), including cases with a zero difference.

Use delta=eta^4/2 and the finite covering. Some radius-R arc with
R=delta/(7N) receives a proportion at least
pi=(eta^4/2) L delta^7/3000 of the pairs of differences in (4).
For a proportion at least pi/2 of the first differences h=c-c', the
conditional probability over b,b' is at least pi/2. Apply (3) to each
with theta=6alpha h and gamma_0=pi/2. If
tau_0=L gamma_0^3/12, there is an integer q_h<=Q=ceil(2/tau_0) such that

    ||6q_h alpha h|| <= R'=32R/(tau_0^2 N).

Some fixed q_0 in [1,Q] works on a proportion at least gamma_1=pi/(2Q)
of all first differences h. Apply (3) again to theta=6q_0 alpha with
radius R' and center zero. With tau_1=L gamma_1^3/12 this gives an integer
q_1<=2/tau_1 and

    ||6q_1 q_0 alpha|| <= 32 R'/(tau_1^2 N).

Both uses of (3) meet its size hypotheses for sufficiently large N at fixed
eta and positive lower bound on L. This is (2).

The restriction estimates concern phases of the scalar signed output with
separate bounded weights on its three input labels. They do not address an
arbitrary joint weight in a,b,c, which could cancel the phase directly.
