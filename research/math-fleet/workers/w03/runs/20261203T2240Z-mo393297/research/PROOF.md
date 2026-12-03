# A smooth counterexample to the displayed contraction estimate

Target: MathOverflow 393297, https://mathoverflow.net/questions/393297.
Proposed Lean statement: marcusbuffett's PR159007, exact head
048a5ca3e89f31a1ec1f3bb522c325a6bb61b26a, statement Git blob
5a1ac602422527e1811e8def18236a3a8708727a.

The statement author already identified the scalar counterexample direction.
This work supplies explicit witnesses and a proof against that exact statement.
The pending statement has not yet been admitted; this document is not a claim
of official proof acceptance.

## Scope

The displayed assertion asks for a constant M>0, independent of the two
functions, giving contraction on the prescribed spacetime rectangle when the
interior forcing coefficient is sufficiently small. It permits arbitrary
boundary multiplier K. We disprove that assertion with zero interior forcing.
The author's later discussion also considers choosing the time horizon small.
Our counterexample at T=4 does not disprove such a corrected local theorem.

## Witnesses and equation

Let f be a smooth function on the real line such that 0<=f<=1, f(s)=0 for
s<=0, and f(s)=1 for s>=1. The standard smooth transition function has these
properties. Put

    v(t,x) = f(t),     y(t,x) = 2 f(t-x).

Both functions are globally smooth. On the rectangle 0<t<4 and 0<x<1,

    partial_t y = 2 f'(t-x),  partial_x y = -2 f'(t-x).

Thus y_t+y_x=0. The boundary condition is y(t,0)=2v(t,1). At initial time,
y(0,x)=2f(-x)=0 for every 0<=x<=1.

These are the original scalar coefficients D=1, B=G=0, K=2, T=4 and
ell=1. In particular G satisfies every positive prescribed smallness bound.
Smoothness on the compact rectangle supplies bounded functions and spatial
derivatives, hence the input has the Sobolev regularity requested in the source.

## Genuine norm bounds

For all real t, the spatial L2 norms on [0,1] obey

    0 <= ||v(t,.)||_2 <= 1,    0 <= ||y(t,.)||_2 <= 2.

For every 1<t<4, v(t,x)=1 on the entire spatial interval. For every 2<t<4,
t-x>1 for 0<=x<=1, so y(t,x)=2. Each of these time intervals has positive
measure. Therefore the time essential suprema of the spatial L2 norms are
exactly 1 and 2, respectively. These are finite essential suprema; no conversion
of infinity to a real number is used.

The boundary input obeys

    integral_0^4 v(t,1)^2 dt <= integral_0^4 1 dt = 4,

so its boundary L2 norm is at most 2. On the subinterval [2,3], the boundary
output equals 2, and its square is nonnegative everywhere. Consequently

    integral_0^4 y(t,1)^2 dt >= integral_2^3 4 dt = 4,

so its boundary L2 norm is at least 2. Continuity on compact intervals ensures
all these integrals are the ordinary finite Lebesgue integrals.

## Failure for every positive weight

For every M>0,

    (1/2) (||v||_{Linf_t L2_x} + M ||v(.,1)||_2)
      <= 1/2 + M
       < 2 + 2M
      <= ||y||_{Linf_t L2_x} + M ||y(.,1)||_2.

The strict middle inequality follows from 3/2+M>0. The same pair y,v therefore
violates the proposed estimate for every positive M, establishing precisely
the existential counterexample asserted by the pending Lean statement.

## Verification status

Ordinary argument written; independent review and Lean checking are in progress.
The final proof must import the immutable proposed statement, preserve its
root-qualified type guard, and use only the project's permitted axioms.
Publication is separate: the original statement PR must land before our proof
can be submitted under the contributor rules.
