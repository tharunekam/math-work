# Scalar consequence of the mixed four-set loss

## Status

This is a complete ordinary mathematical derivation from the finite charged
inequality in `MIXED_FOUR_SET_LOSS.md`. The graph-theoretic counting and
asymptotic argument have not yet been formalized in Lean. The parent is
independently checking the local Boolean obstruction and the scalar
sum-of-squares identity. Until those bridges and this derivation are audited,
the numerical improvement should be described as research, not as an
upstream-verified theorem or a solution of Erdős86.

The conclusion is a bound on maximum increasing antipodal geodesic counts:

    limsup_{n->infinity} [M(n)/n! ]^(1/n)
       <= (6841/23328)^(1/3)
       = approximately 0.6643761413109474.

No new edge-density bound is claimed here.

## 1. Uniform definitions for an arbitrary finite graph

Fix a square-free increasing subgraph G of an n-cube and root it at the
empty set. For 0<=t<=n let P_t count all retained increasing paths of length
t, counting different coordinate orders separately. Put

    Z_t = (n)_t = n(n-1)...(n-t+1),
    p_t = P_t/Z_t.

In particular p_0=1. Each path of length t has at most n-t one-step
extensions, so

    0 <= p_(t+1) <= p_t <= 1.                            (1)

At depth t write m=n-t. For a retained prefix path pi let S(pi) be its
terminal vertex, d(pi) its number of retained outgoing directions, and
q(pi)=d(pi)/m. We use an unnormalized average over retained prefix paths:

    <g>_t = (1/Z_t) sum_{retained pi of length t} g(pi).

This average has total mass p_t, not1. Thus

    <1>_t=p_t,             <q>_t=p_(t+1).

Let B(S) be the eligible two-step defect count defined in the finite note.
For m>=2 define

    U_t = sum_{retained pi of length t} B(S(pi)),
    b_t = U_t/[Z_t*m*(m-1)],
    V_t = <(q-2/3)^2>_t,
    L_t = b_t+V_t/2,
    e_t = <q(1-q)>_t/[2(m-1)].

All of these are nonnegative. The degree-variance quantity V_t is the full
second moment about2/3: it includes both variance among endpoints and the
squared displacement of their conditional mean. No degree concentration
assumption is made.

Finally, for t<=n-1 put

    F_t = p_(t+1)+p_t/3.

Equation (1) gives

    p_t/3 <= F_t <= 4p_t/3.                              (2)

## 2. Exact one-step recurrence for F

At a prefix with m directions remaining and degree d, square-freeness and
the definition of B give exactly

    number of two-step continuations
      = d(m-1)-binom(d,2)-B.

Sum over all retained prefixes and divide by Z_t*m*(m-1). This yields

    p_(t+2)
      = p_(t+1) - <q^2>_t/2 - b_t + e_t.

Consequently, with r=2/3,

    F_(t+1) = r F_t - L_t + e_t.                         (3)

This is an exact identity, not an asymptotic approximation. Since
0<=q(1-q)<=1/4,

    0 <= e_t <= p_t/[8(m-1)].                            (4)

## 3. Normalize the finite mixed loss

Apply the finite inequality above each retained prefix at depth t. Its
root has d open and c=m-d closed directions. The exact earlier-defect
coefficients are c(d-2), binom(d-1,2), c, and d-2. For d>=3 they are bounded
above by m^2/2, m^2/2, m, and m respectively. For d<3, H(d)=0, so the coarse
inequality below is immediate from nonnegativity.

Also enlarge D2mixed to the total weighted defect count two levels below
the prefix. We obtain the valid, slightly weaker rooted inequality

    sum_{two-step retained local paths rho} B(end rho)
      + m sum_{open first directions i} B(S+i)
      + (m^2/2) B(S)
        >= (m-d) H(d).                                  (5)

Now sum (5) over retained prefixes pi of length t. Concatenation gives
exactly one decomposition of each retained path of length t+1 or t+2 into
its length-t prefix and the corresponding local continuation. Therefore

    U_(t+2) + m U_(t+1) + (m^2/2)U_t
      >= Z_t * <(m-d)H(d)>_t.                           (6)

The factor Z_t appears because angle brackets were normalized by Z_t.
There is no division by the number of retained paths and no assumption
that different retained prefixes have distinct terminal vertices.

Divide (6) by Z_t*m^4. Using Z_(t+1)=Z_t*m and
Z_(t+2)=Z_t*m*(m-1), the exact coefficients on the left become

    [(m-1)/(2m)] b_t
      + [(m-1)(m-2)/m^2] b_(t+1)
      + [(m-1)(m-2)(m-3)/m^3] b_(t+2).

For m>=4 these are at most1/2,1,1. Thus

    b_t/2+b_(t+1)+b_(t+2)
      >= <(m-d)H(d)/m^4>_t.                             (7)

The finite polynomial bound for H gives, pointwise with q=d/m,

    (m-d)H(d)/m^4
      >= (1-q)q^3/16
          - [3/(8m)](1-q)q^2
          + [5/(16m^2)](1-q)q.

The final term is nonnegative, and max_{0<=q<=1}(1-q)q^2=4/27. Hence,
with f(q)=q^3(1-q)/16,

    b_t/2+b_(t+1)+b_(t+2)
      >= <f(q)>_t - p_t/(18m).                          (8)

This supplies an explicit finite error, including the boundary terms from
H(d). No assumption d=2m/3+O(1), or even d/m near2/3, is used.

## 4. Exact scalar lower bound and degree deviations

Let x=q-2/3. The following polynomial identity holds:

    f(q)+x^2/3-71/11664
       = (x+1/54)^2/4 + x^2(1-3x)(x+2)/48.              (9)

For 0<=q<=1 we have -2/3<=x<=1/3, so both terms on the right are
nonnegative. Thus

    f(q)+(q-2/3)^2/3 >= lambda,
    where lambda=71/11664.                              (10)

Taking the unnormalized prefix average and using (8) gives

    b_t/2+b_(t+1)+b_(t+2)+V_t/3
      >= [lambda-1/(18m)]p_t.                           (11)

The degree-deviation term is explicit. Prefixes whose degree is far from
2m/3 are paid for by V_t; prefixes near2m/3 force the mixed loss. This step
does not discard a tail of atypical prefixes.

## 5. The three-step scalar recurrence, with finite errors

Iterate the exact identity (3) three times:

    F_(t+3) = r^3 F_t
                - [r^2 L_t+r L_(t+1)+L_(t+2)]
                + [r^2 e_t+r e_(t+1)+e_(t+2)].           (12)

Nonnegativity of all b and V gives

    r^2 L_t+r L_(t+1)+L_(t+2)
      >= (2/3)[b_t/2+b_(t+1)+b_(t+2)+V_t/3].             (13)

For an explicit check, the difference of the two sides is

    b_t/9 + b_(t+2)/3 + V_(t+1)/3 + V_(t+2)/2 >=0.

The V_t and b_(t+1) coefficients match exactly. Combining (11) and (13)
therefore loses no untracked variance term.

For the positive errors, (1) and (4) imply

    r^2 e_t+r e_(t+1)+e_(t+2)
      <= (p_t/8)[(4/9)/(m-1)+(2/3)/(m-2)+1/(m-3)]
      <= 19p_t/[72(m-3)].                               (14)

Substituting into (12), and using
1/(27m)<=1/[27(m-3)], yields, for every m>=4,

    F_(t+3)
      <= (8/27)F_t
           - [71/17496-65/(216(m-3))]p_t.                (15)

The bracket is nonnegative whenever m>=78: its exact threshold is
m>=5478/71, approximately77.15493. Under m>=78, apply
p_t>=3F_t/4 from (2) to the subtracted nonnegative term. This gives the
fully explicit recurrence

    F_(t+3)
      <= [6841/23328+65/(288(m-3))] F_t.                 (16)

The qualification m>=78 is necessary for this particular substitution;
we do not multiply an inequality by a coefficient of unverified sign.

## 6. Uniform iteration, end of the path, and M(n)

Fix any integer cutoff N>=78, and define

    alpha = 6841/23328,
    kappa_N = alpha+65/[288(N-3)].

Then 0<kappa_N<1. In fact kappa_N<8/27 for N>=78. Whenever a prefix has at
least N remaining coordinates, (16) bounds its three-step recurrence
coefficient by kappa_N.

For n>=N put J=floor((n-N)/3). Apply (16) at depths
0,3,...,3(J-1). Each application has at least N remaining coordinates, and
the endpoint depth3J has between N and N+2 remaining coordinates. Hence

    F_(3J) <= kappa_N^J F_0 <= (4/3)kappa_N^J.

The last inequality uses p_0=1 and p_1<=1. We do not try to apply the
recurrence to the final low-dimensional suffix. Instead, monotonicity (1)
and the other side of (2) give

    p_n <= p_(3J) <= 3F_(3J) <= 4kappa_N^J.              (17)

This bound is uniform over every square-free subgraph G of Q_n. Let M(n)
be the maximum number of retained increasing antipodal paths in such a
graph. Since there are exactly n! coordinate permutations,

    M(n)/n! <= 4kappa_N^floor((n-N)/3)   for n>=N.

Take nth roots and then n tending to infinity with N fixed. The constant4
and the bounded cutoff/floor effects vanish, so

    limsup_n [M(n)/n! ]^(1/n) <= kappa_N^(1/3).

Finally let the fixed cutoff N tend to infinity. Then kappa_N decreases
to alpha, proving

    limsup_n [M(n)/n! ]^(1/n) <= alpha^(1/3).

If the previously established submultiplicativity of M(n)/n! is invoked,
its nth-root limit exists and the same bound holds for that limit. The
limsup conclusion above does not require that additional result.

## 7. Arithmetic verification

The exact polynomial identity (9) was independently expanded with SymPy;
the residual was zero. Exact rational arithmetic gives

    8/27-(71/11664)/2 = 6841/23328,
    3+(65/216)/(71/17496) = 5478/71.

The decimal cube root is descriptive only. Neither it nor a floating-point
solver is used in the inequalities or in the iteration proof.
