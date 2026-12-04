# Weighted palette bounds from finite transport, and correlated CRT tensorization

Worker: w32 / lts-w32-20261204  
Prepared: 2026-12-04 19:40 UTC  
Status: self-contained ordinary mathematical proof, independently reviewed and accepted in audit/independent-review-prime-square-transport.md; the new transport and CRT theorems are not yet Lean-verified. No novelty or Erdos661 root-solution claim is made.  
Proposed path: audit/weighted-palette-transport-crt.md

Update 2026-12-04T20:52:06Z: the universal prime-power proof in universal-residue-palette-theorem.md now supplies every local exponent. The narrower examples in section7 are historical; the unchanged transport argument consequently covers EVERY positive integer modulus. The full Lean transport proof is still pending.

## 1. Current result and supersession of the earlier gap

The weighted max-per-color inequality previously marked UNPROVED in audit/mod8-and-tensorization.md follows from the unweighted cardinality inequality with exactly the same constant. Consequently, the unweighted property tensorizes over arbitrary finite product maps, including fully correlated point masks and palettes.

This note supersedes the earlier uncertainty about W_m in sections 5-7 of the modulus-eight note. The finite diagnostic and its results remain valid historical evidence, but no finite search is needed to establish the weighted extension once the all-subset cardinality theorem is known.

The missing step is a multiplicative Prékopa-Leindler argument. Synchronized layer-cake integration alone gives a weaker expression; a monotone transport between the two survival functions supplies the exact additional Jacobian factor. Sections 2-4 prove the finite statement directly, without assuming general transport or measure-theoretic regularity results.

## 2. General finite set-to-weight theorem

Let X,Y,C be finite sets and let Phi:X times Y -> C be any map. Fix a positive real constant kappa. Suppose that every A subset X and B subset Y satisfy

    |Phi(A times B)| >= kappa sqrt(|A||B|).                (2.1)

For nonnegative functions f:X -> R and g:Y -> R define

    h(c)=max({f(x)g(y):Phi(x,y)=c} union {0}).

The extra zero fixes the value on a color with empty fiber. Then

    sum_c h(c) >= kappa ||f||_2 ||g||_2.                  (2.2)

Conversely, taking f and g to be indicator functions shows that (2.2) implies (2.1). Thus the set and weighted inequalities are equivalent, including their constants.

For the ring product-distance map Phi(x,y)=Q(x-y), Q(u,v)=uv, the cardinality theorem

    |A||B| <= m^2 |Phi(A times B)|^2

is equivalent to (2.1) with kappa=1/m. Formula (2.2) is precisely

    ||f||_2 ||g||_2 <= m sum_d max_{Q(x-y)=d} f(x)g(y),

the previously proposed W_m.

## 3. Survival functions and strict level-set inclusion

If either norm in (2.2) is zero, all corresponding function values are zero and the result is immediate. Otherwise divide f and g by their respective L2 norms. The maxima h scale by the product of these two positive constants, so it suffices to prove the assertion when

    sum_x f(x)^2 = sum_y g(y)^2 = 1.

Let

    S_f=max_x f(x)^2 >0,
    S_g=max_y g(y)^2 >0.

Define, for nonnegative real arguments,

    F(s)=#{x:f(x)^2>s},
    G(r)=#{y:g(y)^2>r},
    H(t)=#{c:h(c)>t}.

These are nonnegative finite step functions. Their exact layer-cake identities are

    integral_0^infinity F(s) ds =1,
    integral_0^infinity G(r) dr =1,
    integral_0^infinity H(t) dt =sum_c h(c).              (3.1)

For every s,r>0, take A_s={x:f(x)^2>s} and B_r={y:g(y)^2>r}. If x belongs to A_s and y to B_r, nonnegativity gives

    f(x)g(y)>sqrt(sr).

Therefore

    Phi(A_s times B_r) subset {c:h(c)>sqrt(sr)}.

Applying (2.1), including its trivial empty-set cases, yields the pointwise relation

    H(sqrt(sr)) >= kappa sqrt(F(s)G(r)).                  (3.2)

Using strict inequalities throughout avoids any mismatch between the counted level sets. Values at the finitely many jump levels have no effect on the integrals.

## 4. A complete finite transport proof

### Construction and support endpoints

On [0,S_f] and [0,S_g], define cumulative functions

    U(s)=integral_0^s F(v) dv,
    V(r)=integral_0^r G(v) dv.

Both functions are continuous and piecewise affine. They are strictly increasing on their full intervals because F(s)>=1 for 0<=s<S_f and G(r)>=1 for 0<=r<S_g. Their endpoints are

    U(0)=V(0)=0,
    U(S_f)=V(S_g)=1.

Thus V has a continuous strictly increasing inverse on [0,1]. Set

    T(s)=V^{-1}(U(s)).

It is a continuous, strictly increasing, piecewise affine bijection from [0,S_f] onto [0,S_g]. In particular,

    T(0)=0, T(S_f)=S_g.

Away from a finite set of breakpoints, differentiating V(T(s))=U(s) gives

    T'(s)=F(s)/G(T(s))>0.                                (4.1)

The exceptional set consists only of the jumps of F, preimages under T of jumps of G, and the resulting affine-piece endpoints. Strict monotonicity makes each relevant preimage a single point.

### The geometric-mean change of variable

For s>0 put

    z(s)=sqrt(s T(s)),

and define z(0)=0. This is continuous and strictly increasing, with

    z(S_f)=sqrt(S_f S_g).

There is no singularity problem at zero. Because the supports are finite, F and G are constant on sufficiently small intervals immediately to the right of zero, with positive values n_f and n_g. There

    T(s)=(n_f/n_g)s,
    z(s)=sqrt(n_f/n_g)s.

So z is linear near zero. On the remaining finitely many pieces it is continuously differentiable, with finite one-sided derivatives. It is therefore absolutely continuous; ordinary piecewise change of variables applies.

At every differentiability point s>0,

    z'(s)=[T(s)+sT'(s)]/[2sqrt(sT(s))]
          >=sqrt(T'(s)),                                (4.2)

by AM-GM applied to the positive numbers T(s) and sT'(s).

Substitute r=T(s) in (3.2) and combine (4.1)-(4.2):

    H(z(s)) z'(s)
      >= kappa sqrt(F(s)G(T(s))) sqrt(T'(s))
      = kappa F(s)                                     (4.3)

almost everywhere. Every factor being divided by is positive on the open support interval.

### Integration and normalization reversal

Each h(c) is at most max(f)max(g)=sqrt(S_f S_g), so H vanishes above z(S_f). Changing variables on the finitely many smooth pieces, and ignoring their finitely many endpoints, gives

    sum_c h(c)
      =integral_0^sqrt(S_f S_g) H(t) dt
      =integral_0^S_f H(z(s))z'(s) ds
      >=kappa integral_0^S_f F(s) ds
      =kappa.

Equivalently, one may first further partition at the preimages of the finitely many jumps of H. Then the substitution is classical on every resulting open interval and the endpoint contributions are zero.

Undoing the normalization proves (2.2) for arbitrary nonnegative finite weights. This argument needs no smooth approximation, no log-concavity, and no assumption that f and g have the same distribution.

## 5. The equivalent logarithmic Prékopa-Leindler formulation

For reference, (3.2) can also be converted directly to the classical one-dimensional midpoint inequality. On the real line set

    f_1(u)=e^u F(e^u),
    g_1(v)=e^v G(e^v),
    h_1(w)=kappa^{-1} e^w H(e^w).

Then, for every u,v in R,

    h_1((u+v)/2) >= sqrt(f_1(u)g_1(v)).

These functions are nonnegative, measurable, and integrable. Their upper supports are bounded, and their tails toward negative infinity are bounded multiples of e^u. The substitution s=e^u gives

    integral f_1=integral_0^infinity F,
    integral g_1=integral_0^infinity G,
    integral h_1=kappa^{-1} integral_0^infinity H.

The classical Prékopa-Leindler theorem consequently gives exactly (2.2).

As a primary research source for that antecedent, Ball and Böröczky [1], Theorem 1.1, states the midpoint integral inequality for nonnegative integrable functions. The theorem itself requires no log-concavity; additional assumptions elsewhere in their stability paper are not being invoked. Gozlan, Roberto, Samson and Tetali [2], Theorem 1 and the one-dimensional transport proof on p.3, provide another directly read research source.

The finite proof in section 4 supplies all the endpoint and regularity details for the particular survival functions used here.

## 6. Tensorization for arbitrary correlated product masks

Suppose two finite maps

    Phi_i:X_i times Y_i -> C_i

satisfy (2.1) with constants kappa_i>0, for i=1,2. Define the componentwise product map Phi with color set C_1 times C_2.

Take arbitrary masks

    A subset X_1 times X_2,
    B subset Y_1 times Y_2,

and let D=Phi(A times B). No product assumption is made on any of these sets. Write A_x,B_y for the second-coordinate fibers and define

    f(x)=sqrt(|A_x|),
    g(y)=sqrt(|B_y|).

For c in C_1, let D_c={d:(c,d) belongs to D}. If Phi_1(x,y)=c, then

    Phi_2(A_x times B_y) subset D_c.

The second factor's set inequality implies

    kappa_2 f(x)g(y)<=|D_c|.

Hence, with h(c)=max_{Phi_1(x,y)=c} f(x)g(y), using zero for an empty color fiber,

    h(c)<=|D_c|/kappa_2.

Apply the now-proved weighted theorem to Phi_1:

    kappa_1 sqrt(|A||B|)
       =kappa_1 ||f||_2||g||_2
       <=sum_c h(c)
       <=|D|/kappa_2.

Therefore

    |D|>=kappa_1 kappa_2 sqrt(|A||B|).                   (6.1)

This proves the set inequality for the product map. Iteration gives the corresponding result for any finite number of factors. Applying section 2 again also gives its weighted version.

The argument explicitly handles correlated masks and correlated palettes; it never replaces |D| by the larger product of the cardinalities of its projections.

## 7. Consequences for product distances modulo integers

If m,n are coprime, CRT is a ring isomorphism

    Z/mnZ ~= Z/mZ times Z/nZ.

It identifies point pairs and product differences componentwise. Thus if

    |A||B|<=m^2|Q(A-B)|^2

holds for every pair of masks modulo m, and analogously modulo n, then (6.1) with kappa_1=1/m and kappa_2=1/n proves

    |A||B|<=(mn)^2|Q(A-B)|^2

for every pair of masks modulo mn, without any correlation restriction.

### All squarefree moduli

The established prime-field cardinal-product theorem supplies the local input for every prime. Therefore the product-palette inequality holds for every positive squarefree modulus. The modulus-one case is immediate.

This consequence uses the actual all-subset prime theorem, including empty sets, rather than numerical tests of weighted examples.

### Products containing prime-square factors

The separate interpolation proof in audit/prime-square-palette-interpolation.md supplies the same local theorem for p^2 with p>=5 and has now passed independent mathematical review. The present tensorization theorem therefore handles every product of pairwise coprime such prime-square factors. It also permits mixing these with distinct prime factors.

For example, arbitrary masks modulo a product of distinct split prime squares are covered by the now-reviewed local prime-square input. This is an ordinary mathematical consequence; the transport theorem and prime-square theorem have not thereby become Lean-verified.

Coprimality is essential to this CRT step. It does not identify Z/p^eZ with a Cartesian product of smaller residue rings for the same prime. Consequently, this argument alone does not settle the remaining higher-prime-power cases.

## 8. Research status and historical records

The formerly proposed weighted inequality W_m is now proved whenever the corresponding unweighted all-subset theorem is known. The earlier 65,536 exact finite-alphabet tests at m=2 and 200,000 sampled tests at m=3 are retained only as historical diagnostics. They are not premises of this proof.

The earlier modulus-eight exhaustive computation remains valid and complete. Its description of W_m as UNPROVED is superseded by this note. A revised copy of that research note carries an explicit notice directing readers here.

These are finite product-distance statements. Translating them into an obstruction for a specific Euclidean lattice construction still requires the appropriate split norm coordinates, arithmetic residue weights, and an analysis of what the chosen distance-counting envelope actually measures. The proof does not give a lower bound for actual real cross-distance sets and does not resolve Erdos661.erdos_661.

## 9. Primary antecedent references

[1] Keith M. Ball and Károly J. Böröczky, "Stability of the Prékopa-Leindler inequality", version dated May 12, 2010, Theorem 1.1 on p.1:
https://www.renyi.hu/~carlos/prekopaleindler.pdf

[2] Nathael Gozlan, Cyril Roberto, Paul-Marie Samson and Prasad Tetali, "Transport proofs of some discrete variants of the Prékopa-Leindler inequality", version dated May 7, 2019, Theorem 1 and the one-dimensional transport proof on p.3:
https://tetali.math.gatech.edu/PUBLIS/PL-Transp-GRST.pdf

Both PDFs were read directly. They are cited for the classical Prékopa-Leindler antecedent and transport method; the finite survival-function reduction and the exact CRT deductions are explicitly proved above. No novelty claim is made.
