# An exact binary quartic for the new Selmer class

The coefficient-six common Selmer class c of mask 304 has an explicit binary quartic over the degree-15 pair field, normalized to the invariants of E43. An exact norm solution is supplied as 30 rational field coordinates. Reconstruction uses the previously verified controls and checks each equation by polynomial arithmetic. A third Mordell–Weil point and the Cassels–Tate pairing with h40 still require further work.

## The two-point representation

Use the order and notation of EXTENDED_SELMER.md. The relation of mask 240 gives c = h57 + h58a + h58b. On E57 take P = H57 − B57. On E58 take Q = H58a + H58b − B58. The two B terms give the same Kummer class and cancel. Consequently the product of the two linear Kummer representatives of P and Q represents c.

Let r be a short two-division root of E0, with r³+Ar+B=0. Write s,t for the invariant twisting scales of E57,E58 relative to this model. Write U,V for the short abscissas of P,Q divided by s,t respectively. In the cubic algebra the following element represents c:

    α = st (r−U)(r−V).

Finding a multiplier q such that α q² is linear in r requires a rational point on a ternary conic. Its matrix C is the coefficient of r² in α r^(i+j), for i,j=0,1,2. Set ℓ=U²+UV+V²+A. Orthogonalization makes its normalized diagonal [1,−ℓ,st·e²/ℓ], where e=Y(P)Y(Q)/(st)². Thus an equation of norms from K(√st) suffices. The character st is the unramified class δ3 of the previous packet.

In fact ℓ may be replaced by the smaller target s(U−V). The element

    Y(P)/s + Y(Q)/t² · √st

has norm ℓ·s(U−V), by the two point equations. The program supplies square scalings that replace δ3 and s(U−V) by integral elements D and N of rational norms 1 and −21,306,969. The displayed X,Y satisfy X²−D Y²=N in the pair field. Undo the two squares and divide the displayed known-norm element by this norm solution to get a₀+a₁√st of norm ℓ. Then (1,a₀/ℓ,a₁/e) is isotropic on the diagonal ternary form. Reversing the basis change produces the checked point v on C.

The witness was found using the maximal order of the unramified degree-30 extension and a provisional class group computation. Principal ideals, a unit norm correction and the final norm were checked exactly during discovery. The proof uses only the explicitly supplied witness. It has no class-group or GRH hypothesis.

## Parametrization

Normalize the third coordinate of v to 1 and put w=(t,1,0). The second intersection of the line through v in direction w is represented by

    S = (wᵀ C w)v − 2(vᵀ C w)w.

The three coordinates of S are binary quadratics. The coefficient of r² in α(S₀+S₁r+S₂r²)² vanishes identically, leaving u(t)+v(t)r. For the E43 short scaling s43, the quartic equation is W²=−v(t)/s43. Indeed the resulting Kummer expression is W²(X−s43 r), giving exactly the two-cover of class α. This is the usual cubic-algebra description from two-descent. The program normalizes the binary quartic by an actual field square, checks its degree and verifies its invariants equal c4(E43)/16 and c6(E43)/32. [Fisher, *On binary quartics and the Cassels–Tate pairing*](https://www.dpmms.cam.ac.uk/~taf1000/papers/bq-ctp.pdf)

The quartic for h40 itself is already explicit from the unramified twist of its tangent equation. Fisher's three-quartic expression for the pairing additionally needs a compatible quartic for h40+c, followed by the local Hilbert-symbol sum. This packet constructs c and makes no assertion about that sum.

## Replay

From this directory with PARI/GP 2.17.2 run

    sha256sum -c FIRST_SHA256SUMS
    gp -fq -s 512M ../../next-ratio/fields.gp ../pair.gp ../mask3/anchor_basis.gp ../mask3/mask3sel.gp ../extra-symbols/sources.gp first.gp > /tmp/c6-first.txt
    cmp /tmp/c6-first.txt first_receipt.txt

Require empty stderr. The rational polynomial model of the field and every quantity used in the norm identity are reconstructed. The file class304_norm.m is the separate solver input for the same small norm equation; it is unnecessary for replay.
