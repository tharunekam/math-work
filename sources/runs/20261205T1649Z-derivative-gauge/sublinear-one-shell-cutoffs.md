# Moving prime cutoffs of logarithmic exponent one

Fix an interior value \(x\) that is not \(\varphi(m)/m\) for squarefree \(m\). Let \(g\) be eventually increasing with \(\log g(T)/\log T\to1\). The two signed self-cutoff sums in the [one-shell criterion](one-shell-derivative-equivalence.md) can be formed using \(P^+(m)\le g(T_m)\). Their common normalized limit is \(e^\gamma x d/2\) if and only if the distribution of \(\varphi(n)/n\) has derivative \(d>0\) at \(x\). In particular \(g(T)=T\exp(-(\log T)^{9/10})\) is allowed. The expectation of the entire omitted tail, divided by \(1/T\), need not tend to zero.

## Middle primes in a localized window

Use \(Y=-\log\mathcal X=\sum_p B_pw(p)\), \(w(u)=\log(u/(u-1))\), \(y=-\log x\), and write \(\mu\) for the law of \(Y\). Define \(D(h)=\sup_{r\ge h}\mu([y-r,y+r])/r\). For \(H=1/h,\ H^{3/4}\le Z\le H\) and a fixed bounded interval \(I\),
\[
 \Pr\{Y\in y+hI,\ \exists\,Z<p\le H:B_p=1\}
 \ \ll_I\ hD(h)\frac{1+\log(H/Z)}{\log H}. \tag{1}
\]
For each prime \(p\), toggling its independent bit gives
\[
 \Pr(Y\in y+hI,B_p=1)\le (p-1)^{-1}\mu(y+hI-w(p)).
\]
Sum this bound in dyads \(Q<p\le2Q\) meeting \((Z,H]\), starting at \(Q=Z\). For a fixed residual ordinate \(z\), the primes counted have \(w(p)\in y+hI-z\). Their real inverse image in that dyad lies in an interval of length \(O_I(hQ^2)\), since \(|w'(u)|=1/[u(u-1)]\). Enclose it in an interval of length \(C_I hQ^2\), with a fixed positive \(C_I\). Its logarithm is comparable to \(\log H\). The ordinary Brun–Titchmarsh interval bound gives \(O_I(hQ^2/\log H)\) primes, including at clipped dyad endpoints. The total odds in the kernel are thus \(O_I(hQ/\log H)\). Its support lies in \(|z-y|\le C'_I/Q\); choose \(C'_I\ge1\), so this radius is at least \(h\). Integrating against \(\mu\) costs at most \(C'_I D(h)/Q\). Summation over \(O(1+\log(H/Z))\) dyads yields (1). Only an upper bound for primes in an interval enters here.

## Recovering the local comparison

Take any fixed \(c>0\), \(Z=g(cH)\). When \(Z\le H\), the factor in (1) is \(o(1)\). The probability of all bits between \(Z\) and \(H\) being absent is \(V(H)/V(Z)=1-o(1)\) by Mertens. Independently, \(W_H=\sum_{p>H}B_pw(p)\) has expectation \(O(h/\log H)\). If \(Z>H\) use the empty middle block and \(W_Z\), with the same expectation bound. The event of no middle bits and an outer log-tail at most \(h\) has probability \(1-o(1)\), independently of the prefix. Consequently the prefix law in any centred ball of radius \(r\) is at most \(2\mu([y-r-h,y+r+h])\) for sufficiently large \(H\). On no-middle configurations, integrate this estimate over outer tails \(v>\epsilon h\). A full hit in \(y+hI\) contributes at most
\[
 O_I\bigl(D(h)\{h\Pr(v>\epsilon h)+\mathbb E v\}\bigr)=o_\epsilon(h)D(h).
\]
Together with (1), full hits outside the event of no middle bits and outer tail at most \(\epsilon h\) cost \(o_\epsilon(h)D(h)\). On that event the prefix and the full variable differ by at most \(\epsilon h\). The good event has probability \(1-o_\epsilon(1)\) and is independent of the prefix. The exponential coordinate is locally bi-Lipschitz, so a fixed bounded window of the ratio about \(x\) is bounded by such an additive window. For limiting coefficients, use the derivative of the exponential map, or its first-order endpoint expansions.

If the full derivative exists, \(D(h)\) stays bounded. Each deterministic cap \(g(cH)\) then has the same first-order mass in signed windows as the full law. Mertens gives \(V(g(cH))\log H\to e^{-\gamma}\). Squeeze the self cutoff between the two caps at the endpoints of the reciprocal-accuracy shell to obtain necessity.

Conversely, suppose the signed sums have the common normalized limit \(K>0\). Dyadic summation gives harmonic tails \(L_\pm(H)\sim2K\log(H)/H\) with the cutoff \(g(T_m)\). For the ball \(|Y-y|\le h\), choose a fixed \(C>1\) such that every prefix with \(|Y_Z-y|\le2h\) has \(|R_Z-x|<Ch\) for small \(h\). Take \(Z=g(H/C)\). Each such prefix pattern satisfies \(P^+(m)\le g(T_m)\), and none equals the centre. The harmonic-tail bound, \(R_m\ge x/2\) and \(V(Z)\ll1/\log H\) give total prefix mass \(O(h)\). Apply (1) and the outer-tail estimate with \(\epsilon=1\); the full ball satisfies \(\mu([y-h,y+h])/h\le C_0+o(1)D(h)\). Taking the supremum over radii from \(h\) to a fixed sufficiently small bound, and bounding larger radii trivially, gives \(D(h)=O(1)\) by absorption. The signed-window comparison is now available. Subtract the two one-sided harmonic tails at the reciprocal endpoints of any fixed signed window away from zero. Multiply by \(V(g(cH))/R_m\) and sandwich using the two deterministic endpoint caps. This gives signed shell mass \(dh/2+o(h)\) with \(d=2Ke^{-\gamma}/x\), exactly as in the [linear cutoff proof](one-shell-derivative-equivalence.md). Sum disjoint shells to obtain the ordinary derivative.

This argument uses nonattainment because the harmonic sums omit an atom of a finite prefix exactly at \(x\); a smaller cutoff may also omit its one-prime extensions. For a fixed exponent \(t<1\), (1) alone leaves a constant error and does not prove this equivalence.

The prime-interval bound is the (q=1) case of Montgomery–Vaughan’s Brun–Titchmarsh inequality. [Statement and attribution](https://math.mit.edu/~drew/PrimeGapsOberwolfach3.pdf#page=4)
