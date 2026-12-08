# A log-free cubic inverse from the localized quadratic theorem

Set $e(x)=\exp(2\pi i x)$. Suppose $0<\delta\le1$, $\delta^{20}N\ge2^{60}$, and $|\sum_{j=0}^{N-1} e(aj^3+bj^2+cj+d)|\ge\delta N$. There are integers $q\ge1$ and $z$ with
$$q\delta^{10}\le2^{32},\qquad \delta^{32}N^3|qa-z|\le2^{89}.$$

The genuine incomplete-overlap identity gives at least $\delta^2N/4$ proper shifts $h$ with derivative sum and derivative length $M_h=N-h$ both at least $\eta N$, where $\eta=\delta^2/8$. The derivative has quadratic leading coefficient $3ha$, and its mean has modulus at least $\eta$. The localized inverse 0559653e applies because $\eta^6M_h\ge \delta^{14}N/2^{21}\ge2^{19}$.

Each true shift supplies a denominator $1\le d_h\le80/\eta^2=5120/\delta^4$ and a nearest integer to $d_hh(3a)$ with error at most $2^{23}/(\eta^8M_h^2)\le 2^{53}/(\delta^{20}N^2)=\varepsilon$. Put $Q=\lceil5120/\delta^4\rceil$; then $Q\delta^4\le2^{13}$. One true denominator fiber has density at least $\sigma=\delta^2/(4Q)$, and $\sigma\ge\delta^6/2^{15}$. The assumptions of the genuine varying-denominator amplifier 89d0cbc0 hold since $\sigma^2N\ge\delta^{12}N/2^{30}\ge20$ and $2N\varepsilon\le1/64$.

It returns an integer $u\ge1$ with $u\sigma\le5Q$ and $\sigma^2N\|u(3a)\|\le40\varepsilon$. Set $q=3u$. The denominator satisfies $q\delta^{10}\le60(2^{13})^2<2^{32}$. For the residual, $\delta^{32}N^3\|qa\|\le40\cdot2^{53}\cdot2^{30}<2^{89}$. The estimate is uniform in the three lower coefficients of the input polynomial.
