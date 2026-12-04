# A divisor-tail estimate conditioned on fourteen short shifts

For an integer \(n\), call a positive shift \(k<n\) bad if \(\tau(n-k)>k+2\). Write \(X<n\le2X\) and \(1\le T\le 2X\). For the necessary fourteen-shift screen specified below, the number of endpoints passing the screen but having a bad shift \(k>T\) satisfies
\[
  \#\{n\text{ passing the screen}:\exists T<k<n,\ \tau(n-k)>k+2\}
       \ \ll\ \frac{X}{T(\log X)^{11}}.
\]
This is an absolute count over the integers in one dyadic interval. Its constant is independent of \(X,T\). A proof of the existence of an endpoint passing the whole prefix up to \(T\) would still need its count to exceed the corresponding tail count, or a direct check of its own tail.

W13 bounded the late failures over **all** endpoints by a constant times \(X(\log X)^3/T\) and counted short-prefix survivors separately. Here the two events are counted together. The fourteen forced residue exclusions come from earlier work. The argument below supplies the conditioned second-moment step. I make no priority claim for this application of the classical upper-bound sieve. This is a mathematical proof on paper. There is no Lean receipt.

## The fourteen-shift screen

Put \(W=360360\), and let
\[
D=\{1,2,3,4,5,6,8,9,10,12,18,20,24\}.
\]
Require \(W\mid n\) and \(\tau(n-d)\le d+2\) for every \(d\in D\). In addition, require at least one pair \((e,b)\) from
\[
       (16,16),\qquad (56,896),\qquad (120,1920)
\]
to satisfy \(b\mid n-e\) and \(\tau(n-e)\le e+2\). These are necessary conditions for a full endpoint above 97,368 by the previously merged wheel and fourteenth-shift theorems. The existing upstream source is [Erdos647.erdos_647.R3.lean](https://github.com/lefttosolve2/open-math-agents/blob/a646b50a9e4bdf9359aaad18bb3d772f484d2cc7/reductions/Erdos647.erdos_647.R3.lean). W13's earlier separate estimates are in [CONSTRUCTIVE_TAIL_AND_PREFIX_COUNTS.md](https://github.com/tharunekam/math-work/blob/79f24703d16d88d8705b0a641f11df443dce4941/research/math-fleet/workers/w13/runs/20261204T0600Z/analysis/CONSTRUCTIVE_TAIL_AND_PREFIX_COUNTS.md).

For an ordinary shift \(d\in D\), the baseline factor \(b_d=d\) divides \(n-d\), since \(d\mid W\). In the extra shift take \(b_e=b\). Each pair has \(4\tau(b_d)>d+2\). For the three extra possibilities the left sides are 20, 64, and 128. Suppose \(p\) exceeds every baseline prime factor, divides \(n-d\), and \((p b_d)^2<n-d\). Since \((p,b_d)=1\), all divisors of \(p b_d\) divide \(n-d\). They lie below its square root, and their complementary divisors lie above it. Thus \(\tau(n-d)\ge2\tau(p b_d)=4\tau(b_d)>d+2\), which is impossible. Fix \(z=X^{1/100}\). For sufficiently large \(X\), every prime \(120<p\le z\) satisfies the size inequality simultaneously at each of the fourteen shifts. Each branch of the screen therefore excludes fourteen distinct residue classes \(n\equiv d\pmod p\) at every such prime. The union has three branches.

## Uniform moment bound

Let \(d_1,\ldots,d_h\) be distinct fixed positive integers. Choose a fixed \(D_0>2h\) larger than every \(d_i\). Let \(\mathcal S\) be the integers \(X<n\le2X\) for which no \(n-d_i\) has a prime divisor in \((D_0,z]\), where \(z=X^{1/100}\). Uniformly for integers \(1\le k\le 2X\),
\[
   \sum_{\substack{n\in\mathcal S\\n>k}} \tau(n-k)^2
       \ll_{D_0,h} X(\log X)^{3-h}. \tag{1}
\]
Increasing \(D_0\) only enlarges the sifted set, so the earlier argument applies with \(D_0=121\) and \(h=14\).

For a positive \(m\), let \(d_4(m)\) count ordered positive quadruples with product \(m\). The prime-power inequality \((a+1)^2\le{a+3\choose3}\), followed by multiplicativity, gives \(\tau(m)^2\le d_4(m)\). Choose a largest entry of a quadruple. The product \(q=abc\) of the other three entries is at most \(m^{3/4}\). Allowing four choices for the position of a largest entry gives, with \(U=(2X)^{3/4}\),
\[
  \sum_{\substack{n\in\mathcal S\\n>k}}\tau(n-k)^2
      \le 4\sum_{abc\le U}\#\{X<n\le2X:n\in\mathcal S,\ n\equiv k\pmod{abc}\}.
\]
The inequality drops the ordering constraints on the three small factors, and each admissible fourth entry is fixed once \(n,a,b,c\) are fixed.

We show that the inner count in a progression of modulus \(q\) is at most
\[
   C_{h,D_0}\frac{X}{q(\log z)^h}\left(\frac{q}{\varphi(q)}\right)^h+O(z^6). \tag{2}
\]
All constants are uniform in \(k,q,X\). Write \(n=k+qj\). For each eligible prime \(D_0<p\le z\) with \(p\nmid q\), exactly \(h\) distinct residues of \(j\) are forbidden. Ignore the primes dividing \(q\). For an eligible squarefree product \(s\) put \(g(s)=h^{\omega(s)}/s\) and \(H(s)=\prod_{p\mid s}h/(p-h)\), with values 1 at \(s=1\). The Chinese remainder theorem gives \(h^{\omega(s)}\) classes for simultaneous hits at all \(p\mid s\).

Choose real weights \(\lambda_s\) on eligible squarefree \(s\le z\), with \(\lambda_1=1\). At a surviving \(j\), the only supporting divisor with simultaneous hits is 1. The square of the weight sum is nonnegative at every other \(j\), so its sum bounds the survivor count. Expanding the square gives
\[
   (X/q)\sum_{s,t}\lambda_s\lambda_t g([s,t])
      +O\!\left(\sum_{s,t}|\lambda_s\lambda_t|h^{\omega([s,t])}\right).
\]
Define \(G=\sum_{\ell\le z}H(\ell)\) over eligible squarefree \(\ell\). Choose the weights by the invertible finite triangular relations
\[
  y_\ell=\sum_{\ell\mid s}g(s)\lambda_s=\mu(\ell)H(\ell)/G .
\]
Then \(\lambda_1=\sum_\ell\mu(\ell)y_\ell=1\). The identity
\[
 g([s,t])=g(s)g(t)\sum_{\ell\mid(s,t)}1/H(\ell)
\]
makes the main quadratic form \(\sum_\ell y_\ell^2/H(\ell)=1/G\). Möbius inversion bounds \(|\lambda_s|\le H(s)/g(s)=\prod_{p\mid s}p/(p-h)\le 2^{\omega(s)}\le s\). Indeed the remaining factor after inversion is \(G^{-1}\sum_{a\le z/s,(a,s)=1}H(a)\le1\). Since \(h^{\omega([s,t])}\le [s,t]\le st\), the entire error is \(O(z^6)\).

To bound \(G\) below, take \(y=z^{1/(8h)}\). Give each squarefree product of eligible primes up to \(y\) probability proportional to \(H(\ell)\). The marginal probability that \(p\) occurs is \(h/p\). Therefore
\[
  \mathbb E(\log\ell)\le h\sum_{p\le y}\frac{\log p}{p}\le 2h\log y=\tfrac14\log z.
\]
For the second inequality take \(N=\lfloor y\rfloor\), use \(\lfloor N/p\rfloor\ge N/(2p)\), and bound \(\sum_{p\le N}\lfloor N/p\rfloor\log p\le\log(N!)\le N\log N\). Markov's inequality puts at least three quarters of the total weight at \(\ell\le z\). Consequently
\[
 G\ge\tfrac34\prod_{D_0<p\le y,\ p\nmid q}(1-h/p)^{-1}
      \gg_{h,D_0}(\log z)^h\left(\frac{\varphi(q)}q\right)^h.
\]
For the product over all \(D_0<p\le y\), Bernoulli's inequality gives \((1-h/p)^{-1}\ge(1-1/p)^{-h}\), and the Euler product over all \(p\le y\) dominates \(\sum_{j\le y}1/j\). Removing the \(p\mid q\) factors costs at most a constant times \((q/\varphi(q))^h\), since \((1-h/p)/(1-1/p)^h=1+O_h(p^{-2})\) with a positive convergent product on \(p>D_0\). This proves (2).

Put \(F(q)=(q/\varphi(q))^h\). Submultiplicativity gives \(F(abc)\le F(a)F(b)F(c)\). Also \(\sum_{a\le U}F(a)/a\ll_h\log(2U)\), by expanding \(F(a)=\prod_{p\mid a}(1+[F(p)-1])\) and using the convergent Euler product \(\prod_p(1+[F(p)-1]/p)\). The main terms of (2) therefore sum to \(O_{D_0,h}(X(\log X)^{3-h})\). The number of triples is at most \(U(1+\log U)^2\), so the errors sum to \(O(X^{3/4+6/100}(\log X)^2)\), smaller than the main bound for every fixed \(h\) and sufficiently large \(X\). This proves (1).

Finally, \(1_{\tau(n-k)>k+2}\le\tau(n-k)^2/(k+2)^2\). Summing (1) over all \(k>T\), with \(\sum_{k>T}(k+2)^{-2}\le1/T\), proves the stated fourteen-shift bound on summing the three branches.

## Consequence under a specified lower count

If a family of actual short-prefix survivors in this screen has size \(L(X,T)\), at least \(L(X,T)-C X/(T(\log X)^{11})\) of its members satisfy every shift, provided the family passes every shift through \(T\). The sufficient inequality \(L(X,T)>C X/(T(\log X)^{11})\) is open. For a fixed fourteen-prime construction with predicted count on the scale \(X/(\log X)^{14}\), the proved late-failure upper bound is smaller by a factor of order \((\log X)^3/T\). Such a lower count by itself says nothing about the untested shifts up to \(T\); the estimate specifies which further comparison a construction needs.

For fixed \(A>0\), the numerical comparison using **this particular bound** cannot succeed asymptotically if \(T=T(X)\to\infty\) and \(T\le(\log X)^A\). W13's arbitrary-fixed-prefix upper bound gives \(L(X,T)=o_B(X/(\log X)^B)\) for every fixed \(B\), by eventually imposing enough initial budgets. Take \(B>11+A\). Thus proceeding past this obstacle needs a sharper estimate for the true intersection, finer conditioning that varies with \(X\), or a direct construction.
