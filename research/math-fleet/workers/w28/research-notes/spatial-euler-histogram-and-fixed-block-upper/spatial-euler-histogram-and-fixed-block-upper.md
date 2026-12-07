# Spatial Euler histograms in nearly linear bit complexity and the fixed-block upper bound

For the ordinary independent Euler bits write \(Z=\sum_p B_pw(p)\), \(w(p)=\log(p/(p-1))\), \(R=e^{-Z}\). At every dyadic physical scale \(Y=2^j\) a single nonnegative rational histogram computable in \(Y(\log Y)^{O(1)}\) bit operations and space approximates the full law simultaneously at all centers. It gives an equivalent deterministic test for a derivative, including at any fixed rational ratio. This is a numerical and representation result, not a proof of the all-point derivative conjecture.

## A uniform unconditional coupling

For \(j\ge2\), set \(P=Yj^2,\ G=Yj,\ k=\max(1,\lfloor\log_2 j\rfloor),\ L=\lceil8j/k\rceil\). Replace \(w(p)\) for \(p\le P\) by \(a_p/G\), where \(a_p=\lfloor G\ell_p\rfloor\) and \(\ell_p\le w(p)\) is rational with error at most \(1/G\). To obtain \(\ell_p\), take the first \(\lceil\log_2(4G)\rceil+1\) or the binary digit length of \(4G\) terms in \(2\sum_{n\ge0}t^{2n+1}/(2n+1)\) with \(t=1/(2p-1)\le1/3\). Its geometric remainder is below \(1/G\). This specifies a computable rounding even if an exact transcendental floor were hard to decide. For \(p>G+1\), \(w(p)<1/G\), so its code is zero without computation. Let \(Z^*=\sum_{p\le P} B_p a_p/G\).

Let \(N_P=\sum_{p\le P}B_p,\ s=\max(2,\lfloor j/k^3\rfloor)\). For all \(j\) its upper tail has the computable rational bound
\[
 \Pr(N_P>L)\le b_j=s^{-(L+1)}\prod_{p\le P}(1+(s-1)/p).
\]
Mertens yields \(\log\prod(1+(s-1)/p)=O(s\log j)\), whereas \((L+1)\log s=(8\log2+o(1))j\). Hence \(b_j\le Y^{-6}\) eventually. The omitted ordinary tail \(T=Z-Z_P\) satisfies \(E e^{PT}\le e^2\): \(Pw(p)\le1\) for \(p>P\), \(e^{Pw(p)}-1\le2P/(p-1)\), and \(\sum_{n>P}1/[n(n-1)]=1/P\). Thus \(\Pr(T>4j/P)\le8Y^{-4}\). On the companion event
\[
                 0\le Z-Z^*\le r_j=2L/G+4j/P=o(1/Y).
\]
The failed mass is bounded by \(e_j=\min(1,b_j+8Y^{-4})=o(1/Y)\). These statements do not require a density estimate at the center or any truncation of a conditional law.

## Exact arithmetic histogram

The rational generating polynomial of \(GZ^*\) is \(\prod_{p:a_p>0}[(1-1/p)+z^{a_p}/p]\). Its total degree \(D=\sum a_p\ll G\log j\) by Mertens. Only primes up to \(G+1\) enter. Choose \(M=2^{6j}\). Round every leaf coefficient down to an integer multiple of \(1/M\), and combine in a balanced product tree. At each node take the exact convolution, then round all its coefficients down to that same lattice. The output \(\widehat\mu_j\) is dominated coefficientwise by the exact law of \(Z^*\). Its lost total mass \(u_j\) is bounded by the sum of all leaf and internal output lengths divided by \(M\): when subprobability factors lose masses \(\epsilon_1,\epsilon_2\), their product loses at most their sum before rounding. At any fixed tree level the degrees sum to at most \(D\); the entire sum of lengths is \(O(m+D\log(2m))\) for \(m\) leaves. Thus \(u_j=o(1/Y)\); its exact value is \(1-\sum\widehat\mu_j\).

For a bounded interval \([a,b]\), to avoid boundary ambiguity use the closed upper comparison and an inner set with strictly interior endpoints if desired. The coupling gives
\[
 \widehat\mu_j([a,b-r_j])-e_j
 \ \le\ \Pr(a\le Z\le b)\
 \le\ \widehat\mu_j([a-r_j,b])+u_j+e_j ,
\]
with an empty inner interval interpreted as zero. Analogous endpoint choices follow from the same coupling. The bounds, uniformly available at every center, are distinct from the raw lower histogram coefficients, which compare directly with the rounded variable only.

The polynomial arithmetic can be performed in \(Y(\log Y)^{O(1)}\) bit time and space. Pack each polynomial's nonnegative integer coefficients in binary base exceeding \(M^2\); the raw convolution coefficients are \(\le M^2\), since each total coefficient sum is at most \(M\). Ordinary integer multiplication then computes the exact polynomial convolution without carries. Use quasilinear bit multiplication, linear scanning for packing and unpacking, and division by \(M\) by shifting. At each level the total encoded length is \(O((D+m)\log M)\). Prime sieving up to \(P\), rational log truncations per needed prime, and optionally the rational product in the tail certificate also take \(Y(\log Y)^{O(1)}\) bit operations (balanced multiplication suffices for the latter). The output has all bins across the full range; no enumeration of the \(2^{\pi(P)}\) masks is required.

## Derivative criterion

At a specified \(y\) take grid centers \(y_j\) with \(|y_j-y|=o(1/Y)\). For a rational ratio \(x\), obtain \(y_j\) for \(y=-\log x\) by the same rational series or by first range-reducing with powers of two to \([1/2,1]\). Then the log CDF has finite derivative \(d\ge0\) at \(y\) if and only if, for every fixed bounded interval \(I\) with rational endpoints and positive length,
\[
                 Y\,\widehat\mu_j(y_j+I/Y)\longrightarrow d|I|.
\]
In the forward direction apply the coupling with fixed endpoint strips and let their width in scaled coordinates go to zero after \(j\to\infty\). In reverse apply the same sandwich with slightly smaller and larger rational intervals: the numerical and coupling losses are \(o(1/Y)\). This gives convergence of the dyadic full-law interval masses to those of \(d\) times length. For arbitrary intermediate \(h\) the quantities \(h2^j\) range in \([1/2,1]\) on choosing the appropriate dyad. A finite rational grid squeezes the one-sided masses uniformly there, as the limiting interval data are continuous. This proves the ordinary two-sided derivative. One may use half-open conventions throughout by the same endpoint strips. In ratio coordinates \(F'(x)=d/x\). Computing selected finite histograms gives an arithmetic test, with no inference of convergence from finitely many observed rows.

## Polynomial mixture upper bound for fixed prime bands

Assume now a finite positive derivative and fix \(k\) separated exponent bands \((a_i,b_i)\subset(30/43,1)\), with complement consisting of all other prefix bits. For this fixed block partition the posterior is TV-approximable by products across blocks mixed with
\[
                      K(Y)\le Y^{\sum_i(1-a_i)+o(1)}
\]
components. Dependence inside a named band or the complement is allowed. Let \(s_Y\to\infty\) grow arbitrarily slowly, with \(\log s_Y=o(\log Y)\). Round each whole band sum down to a multiple of \(1/(Ys_Y)\), and use these rounded sums plus the exact complement sum, including its independent omitted infinite tail, to test the hit. The two hit events disagree only if the full sum belongs to \(k/(Ys_Y)\) endpoint strips. Differentiation bounds the probability by \(o(1/Y)\), by first comparing with fixed-width scaled strips. Thus the conditioned prefix laws agree up to \(o(1)\) TV.

Now censor to at most \(s_Y\) marks in each named band. At a candidate this costs \(o(1)\) posterior probability by tightness of the fixed simultaneous Poisson band counts in W28 e342fdcc071b376ce7fb7de46fe0d52f93bb8415; the TV comparison transfers this to the rounded hit. Each retained block sum then takes \(O(1+s_Y^2Y^{1-a_i})\) codes, since \(w(p)\ll Y^{-a_i}\). Given the vector of these codes and the within-block censors, ordinary independence leaves the \(k\) named block laws independent, with the complement reweighted only by its own probability of the translated full hit. Hence their mixture over the retained code vectors equals this approximate posterior. For a fixed singleton sector one can instead use complete mark identities in selected blocks, giving exponents \(\min(b_i,1-a_i)\) per block when its positive sector mass is known. This upper for a fixed partition and the W28 lower \(K\gg Y^{\sum(1+a_i-2b_i)-(1-\min a_i)}\) at vanishing error are compatible. The upper does not give a polynomial list or a fully independent-bit representation; see the explicit modal reduction 2198cee421150e048a28cd31e60a9781e21446e2.

Run node verify.cjs. The replay exactly enumerates one small rounded prefix to verify coefficient domination, then records entire-grid numerical losses and selected finite log-window data at the rational centers \(3/4,5/8\). The displayed sampled masses are lower sums for the rounded law, not certified equalities with the unrounded law.
