# Primary-source locus and the growth rate

The coauthor's public research page lists the article and links its local copy. The public repository is `Ramare-Olivier/ramare-olivier.github.io`, path `Maths/granvilleramare.pdf`, Git blob `220fea376ee12008f6628d3d93c929250eed5ee1`. The 380,350 PDF bytes have SHA-256 `998c2c9f27b6aff2ea97e287be2edae2329672ee56f606eeb10a75727e61bb91`. Pages 5, 6 and 18 were rendered from those bytes and inspected. https://ramare-olivier.github.io/Maths/granvilleramare.pdf

Page 18 states Lemma 5.1 with $J\ge1$, $y\le x^{1/J}$, and an absolute exponent constant after fixing $J,\varepsilon$. The first error saves $y^{-c(\log y/\log x)^2}$ relative to $y$, which is essential to the scale in (1). Page 6 states Theorem 9′ for the low frequencies. The theorem uses in addition only the classical strong prime number theorem, which is also stated with a stronger remainder in the introduction of Liu–Wu–Yang, *A variant of the prime number theorem*. https://arxiv.org/pdf/2105.10844

There is an independent intermediate growth estimate if one substitutes the article's explicit Corollary 2 for Lemma 5.1. For $y\le x^{3/5}/5$, its smallest index $r\ge1$ satisfies $1+(r+2^{-r})/2\ge\log x/\log y$. The upper bound for each prefix sum with von Mangoldt weight is
\[
            (50/3)y^{1-1/2^{r+3}}(\log(16y))^{11/4}.
\]
This is Corollary 2, author PDF p. 6, with equation (1) at the bottom of p. 5. For fixed $0<\eta<1/\log4$, it gives $o(y)$ uniformly if $x\ge y^2$ and $\log x\le (1/\log4-\eta)\log y\log\log y$. Indeed $r\le\lceil2\log x/\log y\rceil$ implies $2^{r+3}\le16(\log y)^{1-\eta\log4}$. For an arbitrary fixed band one can subtract two such prefix estimates or treat it as a single dyadic prefix, retaining a little margin in $\eta$. For intermediate $y^{6/5}\le x\le y^2$ the fixed-polynomial derivative estimate in the archived polynomial-range proof applies. The low frequencies are as in PRIME_SUPPORT.md. This independently proves the same prime-separation conclusion throughout that smaller, explicitly parametrized range. The main theorem uses the stronger Lemma 5.1.

Babu and Sankaranarayanan's primary 2022 paper, p. 2 Theorems B and C, independently reproduces Corollary 2 and Theorem 9′. The primary Granville–Ramaré theorem on p. 5 includes the factor $(\log(16y))^{11/4}$, which is absent in the 2022 paper's Theorem A. The argument here uses no version of the latter theorem. https://doi.org/10.1007/s13226-021-00003-0

The original 1979 paper records the question about equality of the sets of prime factors on p. 78 adjacent to, but distinct from, a question about one block avoiding a prime band. The November 2026 revision by van Doorn and Tang studies that one-block problem. Its Theorem 1.1 does not constrain a second arbitrary block. No assertion about priority among all publications is made. https://static.renyi.hu/~p_erdos/1979-23.pdf https://arxiv.org/abs/2606.19863
