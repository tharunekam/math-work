# Exponent bounds for three-prime hyperperfect numbers

Private literature comparison, 3 December 2026.

For odd \(k\ge3\), write \(k\sigma(n)=(k+1)n+k-1\) and \(n=p^a r^b q^e\), with three distinct primes, \(p<r\), and positive even \(a,b\). I found no published theorem in the sources examined giving **\(e\in\{1,5,9\}\), \(a,b\le16\), or \(b\le2a+2\) when \(e=1\)** for every such \(k\). The component identity used to prove these restrictions has an exact published antecedent. Priority for the three restrictions remains undetermined.

## The component identity already appears in Cohen

Graeme L. Cohen (1983), in the proof of Theorem 2 on p. 127, takes \(n=ms^d\), \(s\nmid m\), and \(x\sigma(n)=yn+z\). He writes

\[
s^d\bigl(xs\sigma(m)-yms+ym\bigr)=x\sigma(m)+z(s-1).
\]

Setting \((x,y,z)=(k,k+1,k-1)\) gives precisely the component identity used in the exponent arguments. The typeset page confirms the factor \(s\) in \(xs\sigma(m)\), which is missing in an online text extraction. Cohen selects the largest prime-power component for his theorem. The identity is algebraically valid for any component. [Cohen, pp. 127–128](https://doi.org/10.1017/S1446788700019819)

Cohen's Theorem 2 bounds solutions that are nonprimitive relative to \(y/x\), with an additional exception. Every hyperperfect solution here is primitive relative to \((k+1)/k\). Indeed, Cohen's preceding formula gives \(k\sigma(n/s)-(k+1)n/s=(k-1-k\sigma(m))/s<0\) for every prime \(s\mid n\), and abundancy increases under divisibility. His Theorem 3 does apply and bounds the largest component by \(s^d<(ym/2)^2\). Its right side still contains the other two prime powers and the index through \(y=k+1\). It supplies no stated absolute cutoff for any of \(e,a,b\) or ordered inequality \(b\le2a+2\). [Cohen, Lemma 1 and Theorems 2–3](https://doi.org/10.1017/S1446788700019819)

## Other primary sources

| Source | Comparison with the three exponent restrictions |
|---|---|
| Minoli, 1980 and 1981 | The 1980 paper explicitly limits its analysis to two distinct primes on p. 640. Theorem 6, p. 644, bounds the exponent of the larger prime using \(k\sigma(p^a)+(r-1)(k-1)\), the two-prime precursor of Cohen's calculation. The 1981 Proposition 8 bounds an exponent in the two-prime class \(p^\alpha q\). Proposition 9 gives a formula for a largest prime of exponent one given the other powers, including for more than two primes. The three-prime exponent bounds under review are absent. [1980 paper](https://doi.org/10.1090/S0025-5718-1980-0559206-9) · [1981 paper, pp. 12–13](https://www.fq.math.ca/Scanned/19-1/minoli.pdf) |
| H. J. J. te Riele, 1980–1984, and J. S. McCranie, 2000 | Te Riele constructs three-prime examples. His 1984 §3 classifies \(p^\alpha q\), and p. 50 explicitly identifies the general three-prime exponent case as beyond that classification. McCranie's Theorem 1 constructs odd-index \(p^2q\) solutions. His Conjecture 1 proposes their exhaustion. His §4 search for three-prime solutions is bounded. [Te Riele, 1980 preprint](https://ir.cwi.nl/pub/8981/8981D.pdf) · [Te Riele, 1984](https://www.fq.math.ca/Scanned/22-1/teriele.pdf) · [McCranie, §§3–4](https://cs.uwaterloo.ca/journals/JIS/VOL3/mccranie.html) |
| Beck and Najar, 1985 | Their Theorem 3 gives an odd prime with odd exponent for ordinary hyperperfect numbers of odd index. Their Theorem 4 uses the unitary divisor sum. The latter's component inequality does not transfer to positive even ordinary exponents. [Original paper, §§1–2](https://www.mathstat.dal.ca/FQ/Scanned/23-3/beck.pdf) |
| M. A. Alekseyev, 2026, v2 | Section 3.1 treats exact completion by a prime power for the general inhomogeneous equation after choosing a cofactor. Section 3.2 uses geometric-sum upper bounds, and §5.2 searches specified hyperperfect indices. Exhaustiveness is for an input size bound \(U\). Its prime-power shortcut gives a precise algebraic overlap without the three uniform constants. [Original preprint](https://arxiv.org/html/2601.17832v2) |

A related method already appears in Artuhov's 1973 §§9–10. He uses the even denominator of a limiting product to prove finiteness for odd integers with fixed prime count and prescribed \(\sigma(n)/n\). Here the ratio is \((k+1)/k+(k-1)/(kn)\), which varies even at fixed \(k\). Shnoudi's 2026 author overview reports explicit prime-power bounds in a different inhomogeneous problem, \(N b^2-(N-1)\sigma(b^2)=1\). The hyperperfect equation instead has full-number defect \(1-k\) and an odd Euler exponent. Neither source states the three restrictions above. [Artuhov, §§9–10](https://matwbn.icm.edu.pl/ksiazki/aa/aa23/aa2332.pdf) · [Shnoudi, §§3–4](https://www.academia.edu/179631267/On_the_Almost_Perfect_Number_Conjecture_Overview_of_the_Project)

The search included ordinary hyperperfect papers and general results on shifted divisor sums, primitive rational abundance, and finiteness with bounded prime count. Minoli's 1980 publisher record and a transcript of his published paper were available. Cohen's identity was checked against the journal scan. This comparison establishes antecedents and records the limits of the search. [Minoli's paper transcript](https://studyres.com/doc/12908096/issues-in-nonlinear-hyperperf-ect-numbers)
