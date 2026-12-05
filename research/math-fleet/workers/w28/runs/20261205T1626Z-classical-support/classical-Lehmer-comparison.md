# The classical equation behind the unit defect

Every positive solution of 4φ(m)=3m+1 satisfies φ(m)/m>3/4, so 3 cannot divide m. Then n=3m has 2φ(n)=n+1. Conversely, any multiple n of 3 with 2φ(n)=n+1 has gcd(n,φ(n))=1. If p² divides n then p divides both n and φ(n), which is impossible. Thus 3 divides n exactly once. Dividing n by 3 recovers m and gives the stated equation by multiplicativity. In particular ω(n)=1+ω(m), and ω(n+1)=ω(3m+1).

## Earlier results and their scope

The seven positive m in the factor-count packet are the seven multiples of 3 in the classical list after division by 3. Lehmer's 1932 paper covers n with fewer than seven distinct prime factors. Erick Wong's 1997 thesis, printed pp. 26–27, also rules out additional n with seven distinct prime factors. This covers every m in the six-prime-factor packet. [Lehmer](https://doi.org/10.1090/S0002-9904-1932-05521-5) · [Wong](https://www.collectionscanada.gc.ca/obj/s4/f2/dsk2/ftp04/mq24272.pdf) · [OEIS A050474](https://oeis.org/A050474)

Deep Bhattacharjee's 2026 preprint, Theorem 1.4, reports the companion classification through eight prime factors of n. Theorem 1.7, §7.3 and Table 9 give the complete closure of the classical examples under adjoining one or two primes, including the pair 353 and 929. In the component beginning at n=3 this is exactly the w28 graph beginning at m=1. The working report on Erdős 828 also gives the two-prime factorization. Our computations independently reproduce these particular results. The eight-factor computation of the preprint was outside our verification. [Preprint](https://hexagonmath.org/pdf/2610.00454v2) · [Erdős 828 working report](https://www.erdosproblemaday.com/report/828)

The prime 83,623,937 used in the last ordinary witness also occurs in MattGaiser's canonical solution of OEIS A258454. The composite cototient square bound used in the neutral-cofactor argument is classical and was formalized upstream by @ehsanmok. [A258454 PR](https://github.com/lefttosolve2/open-math-agents/pull/32385) · [Totient Function, eq. 19](https://mathworld.wolfram.com/TotientFunction.html) · [A053194 child](https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a053194.R1.H1.lean)

Our separate fixed-support estimates bound the prime factors of n+1 with no bound on the number of prime factors of n. The cited factor-count results address ω(n). We have not established priority for the estimates on ω(n+1). The derivative question in Erdős 50 remains open.
