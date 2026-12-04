# The cyclic spacing rows give a bound at every window length

Let S be a cyclic Sidon set of b>=1 residues modulo M. For 1<=L<=M, let H_L be the maximum number of marks in L consecutive residues, so h(L)>=H_L after lifting a maximizing arc into [1,L]. Then

H_L >= min(b, ceil[(bL+binom(b,2))/M]).                      (1)

This is the all-length consequence of the fixed-rank spacing rows in [the companion spacing argument](singer-consecutive-gap-lower.md). It only requires injectivity of the nonzero differences, so it also applies to the Bose–Chowla group of order b²-1.

Write the sorted marks as a_i and extend by a_(i+b)=a_i+M. If H_L=b, the first argument of the minimum already holds. Otherwise 1<=H_L<b. For each of the b starting indices, the forward distance a_(i+H_L)-a_i is at least L: a distance <=L-1 would place H_L+1 marks inside one L-site arc. These b distances are distinct positive integers, and their sum is H_L M by the spacing-row identity. Therefore

H_L M >= L+(L+1)+...+(L+b-1)=bL+binom(b,2).

This proves (1), including b=1 and L=M through the capped case. For L=0 the correct statement is H_0=0. The empty set b=0 is immediate. When L<=M-ceil((b-1)/2), the uncapped numerator inequality also holds in the case H_L=b.

For a prime power b with M=b²-1, the real expression inside the ceiling is

bL/(b²-1)+b/[2(b+1)].

At N_0=(a+1)b-1 for consecutive prime powers a<b with b>=a+2, it exceeds a+1: the previous average falls short by (b-a-1)/(b²-1), which is less than the added term. The cap b is at least a+2, so the certificate gives h(N_0)>=a+2. Across all lengths its real-valued gain over the untrimmed average is below one half. This improves individual integer certificates while leaving long prime-power gaps as an obstacle to a uniform subpolynomial deficit from this bound alone.

Equation (1) is an ordinary proof. The separate Lean strip theorem uses endpoint strips and has gain r(b-r) in the numerator.
