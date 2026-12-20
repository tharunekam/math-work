# A larger zero prefix in the Ford–Green–Konyagin–Maynard–Tao sieve

Fix A>0. For every sufficiently large X, every admissible set of at most (log X)^A marks in [1,H] can be prescribed as the exact survivors, where
```
H = floor(c_A X log X log₃X/log₂X).
```
One may also withhold at most (log X)^A labels, all exceeding C_A log X log₃X/log₂X. Here c_A>0 may be taken sufficiently small and C_A sufficiently large. Admissibility is required only at the available primes. This section extends the logarithmic exponents and permissible withheld set in François Brunel's prior FGKMT-scale protected-set transfer, using that proof after increasing the lower endpoint of the medium-prime range. Brunel's stated theorem already gives (log X)^17 marks at this height. The separate Rankin-height result covers omitted small primes under its Euler-product hypothesis.

## Varying the fixed exponent in the seed

Use the notation of *Long gaps between primes*, arXiv v3, Sections 3, 4 and 6. Write L=log x and take b=max(20,A+6). Use the random-row range L^b<s≤z in place of (3.3), with z=x^(log₃x/(4log₂x)); P=(x/2,x] and Q=(x,y] are unchanged. Theorem 5 takes the parameter y of (3.1), the two sets P,Q, and the admissible shifts and weights; the medium-prime set is absent from its hypotheses. The proof parameter u=u(r) there depends only on r=floor(L^(1/5)).

The independent random class at each retained medium prime has density product σ=∏(1−1/s). The Mertens calculation before (6.11) has log(L^b)=b log₂x in its numerator. For y=c x L log₃x/log₂x one now has
```
σ y = (1+O_b((log₂x)^(−10)))·4bc x log₂x.
```
Replacing the original small c by (20/b)c₀ restores the original leading value in (6.11). Also σ^(−O(r))=x^o(1). The proof of Lemma 6.1 compares survival of t≤L distinct values to σ^t: at most O(t²L) medium primes divide pair differences, with relative per-prime loss bounded by O(t/s), while the ordinary product-error sum is O(t² Σ s⁻²). Raising the lower endpoint retains the original O(L⁻¹⁶) relative error or improves it. Formula (6.13) now has 4bc in place of 80c. The conditional second-moment computations in Lemmas 6.2–6.3 use σ explicitly, the correlation bound and (6.4)–(6.10); their comparison errors at colliding tuples still absorb σ^(−O(r))=x^o(1). The final degree parameter is u x/(2σ y), so taking c=(20/b)c₀ puts it back in the range required in (4.19). The small-codegree argument depends only on P and distinct Q vertices. Corollary 4 therefore bounds the uncovered prime vertices by O_b(x/L) with the same number of covering rounds. Section 3 assigns zero to every prime through L^b and every z<p≤x/2. Its proof that the residual nonprimes are z-smooth still holds, since the zero prefix has only grown and y/x=o(L). The original smooth-number estimate Ψ(y,z)=o(x/L) is unchanged. As in Section 3, O_b(x/L) leftover sites can be assigned distinct larger primes up to C_b x, for fixed C_b, completing the whole seed interval (x,y].

## Transfer to protected sites

This is Brunel's transfer with the enlarged zero prefix. Take H≤y/3 and k=|D|≪_A L^A, and let w=L/5. Withheld primes are assumed larger than 2y/x and can be omitted when choosing the small modulus. Choose t to avoid hitting any of t+D with class zero at all available p≤w. CRT gives a progression with step W≤exp((1+o(1))w) and N≫x^(3/4) representatives in [x,2y/3]. Thus t+[1,H] lies in the seed interval. At a withheld p≤w where no restriction was imposed the statement about available small primes remains valid.

At each originally assigned p>L^b erase its row if it meets t+D. Among the progression shifts this event has probability at most k(1/p+1/N); W has no prime divisor above w. The number of damaged positions is at most H/p+1. The total expectation is bounded by a constant times
```
k [ H/L^b + log log(C_b x) + (H log log(C_b x)+C_b x)/N ] = o(x/L).
```
Also erase every withheld seed label above L^b regardless of hits. Their total charge is O(L^A(H/L^b+1))=o(x/L). Fix an admissible shift with damage no greater than the expectation. Delete any row at an intermediate available prime meeting t+D, and delete the remaining withheld rows. Every erased zero row at p≤L^b now has p>2y/x: available primes there that meet a mark have p>w>2y/x, and withheld primes satisfy the threshold by assumption.

If an extra damaged integer m was not charged above, it lost coverage at one of those intermediate zero rows, so its corresponding p divides m. If m is not z-smooth choose a prime factor q>z. For q≤x/2, its old zero row either still covers m or was included in the high-label charge. For q>x/2 the cofactor m/q≤2y/x<p, contradicting p|m, since p<q. Thus at most Ψ(y,z)+o(x/L)=o(x/L) unwanted locations remain in the translated interval. Each large reserve prime q∈(C_b x,2C_b x] rules out a mark on assigning the class of an unwanted site only if it divides their nonzero difference; since H<(C_b x)², each mark forbids at most one reserve label per site. The upper band has order x/L labels, and the total already forbidden or needed is o(x/L), including the polynomial-logarithmic amounts of marks and withheld labels. Distinct assignment and refilling unused available rows conclude the proof. Take x a sufficiently small fixed multiple of the final cutoff X and translate back.

The mechanism and stronger published height for bounded mark exponents are credited to [Brunel, *Prescribing the exact uncovered set at the large-gap scale*](https://github.com/francoisbrunel/open-math-agents/blob/12a9f5d8f7fd3a39b7e3fafe4c5c168491243bb2/research/erdos687/couverture_par_echelles_687.tex#L8990). The normalized constants and correlation estimates above use [Ford, Green, Konyagin, Maynard and Tao, *Long gaps between primes*, §§3,4,6](https://arxiv.org/pdf/1412.5029). The final repair agrees with the distinct-prime argument in Banks–Freiberg–Maynard, Lemma 5.1. This is a manuscript deduction, with no claim of a new unrestricted lower bound for Y(X).
