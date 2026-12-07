# Degree-six distinguished-2 free-prime branch: six entire modulo-31 classes excluded

Isolated support for Erdos647.erdos_647, not a root solution. From the earlier q2-distinguished exact structure, let ell and p be distinct primes >13,
r=2(5460p)^(ell-1), n=r+2ell^6-2, with 360360|n. The divisor count is exactly 2ell^6. Since ell is odd and r divisible by 16, n divisible by 16, so 720720|n. For p>13 the prior wheel calculation gives ell=9 mod10, ell^6=1 mod13, and either (ell mod11 in {2,9}, p mod11 in {5,6}) or (ell mod11 in {3,8}, p mod11 in {1,10}). This excludes p=31 and ell=31; ell=19 fails the mod13 condition, so ell>=29. Hence t=ell mod30 is 19 or 29, and a=ell mod31 and b=p mod31 are nonzero.

Fermat's little theorem yields n mod31 = F(t,b,a) where F=(2(5460b)^(t-1)+2a^6-2) mod31. Every reduction of this formula is valid for the indicated units and positive exponents.

Define M=720720*31. The paired sieve asks 2tau(gcd(n-j,M))<=j+2 for all positive j. Since tau(M)=480 the inequality is automatic for j>=958. If n mod31 differs from j mod31, gcd(n-j,M)=gcd(j,720720); otherwise it equals 31*gcd(j,720720). The two independent replays verify the baseline at all 957 necessary shifts and the exact forbidden n mod31 set
B={1,2,3,4,5,6,8,9,10,12,16,18,20,24}.
For each forbidden residue the first violating shift j is precisely the residue itself, and j divides 720720. The replay gives 2tau(31j) respectively 4,8,8,12,8,16,16,12,16,24,20,24,24,32, all strictly greater than j+2. Since (31j)^2<n-j and 31j divides n-j, the paired-divisor theorem (previous verified Mod17BranchPrime.lean) gives actual tau(n-j)>=2tau(31j)>j+2. In particular j<2ell^6-2, so the obstruction is an actual successor r<n-j<n, and if r is a strict record the next strict record occurs at or before n-j.

The exhaustive table of F has two sets of rows for which every a=1..30 is rejected:
- t=19: b in {1,5,6,8,9,14,17,22,23,25,26,30};
- t=29: b in {1,8,9,22,23,30}.
Consequently every free prime p in the six common residue classes mod31 is excluded uniformly in ell, including p=23 and p=71; the six additional classes are excluded when ell=19 mod30. This is unconditional, not an assumption on cofactor primality. Exactly 324 of 900 triples in the t=19 layer and 420 of 900 in the t=29 layer pass the all-shift paired sieve, a total of 744/1800. All 1056 excluded triples give actual strict successor excess, without assuming r is a strict record.

Exact limit: every one of the 744 passing triples (t,b,a) is realized by infinitely many actual prime parameter pairs with wheel-compatible n. Choose any prime p>13 with p=b mod31 and p=5 mod11 (CRT and Dirichlet). Choose ell prime with ell=t mod30, ell=a mod31, ell=2 mod11, ell=1 mod13. All four moduli are pairwise coprime, and each residue is a unit. CRT and Dirichlet produce infinitely many such ell distinct from p. The wheel holds by the exact prior congruences; every shift in the M-paired sieve passes by the table. This does not give any actual Good endpoint. It shows that this particular local test cannot eliminate the remaining triples. The ordinary proof uses only the displayed finite calculations, Fermat, CRT, Dirichlet for realization, and the verified divisor pairing inequality. The Lean source contains finite table and divisor-margin drafts only; the symbolic Fermat and packing bridge remains to be integrated. No root or official checker acceptance.

Next: combine these exact constraints with mod17 and mod19 actual prime cofactor restrictions for the free-prime family, and seek a global obstruction or actual witness beyond finite sieves. Preserve W49's registered generation and W13's principal state. No prior interval scans were repeated.
