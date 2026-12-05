# Excluding the Fermat prime 65537 from exact three-prime support

**Theorem.** There are no positive integers m,T,b,c and odd prime r distinct from F=65537 for which

    4φ(m) = 3m+1 = 2^T F^b r^c.

Together with the independent exclusions for 5, 17 and 257, this rules out a Fermat prime as the smaller odd prime of any exact three-prime support at defect one. The bound min(F,r)≤2^36 in the general Fermat-support result supplies this last deduction. The argument below concerns the stated defect-one equation at 3/4.

## A uniform bound for the second odd prime

Put N=3m+1. The equation gives gcd(m,φ(m))=1 and gcd(m,N)=1. Hence m is squarefree and excludes F and r. Its totient ratio is ρ(m)=3/4+1/(4m), which excludes both 2 and 3 as prime divisors. Also r≠3 since N≡1 (mod 3). Since m>2, the evenness of φ(m) gives N≥8Fr. Each p|m has p−1|φ(m), hence p−1=2^a F^e r^f, with a≥1 and e,f≥0.

If e=f=0 then a is a power of two. Taking all Fermat numbers other than 3 and F, including any composite ones, bounds the product of these Euler factors below by (3/4)F/(F−1). Indeed the product of (1+2^(−2^j))^(−1) over j≥1 is 3/4 by telescoping the finite products; removing the F term divides by (1−1/F).

For e≥1, f=0, primality forces a+e even by reduction modulo 3. Summing 1/(p−1) over this parity condition gives (2F+1)/[3(F²−1)]. In this particular support we can subtract four further terms with e=1 and a=1,3,5,7. Their respective successors 1+2^a F are divisible by 5,17,5,7, with each divisor strictly smaller than the successor. Denote the sharpened bound by L. For f≥1 at most one parity of a is possible. Its geometric mass is at most 2/3, giving the upper bound B=2F/[3(F−1)(r−1)]. For r≡1 (mod 3), parity is determined by e, and summing that parity exactly gives B=F(F+2)/[3(F²−1)(r−1)].

Consequently ρ(m)≥(3/4)F/(F−1)·(1−L−B), using ∏(1−x)≥1−Σx. Since ρ(m)=(3/4)(1+1/(N−1)), a necessary inequality is

    F/(F−1)·(1/F−L−B) − 1/(8Fr−1) ≤ 0.

The left side increases with r in each bound. For general r its value at 44000 is 57093174680717839220897/857129271709298358106397343744. For r≡1 (mod 3) its value at 22000 is 26780955657038262973/405828499535360523761614848. Hence r<44000, and r<22000 in the latter class. There are 3,523 primes to check.

## A finite interval certificate across all exponents

The companion fermat65537-certificate.py uses integer and rational arithmetic. For a trial base r, it covers every possible prime successor p=d+1 for d=2^a F^e r^f. Summing 1/d over all triples gives Fr/[(F−1)(r−1)]. At integer scale S=10^19 it rounds that total up and subtracts floor(S/d) for every d through an explicit cutoff. This leaves an upper bound for the full reciprocal mass beyond the cutoff. A small divisor or a failed base-two Fermat congruence discards a proven composite successor. Every prime passes these tests. Composite survivors are harmless extra choices. The program excludes 3,F,r and rounds up S/p for each retained p above the branching limit. Smaller retained candidates are handled individually, tracking all possibilities. This overestimate applies whether the exponents T,b,c are small or arbitrarily large.

At each branch let D be the product of the selected candidates, A the product of their predecessors, and R/S an upper bound for the total reciprocal mass of undecided and unlisted candidates. For a branch corresponding to an actual m, the product A/D is its selected Euler product and D divides m. Set M=max(D,ceil((8Fr−1)/3)). The remaining factors give

    (A/D)(1−R/S) ≤ φ(m)/m ≤ A/D,
    3/4 < φ(m)/m ≤ 3/4+1/(4M).

Thus either A/D≤3/4 or (A/D)(1−R/S)>3/4+1/(4M) rules out that branch. All comparisons are by cross multiplication of integers.

The first pass takes d≤10^10 and branches up to p=2,000,000. After 21,838 nodes the remaining bases are 7,16447,16603,32771,32789,33191,35111. Restricting the first pass to the first undecided leaf for each such base preserves all discarded-base conclusions. For the six larger bases a full second pass with d≤10^15 and branching through p=10^14 eliminates every branch in 72 nodes altogether.

## The case r=7

With d≤10^15 and branching through p=10^7, exactly two prefixes survive. The first contains 5,17,257,114689,268913,614657,1075649,7340033,9834497. The second contains 5,17,257,114689,268913,614657,917519,9834497. Both omit 29. Thus a solution would have 5,17,114689,268913,614657 dividing m and 29 coprime to m.

For each of the five forced primes the table gives a primitive root g and the respective discrete logarithms of 2,F,7. The companion code verifies primality by trial division, the order of g by factoring p−1, and each modular power.

| p | g | log 2 | log F | log 7 | number of exponent triples mod 28 remaining after this row |
|---|---|---|---|---|---|
| 5 | 2 | 1 | 1 | 1 | 5,488 |
| 17 | 3 | 14 | 14 | 11 | 1,372 |
| 114689 | 3 | 68922 | 104749 | 9940 | 49 |
| 268913 | 3 | 195602 | 17760 | 193104 | 7 |
| 614657 | 3 | 91568 | 443805 | 47360 | 1 |

Each p divides N−1. The dot product of its logarithm row with (T,b,c) is zero modulo p−1 and hence modulo gcd(28,p−1). Starting with every one of the 28³ residue triples, these necessary congruences leave only (0,0,0). Therefore 28 divides each exponent. Fermat's little theorem now gives N≡1 (mod 29) as 29 is coprime to all three bases. This forces 29|m since N−1=3m, contradicting both surviving prefixes.
