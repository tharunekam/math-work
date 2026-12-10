# Automatic elimination for independent prime-power period groups

**New theorem (fixed-progression admissibility, not the full Hou–Zeng conjecture).** Let M be any positive even modulus, R any residue, and P_p the exact Fibonacci matrix order modulo an odd prime p | M. Suppose every p with R nonzero modulo p has P_p dividing 6 or 6*ell^3 for some prime ell >= 5 (the ell can vary with p). Then the progression R mod M contains infinitely many integers represented as an odd prime plus a positive Fibonacci number plus a Catalan number. There is no limit on the number of nonzero-residue coordinates or of independent extra primes, and no condition on periods of zero-residue coordinates. This extends generation 39 from extra prime first powers to cubes, including squares, with no excluded small primes.

This is a deduction from the exact matrix gcd identity in generation 39, the same-parity two-hit bound, and the previously established two-coordinate Catalan support theorem. No independent analytical review or Lean verification has yet been performed for the new deduction.

## 1. Capacity by exact extra-prime exponent

Fix ell >= 5 and put q=ell^j for j=1,2,3, v=q-q/ell. Let h_j count the distinct nonzero-residue coordinates whose periods divide 6q but do not divide 6q/ell. These periods have exact ell-exponent j. The case p=5 is excluded because its matrix order is 20, which does not divide 6*ell^3. All other such p are split primes for X^2-X-1: if nonsplit, an eigenvalue alpha satisfies alpha^(p+1)=-1 by Frobenius. But its order divides 6q, whose 2-adic valuation is one, and p+1 is even, so alpha^(p+1) has odd order. This contradicts order two of -1. Hence P_p divides p-1. In particular p=2kq+1 for an integer k>=1, and the quadratic reciprocity criterion for 5 gives p mod 5 in {1,4}.

Write G(n)=gcd(F_n,F_(n+1)-1). Every coordinate in this group divides G(6q) but not G(6q/ell). Since G(d)|G(n) for d|n (A^n-I is a matrix multiple of A^d-I), their distinct-prime product divides the integer

    Q(q)=G(6q)/G(6q/ell)=L_(3q)/L_(3q/ell).

The second equality is the generation 39 gcd identity. Because both indices are odd, Binet's formula with phi=(1+sqrt(5))/2 gives

    Q(q) = phi^(3v) * (1-phi^(-6q))/(1-phi^(-6q/ell))
         < 2*(13/8)^(3v).

This quotient, rather than G(6q) itself, charges only the new exponent level. For the nonzero-residue core P_p|6, G(6)=4 excludes every odd coordinate.

## 2. Whole-group averaging

Fix any unit u0 modulo 6 and a multiplier m in {3,6} for odd R, or in {1,2} for even R. Choose u uniformly from the units modulo 6*ell^3 that reduce to u0 modulo 6. At level j the induced fiber modulo 6q has exactly v units, each equally likely (CRT and uniform projection). Multiplication by m sends these v units to distinct indices modulo P_p: equality would force equality modulo q since q divides P_p and gcd(m,q)=1. Parity is fixed because all units are odd. In the split field, the same-parity Binet equation for a prescribed residue is quadratic in alpha^s and thus has at most two solutions among distinct indices modulo P_p (on fixed parity beta^s=(-1)^s/alpha^s, so distinct indices modulo P_p have distinct alpha^s). Therefore the expected total number of hits in this group is at most

    S_ell = sum_(j=1)^3 2*h_j/(ell^j-ell^(j-1)).

If S_ell<1, some unit hits no coordinate; if S_ell<2, some unit hits at most one. The result is uniform in u0, m and R. It also applies if some levels are absent. Independent ell-groups can be combined by CRT, so there is no summation of small positive expectations over arbitrarily many groups: each group is optimized before assembly.

## 3. All ell >= 47 automatically have zero hits

The distinct eligible primes in increasing order satisfy p_i>2qi. Consequently their product is greater than (2q)^h*h!, and for h>=2, h! >= (h/2)^(h/2). Fix L=47, q0=L^j, v0=q0-q0/L, and budget A=a/b>0. If h_j>=A*v/2, then h_j>=2 for the budgets below, and the product is at least

    B^(A*v/4),    B=(2q0)^2*floor(A*v0/4)>1.

Indeed q>=q0, v>=v0 and h_j/2>=A*v0/4. The following exact integer inequality suffices to make this lower bound greater than 2*(13/8)^(3v):

    B^a * 8^(12b) * v0^(4b) > 13^(12b) * (v0+1)^(4b).

Raise the equivalent positive-rational inequality to v/(4b) and use (1+1/v0)^v >= (1+1/v0)^v0 >= 2 by the binomial theorem. This contradicts the quotient upper bound. Thus 2*h_j/v<A. The three choices, checked by exact integer powers, are:

| j | A | v0 | B |
|---:|---:|---:|---:|
|1|11/20|46|53016|
|2|27/100|2162|2830214980|
|3|9/50|101614|197130289936752|

Their sum is exactly one, so S_ell<1 for every prime ell>=47. No factorization or primality test of a large Lucas number is needed.

## 4. The twelve smaller prime groups

For each prime 5<=ell<47, compute Q(q) exactly. List increasing positive candidates p=2kq+1 with p mod 5 in {1,4}. At levels one and two, retain only primes (exact trial division in verify.py; independent sieve in cross.py). At level three retain even the composite candidates, which can only weaken the upper bound. If the product of the first H+1 eligible integers exceeds Q(q), at most H actual coordinates exist. The two implementations verify the exact bracketing product inequalities for 36 rows. The resulting table gives H_1,H_2,H_3 and an upper bound on S_ell:

|ell|H1|H2|H3|S upper|
|---:|---:|---:|---:|---:|
|5|2|5|19|47/25|
|7|2|7|41|188/147|
|11|2|16|136|554/605|
|13|3|22|213|503/507|
|17|3|35|439|1901/2312|
|19|4|42|592|2834/3249|
|23|5|58|992|4971/5819|
|29|6|87|1863|4716/5887|
|31|5|97|2234|10046/14415|
|37|7|133|3622|1007/1369|
|41|7|160|4798|4625/6724|
|43|8|173|5468|1319/1849|

Only ell=5 and ell=7 may contribute hits, at most one each. The other ten groups have zero-hit choices.

## 5. Finish the progression deduction

Choose the units in each group as above, and combine by CRT preserving u0. Extend the resulting unit to the lcm of the actual pair periods of all odd prime coordinates, including those with R=0, using surjectivity of reduction of unit groups. Take the positive Fibonacci index s congruent to m*u modulo a common period divisible by 6. A zero-residue coordinate cannot hit: its zero rank divides its pair period, and if the rank divides m*u it must divide m, yet F_m is a power of two for m in {1,2,3,6}. Fibonacci parity is opposite R by the choice of m. Thus R-F_s is odd and vanishes at at most two odd prime coordinates. Invoke the existing two-coordinate Catalan support theorem (and its zero/singleton cases) to choose an even Catalan that is nonzero at the hit coordinates and zero at all other odd prime coordinates. The residual class R-F_s-C_t is coprime to M. Dirichlet yields infinitely many odd primes in that class, hence infinitely many represented progression members.

The conclusion is an unconditional structural sufficient criterion for progression admissibility, not positivity at every n. Periods with coupled distinct extra primes, arbitrary exponent beyond three, or an arbitrary unpeelable core remain unresolved. The finite arithmetic was independently replayed using separate algorithms, not an independent analytical review. No new claim about external novelty.

## Reproduction

Run python verify.py and python cross.py from this directory. The first uses fast Fibonacci doubling and trial primality; the second uses binary matrix powering, an exact sieve and independently evaluates the bracketing products. Both use unbounded integers and exact rationals. The large-prime argument is symbolic, with just three threshold inequalities checked exactly.
