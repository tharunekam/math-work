# Sieved CRT blocks for the original A154258 shift menu

Status: unconditional written quantitative obstruction, with exact finite constructions; not a Lean theorem, not a solution of the unrestricted root or either open sieve obligation. This extends the accepted general primorial-block result (run 48229763691) by using the sparse Fibonacci menu rather than excluding every integer shift. It also differs from hard-rectangle-proth's earlier maximum-index obstruction for represented inputs: here every input in a consecutive block is covered, and the bound concerns the numerical shift. No assertion that an input in the block is represented is needed.

## Theorem

Put a=log(phi), where phi=(1+sqrt(5))/2, and let gamma be Euler's constant. Fix any positive integer L and a prescribed parity e for the first input. For each c < (3/2) a exp(gamma/2)/sqrt(L), with c>0, there are arbitrarily late blocks [n,n+L-1], n congruent to e mod 2, such that every admissible prime representation of any N in the block has

    F_i + F_t^2 > exp(c sqrt(log N)).

Here the exact original restrictions are i,t>1 and at least one of F_i,F_t odd. In fact the construction works with L=L(B) varying over positive integers as the forbidden numerical shift cap B tends to infinity, and gives

    log(n+L-1) <= (4 exp(-gamma)/(9 a^2) + o(1)) L (log B)^2.

Every representation throughout that block has shift greater than B. The little-oh is uniform in positive integer L. The fixed-L conclusion follows with any strict smaller constant as stated.

## Proof

Let k=log B. Binet's formula bounds the possible ordinary index by k/a+O(1), and squared index by k/(2a)+O(1), since the two Fibonacci summands are nonnegative. Fibonacci parity is periodic with period 3: exactly 2/3 of the indices give odd Fibonacci numbers. In the containing index rectangle, the number of pairs with both entries odd, and the number with precisely one odd, are each

    2 k^2/(9 a^2) + O(k+1).

Indeed both odd occupy 4/9 of the rectangle, and exactly one odd also occupies 4/9. The first class has even numerical shift, the second odd. The both-even pairs are forbidden in the original statement. Restricting the rectangle by the numerical shift cap cannot increase the count.

Write d=F_i+F_t^2. To exclude representations at N=n+j (0<=j<L), we must make n-(d-j) composite whenever d<=B. If b=d-j is congruent to e modulo 2, this residual is even, and it will be made greater than 2 by the eventual choice of n. For the remaining b, define the finite set S of all distinct such offsets, over the original pairs and over j. For each j only one parity class of d contributes, so

    |S| <= K = ceil(L (2 k^2/(9 a^2) + C(k+1))),

where an absolute C can be chosen sufficiently large for all B. Negative offsets are permitted and cause no problem. Take x=K/(log K)^2. For sufficiently large B this exceeds 2.

Starting from S, for each odd prime q<=x choose a residue r_q mod q that contains the largest number of currently uncovered offsets. Delete its entire class. At this step at least 1/q of the current survivors are deleted (partition into q classes). Consequently the final number U of uncovered distinct offsets satisfies

    U <= K product_{3<=q<=x, q prime} (1-1/q)
      = (2 exp(-gamma)+o(1)) K/log x.

This is a deterministic pigeonhole argument, not an independence assumption on Fibonacci residues. The asymptotic equality uses the classical Mertens product theorem; the factor two is because prime 2 has been reserved for parity. Since log x ~ log K, the prime number theorem gives more than U odd primes in (x,3K] for large K: their number is asymptotic to 3K/log K, while 2 exp(-gamma)<3. Assign distinct such primes, one to each survivor b, with the congruence n=b mod q. This does not disturb any earlier congruence. Impose n=e mod 2 as well.

Let M be the product of all the chosen primes, including 2. By CRT let r be the unique representative 0<=r<M of the combined congruences. The Chebyshev theta asymptotic (from the prime number theorem) yields

    log M <= theta(x) + U log(3K)
          <= (2 exp(-gamma)+o(1)) K.

The first term is o(K); log(3K)/log x tends to 1. All odd primes up to x were included even if they removed nothing, so log M >= theta(x) and x/k tends to infinity uniformly for L>=1. Also x/log K tends to infinity. Thus eventually M>B+3K+L, and n=M+r is a valid positive input, has the prescribed parity, and grows without bound. For any admissible shift d<=B and any j in the block, the residual n+j-d is strictly greater than 3K (and than 2). If the residual is even, 2 is a proper divisor. Otherwise its offset b was either deleted by a small prime or given its own fresh prime; that prime is a proper divisor by the size inequality. The residual cannot be prime. No primality claim is made for n or any other untested value.

Finally n+L-1<3M and hence

    log(n+L-1) <= log(3)+log M
      <= (4 exp(-gamma)/(9 a^2) + o(1)) L k^2.

Uniformity in L follows because K>=const*k^2, the O(k+1) rectangle error is relative O(1/k), and the remaining asymptotic errors are functions only of K or x tending to infinity. For fixed L and any strict c as stated, c sqrt(log N) < k eventually throughout the block, so B>exp(c sqrt(log N)). This proves the claim. It is vacuous at an input lacking any representation, and does not prove such inputs exist or that any input is represented.

## Reproducibility

The companion verify.cjs is an independent exact integer construction (no probabilistic primality tests): finite Eratosthenes sieve, actual Fibonacci values, greedy partition with rational product-bound checks, Euclidean modular inverses, constructive CRT, and a second enumeration of the original indexed pairs in reversed coordinate order checking actual proper divisors of each residual. Its executed receipt contains 24 cases for m=24,48,72,96, B=F_m, L=1,4,8 and both parities, with 188344 original indexed residuals checked. In finite cases it uses a conservative prime pool and a binary-log cutoff; these are implementation choices, not assumptions in the asymptotic argument. Finite cases may need an extra multiple of the modulus to meet the size inequality; the proof only uses n=M+r once B is sufficiently large. The finite checks do not certify the analytic asymptotics in Lean.

Classical inputs: the prime number theorem (including theta(x)~x) and Mertens' product theorem. All other steps are elementary counting, congruences, and CRT. The original unrestricted conjecture remains open.
