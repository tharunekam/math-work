# C42: Power-free defects force many odd-exponent prime owners

Scope: a new all-length necessary condition on actual consecutive blocks, with an exact residue refinement for every admissible seven-term coefficient. It gives neither an effective upper bound on the start of a collision nor a complete original solution. No claim of historical novelty.

## 1. Exact power-free owner inequality

Let k>=2, let the positive integers u_i=n+i (1<=i<=k) satisfy u_1>(k-1)^2/4, and let L=lcm(u_1,...,u_k). For an integer h>=2 define the h-free core c_h(u)=product_p p^(v_p(u) mod h). Write A_h(s) for the product of the first s positive h-free integers, including 1, with A_h(0)=1. Set

    D_h(k)=product_(p<=k-1) p^(sum_(j=1)^(h-1) floor((k-1)/p^j)),
    S_h(k)=max {s in [0,k] : A_h(s)<=D_h(k)}.

For each prime dividing L, independently choose an index attaining its maximal exponent. Mark this owner if that exponent is nonzero modulo h. Let t be the number of distinct marked indices. Then

    t >= k-S_h(k).

Proof. If two positive integers in the block have the same h-free core c, they are c*a^h and c*b^h with positive integers b>a. Their difference is at least c*((a+1)^h-a^h)>h*c*a^(h-1)>=2*sqrt(c*a^h)>k-1, using h>=2 and c,a>=1. Thus all k cores are distinct.

For any unmarked index, any prime for which it is the selected maximal owner contributes zero to its core. For fixed p and j>=1, if any block term is divisible by p^j then the owner is also divisible by p^j. There are at most floor((k-1)/p^j)+1 multiples in the block, so at most floor((k-1)/p^j) nonowner multiples. Since v mod h <= min(v,h-1)=sum_(j=1)^(h-1) 1_(v>=j), the p-exponent in the product of the unmarked cores is at most sum_(j=1)^(h-1) floor((k-1)/p^j). This proves divisibility by D_h(k) in the direction product | D_h(k). The k-t unmarked cores are distinct h-free positive integers, so their product is at least A_h(k-t). The asserted inequality follows. The proof allows ties in choosing owners. In particular D_h(k)<k!<=A_h(k), so at least one mark is necessary.

At most pi(k-1) distinct marks can arise from primes <k. Primes p>=k have at most one multiple in any length-k block. Thus at least

    max(0,k-S_h(k)-pi(k-1))

distinct terms must contain a prime p>=k with exponent nonzero modulo h. This is simultaneously a lower bound on the number of distinct such primes dividing L with exponent nonzero modulo h.

For equal LCMs, each of these primes has a unique row and a unique column in the transport grid; if both block minima meet the displayed hypothesis, the bound applies separately to rows and columns. It does not claim a matching of that size or that all occupied packets have nonsquare values.

## 2. Asymptotic form and an explicit positive constant

For fixed h>=2 put

    C_h=sum_p log(p)/(p^(h-1)*(p-1)).

This converges by comparison with sum_(n>=2) log(n)/n^h. Legendre's factorial formula and dominated convergence give

    log((k-1)!)-log D_h(k)=(C_h+o(1))*k.

Indeed after division by k the sum of floor((k-1)/p^j)*log p for j>=h converges termwise to the geometric tail, dominated by the convergent series above. The count of h-free integers up to X is sum_(d<=X^(1/h)) mu(d)*floor(X/d^h)=X/zeta(h)+O(X^(1/h)); the tail of sum d^-h gives the same error. Hence the j-th h-free integer is (zeta(h)+o(1))*j, and summation of logarithms gives log A_h(s)=log(s!)+s*log zeta(h)+o(s).

Write s=k-t. If t is not O(k/log k), the following lower bound is automatic on the corresponding subsequence; on any subsequence with bounded t*log k/k, s/k->1. From A_h(s)<=D_h(k) and log((k-1)!/s!)<=t*log k (t>=1), we obtain

    t >= (C_h+log zeta(h)-o(1))*k/log k.

Consequently by the prime number theorem the number of distinct terms containing a prime p>=k whose valuation is odd (take h=2) is at least

    (C_2+log zeta(2)-1-o(1))*k/log k.

The coefficient is strictly greater than 1/4. For an explicit rigorous lower estimate, use z=sum_(n=1)^1000 floor(10^9/n^2)/10^9 < zeta(2). For 1<=x<=2, truncate log x = 2*sum_(j>=0) ((x-1)/(x+1))^(2j+1)/(2j+1) after ten terms; use powers of 2 to extend the lower bound to all x>=1. Summing this rational lower bound for log p/(p*(p-1)) over p<=1000 and for log z gives a rational number greater than 5/4 (floor of one million times the lower bound is 1251467). The script certifies the strict comparison using exact Fraction arithmetic; no floating-point bound is used.

Thus for sufficiently large k, every such block has more than k/(4 log k) distinct terms bearing an odd-exponent prime p>=k. No explicit onset is claimed from the PNT argument. The exact finite bound in section 1 does not depend on an asymptotic threshold. For high-height original candidates, both minima meet the hypothesis, for instance under the prior C35 INTEGER_JETS.md conditions. This does not contradict full support.

## 3. Seven-term coefficient refinement

At k=7, all putative disjoint collisions satisfy x=n+4>10^1000 by seven-term/FULL_SUPPORT.md and the C41 checkpoint, so all seven squarefree cores in each block are distinct. The admissible coefficient r=F(y)/F(x)=b/a has a<b, gcd(a,b)=1, ab|60, giving precisely 22 ratios.

Only primes 2,3,5 can have more than one multiple in a block. At each such p, let M=max v_p(u_i), d=sum v_p(u_i)-M. The defect d is determined even if the unique highest valuation exceeds the first power p^c>6. Let the state comprise (min(M,c), M mod 2), and store d and the seven-bit mask of odd term valuations. If M>=c, all other valuations are exact from the residue modulo p^c, and either parity of M is possible by a higher lift. If M<c all valuations are exact. Hence enumerating residues modulo (8,9,25), and both high parities, is exhaustive. The resulting 12,12,15 local patterns are combined independently by CRT.

Given the three parity masks in a block, let D=7 minus the number of distinct triples of bits among its seven terms. If fewer than D terms carried odd-exponent primes >=7, more than 7-D terms without these primes would share one of their small-prime cores. Their full squarefree cores would coincide, impossible. Thus D is a lower bound on the number of large odd-exponent primes in the block LCM. For each tuple of states and defects the script retains the minimum D. This relaxation cannot overstate the necessary bound.

For a collision, the two states agree because the LCMs are equal; their defects d,e obey r=product_(p=2,3,5) p^(e_p-d_p), since primes >=7 have zero defect. Minimize max(D_left,D_right) over all such compatible pairs to bound the number of distinct primes >=7 with odd exponent in the common LCM. Adding the number of odd small-prime maxima and minimizing independently gives a lower bound on the total number of odd-exponent prime bases. This never assumes any relation between unknown large prime values. It is a finite exhaustive relaxation of necessary residue constraints, not a search for integer solutions.

The independent CRT implementation exhausts 16*27*125=54000 residues, directly computes capped valuations through c+1 by divisibility tests, and recovers the identical table of 210 joint states and minimum deficiencies. Every high parity is represented by either capped valuation c or c+1 and is indistinguishable in the other six terms. The two implementations agree exactly; all 22 coefficient ratios survive. Results:

- For every ratio, at least three distinct odd-exponent prime bases divide the common LCM.
- For ratios 10, 10/3, 15, 15/2, 15/4, 20, 20/3, 30, 60 the bound is four.
- At least two odd-exponent prime bases >=7 are necessary for all ratios except 12, 2, 3, 3/2, 4, 4/3, 6, for which the bound is one.

These are prime-base bounds, not counts of necessarily distinct transport cells: several primes can belong to a single cell. They do not alone exclude a coefficient or prove that any compatible residue comes from an original collision.

## 4. Replay and limitation

Run python3 all-length/c42-power-check.py and compare stdout with c42-power-output.json. This proves the finite arithmetic certificates and compares independent residue enumerations in the same run. The all-length statements above are mathematical derivations, not Lean theorems or independently agent-reviewed. No finite height search was repeated. The needed next step remains an effective bound, a complete specialized Jacobian rank/index certificate, or a direct all-length argument or true counterexample.
