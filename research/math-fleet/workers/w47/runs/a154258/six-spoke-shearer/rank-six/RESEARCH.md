# Six-support screen and mixed pair certificates

The A154258 root remains OPEN. Same squarefree 2D/6D component hypotheses, two ordinary phases, both input parities and disjoint <=2 complement as in coupled-latest. No stock Lean verdict for this refinement.

## Full six-support ranks

For all 28 six-tuples, for m=1,3 let D be their product, h=2mD. Any prime of exact state period h has odd half-period mD and hence split eigenvalues and p=1 mod h, p=1 or 4 mod 5. It divides the primitive Lucas quotient: P(S,m)=product_{T subset S} L_(m product(T))^((-1)^(|S|-|T|)); for m=3 divide P(S,3) by P(S,1). The prior primitive-divisibility argument in the split rank theorem applies unchanged. For each odd j, L_j=alpha^j(1-alpha^(-2j)), so absolute log2 correction <1, since alpha=(1+sqrt5)/2 and 1-alpha^(-2)=1/alpha>1/2. Thus the quotient log2 is bounded above by (6943/10000)phi(D)*c + 64c, c=1 or 2, using alpha < 1618034/1000000 < 2^(6943/10000); both inequalities reduce to exact integer powers. Multiply by 16 and floor to get the integer budget B. Screen j=1..1,000,000 for p=h*j+1 satisfying split condition, excluding multiples of small primes <=997 except the prime itself. Test L_(mD)=0 mod p (necessary even if some retained hits are composite or imprimitive). All other prime factors >= H=h*1000001+1. Give each retained possible hit cost floor(log2(p^16)) and remaining factors cost at least b=floor(log2(H^16)). The bound K = #hits + floor((B-sum hit costs)/b) is valid even if not all hits are genuine: replacing a hypothetical genuine hit by an additional tail factor can only increase the minimum cost, since every hit cost <=b. No assertion of primality of screen hits.

Two independent Fibonacci/Lucas doubling modular recurrences ran on 8,613,416 candidates each, 53 possible hits, outputs byte identical. All 56 previous six-support rank caps strictly decrease. Source 367952beec67cf9f6234d2fc47ecf1a20b2ae287, blob 13c3f48aaa9f52572e6fedc92b1077cd7d4a6154 read back exactly; raw screen SHA256 4f67a156eb54e313be08cd9f786331d945219e18888d25a9c3d151b336e73171; caps SHA256 615d9d3ffd5fe2027b78364c9a71955fe8a28d9625780d1441e34890e3a81ea1. Run g++ -O3 -std=c++17 screen_rank_6.cpp -o screen6; ./screen6 1000000; ./screen6 1000000 independent. Compute integer costs via (p**16).bit_length()-1.

## Two exact pair factorizations

Primitive quotient (11,13), m=3: 301159 * 539665699 * 1349538077674055461741903165711845661. Cap 5 -> 3.
Primitive quotient (11,31), m=1: 2729 * 12959 * 347821 * 24968047172542592952969282984682443824284389694771. Cap 8 -> 4.
Both factorizations and all factors independently checked. Use mixed elementary primality certificates: for odd n, every prime divisor r of n satisfies r=1 mod Fminus when the usual Pocklington residue/gcd conditions hold for each certified prime q|Fminus|n-1. For certified q|Fplus|n+1, take a Lucas recurrence U_0=0,U_1=1,U_(k+2)=P U_(k+1)-Q U_k, with gcd(Q(P^2-4Q),n)=1, U_(n+1)=0 mod n, gcd(U_((n+1)/q),n)=1. Over the field of r^2 elements, the ratio of the two distinct nonzero roots of X^2-PX+Q has order dividing r-1 (split) or r+1 (nonsplit), and dividing n+1 but not (n+1)/q. Consequently Fplus divides r-1 or r+1. By CRT, compute least integer >=2 in each consistent class r=1 mod Fminus, r=+/-1 mod Fplus; if both exceed floor(sqrt(n)), n is prime. This proves every recursive node without assuming probable-prime tests. Independent verifier used polynomial multiplication modulo X^2-PX+Q, not the generator's matrix exponentiation, and independently reconstructed primitive Lucas quotients via Fibonacci doubling. 204 stored certificate nodes checked; 66 suffice for the two complete factorizations. Full certificate SHA256 6bdc21bc9618dd286012435a68fce5c862dc97412d1d68bfda790cd94f0f8bad.

## New targeted combined exclusions

Using these updated rank caps and the existing coupled-orientation recurrence plus independent expanded matching/DP, tested five previously unresolved tuples, all now positive. All 114 loss rows and 3,735,552 pair endpoint allocations independently agree:
- even (7,11,13,17,19,23), 18 supports, 66387/13656797.
- even (7,11,13,23,29,31), 18 supports, 49829/3476774.
- even (11,13,17,19,23,31), 18 supports, 572466/62010509.
- odd (7,11,13,17,19,31), 19 supports, 5744/550715.
- odd (11,13,17,23,29,31), 19 supports, 15087/1431859.

By monotonicity all previous bounds survive, so 20/28 even at 18, 12/28 odd at 19, and 17 even/18 odd uniformly remain. No claim on other previously unresolved tuples or universal pointwise primality. Exact table SHA256 16ebe52de68a0154e61dafd91f2f6ce35b4fdb8bfe1490fac45b0d22db58bb5f. Expanded replay stdout SHA256 3e3b356b5a9f6b885cba0dcdb952ffd9c54c5d015dfcc3bd714aaa9e62fd6c01. Initial all-tuple replay timed out after 15 even tuples; this was replaced by a deliberately scoped five-tuple complete replay. A first Pocklington-only attempt found no strict improvements; mixed certificate method does.

Publication: unchanged #193210 open at ac8742eb, integration reports mergeable false but previously null; no independently confirmed dirty status or owner branch rewrite. Seven-primary PARI 47645273759 and newer raw restoration 47650266447 queued at read. Same-run generation four lease through 14:05 UTC, no need to renew yet. Existing five historical overlap JSON restoration previously recorded. Current formal prefix 2 million, numerical prefix 3 trillion. Raw new outputs and independent checker preserved locally; remote writes rate-limited during recovery. No completed root or publication claim.
