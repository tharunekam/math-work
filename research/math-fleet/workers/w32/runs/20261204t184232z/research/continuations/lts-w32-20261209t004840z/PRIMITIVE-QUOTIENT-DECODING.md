# Exact mismatch decoding for primitive quotient masks (research only)

Let q be an odd squarefree product of distinct split rational primes. For each p fix Gaussian primes pi_p and conjugate pi_p. For a binary word w choose gamma_w as their product, one factor per prime, so N(gamma_w)=q. Let C_w=gamma_w U_w and D_v=gamma_v V_v be disjoint-color finite masks, with all quotient points u,v satisfying gcd(N(u),q)=gcd(N(v),q)=1. Opposite parity of quotients is sufficient for disjoint colors. Primitive quotients also guarantee each point belongs to exactly one orientation word. No density or independence is assumed for the decoding statements.

For a pair w,v let e be the product of primes with unequal orientations. Remove their common Gaussian factor g, writing gamma_w=g alpha, gamma_v=g beta. Then alpha,beta are coprime, N(alpha)=N(beta)=e, beta=conj(alpha) with the fixed representatives. For x=alpha u-beta v, each mismatched prime p has exactly one of its two factors dividing alpha, the other dividing beta. Modulo the first, x=-beta v is nonzero by quotient primitivity; modulo the second, x=alpha u is nonzero. Thus gcd(e,N(x))=1. For the actual squared distance k=(q/e)N(x), gcd(q,k)=q/e exactly. For fixed w, distinct v have distinct e by squarefree factorization. Their actual label sets are therefore pairwise disjoint (including e=1).

## Pinned residue decoding

For fixed primitive u in U_w, suppose N(alpha u-beta v)=N(alpha u-beta v'). Expand the norm and reduce modulo alpha:
  e(N(v)-N(v')) = alpha conj(beta) u conj(v-v') + conj(alpha) beta conj(u)(v-v').
Since alpha divides e and the first term, and is coprime to conj(alpha) beta conj(u), it divides v-v'. Hence equal labels determine a unique residue v mod alpha. The pinned palette for this pair is at least the number of occupied residues of V_v modulo alpha. If |v|<=R, each such coset contains at most (1+2R/sqrt(e))^2 points: rotate/scale the coset to a translate of Z[i] in a disk of radius R/sqrt(e), and count the two coordinate intervals. In particular if e>4R² it is injective. Summing this bound over v is legitimate because the exact e labels are disjoint. This bound holds for arbitrary sparse primitive quotient masks and any primitive pin.

## Actual difference vector counting

Let m=|U_w|, l=|V_v|, r=#(U_w mod beta), s=#(V_v mod alpha), all nonzero. For x=alpha u-beta v the residues x mod beta and mod alpha determine respectively u mod beta and v mod alpha. Thus different residue-cell pairs contribute disjoint sets of actual x. Within any such pair of nonempty cells containing m_i and l_j points, there are at least m_i+l_j-1 distinct differences: order Gaussian integers lexicographically (a translation-invariant total order), and concatenate an increasing chain first through one set then the other, after negating the second. Consequently the number of actually attained normalized difference vectors satisfies
  D >= m s + l r - r s >= max(m s,l r).
This bound includes all mixed vectors, not an envelope. It remains true without quotient primitivity, although exact e label disjointness then need not hold.

If all quotient lengths <=R, R>=1, and e<=R², each residue cell has size <=9R²/e. Thus D>=ml e/(9R²). The normalized squared labels lie in 1..H with H=floor(4eR²), assuming the original colors disjoint.

For completeness an elementary uniform second moment bound for lattice norms is
  sum_{h=1}^H r_2(h)^2 <= 288 H(1+log(sqrt(H))).
Indeed for any ordered pair z,z' of equal positive norm <=H choose a Gaussian gcd g and write z=g a,z'=g b with gcd(a,b)=1. Their equal norms and Gaussian unique factorization imply b is one of four unit multiples of conj(a): inert and ramified primes would divide both, and at each split prime the exponents are paired on opposite sides. For each nonzero a with N(a)<=H, count at most 9H/N(a) nonzero g using the circumscribed square (H/N(a)>=1), and four possible b. In the max-coordinate shell t there are 8t a and N(a)>=t². Summing 1/t to floor(sqrt H) gives the bound. Counting multiple gcd associates only increases it. Cauchy-Schwarz applied to attained D vectors partitioned by norm gives K_wv>=D²/[288 H(1+log(sqrt H))]. No asymptotic equidistribution in a growing modulus is invoked.

## Growing-alphabet obstruction (arbitrary deletions at fixed positive density)

Assume M distinct words common to both colors, both masks at each word have sizes >=delta R², where delta>0 fixed, and all quotients have length <=R and are primitive as above. Since there are at most (2R+1)^2<=9R² quotient points per word, n<=9MR². Fix one word and one pin in it. At least M/2 of the M distinct mismatch products e are >=M/2 (each is a distinct positive integer). For each such v with e<=R², D>=delta² eR²/9 and H<=4eR². Hence its actual pair palette K_wv >= c delta^4 eR²/log(2R) for an absolute c>0 (since e<=R²). For e>R², the pinned residue bound gives K_wv>=delta R²/9. Exact label disjointness across v now permits adding these lower bounds on the complete palette (the pair palette need not be pinned for the first case). This yields
  K >= c' delta^4 M R² min(1,M/log(2R))
      >= c''_delta n min(1,M/log(2n)),
using n>=M delta R² and delta fixed. In particular M >= c0 sqrt(log n) for fixed c0>0 excludes little-o(n/sqrt(log n)). This covers arbitrary sparse-shaped deletions at fixed positive density *of the full quotient disk*, even when no moderate mismatch product exists; it does not cover vanishing density, nonprimitive quotient points, distinct alphabets without enough large mismatch products, or M=o(sqrt(log n)). All labels counted are actually attained. The proof does not solve the balanced root or claim historical novelty.

Independent proof review required before integration; Lean interfaces, if any, are research-only and do not establish the geometric theorem.
