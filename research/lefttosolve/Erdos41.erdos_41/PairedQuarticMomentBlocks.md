# Infinite cubic-limsup \(B_3\) set with paired residues at quadratic moduli

There is an infinite ordinary integer \(B_3\) set \(A\) with \(A(T)\gg T^{1/7}\) for all sufficiently large \(T\), and with \(A(T)\gg T^{1/3}\) on infinitely many scales. At an unbounded sequence of these critical prefixes, of sizes \(n\), there is a power-of-two modulus \(M\asymp n^2\) at which a fixed positive proportion of the actual vertices share their residue with another vertex. Simultaneously every positive odd \(d\le c n\) satisfies \(Md\in A-A\) for an absolute \(c>0\). This separates vertex modular near-injectivity from the high-sum saturation statements. The stronger growth exponents in the existing subfield constructions address other objectives; the explicit paired residues and initial odd gap pattern are additional conditions here.

## Three coordinates with two even moments

In \(\mathbb F_p\) for \(p\ge5\), the first, second and fourth power sums determine an unordered triple whenever its first power sum is nonzero. Indeed with \(s,e_2,e_3\) its elementary symmetric functions, one has \(p_2=s^2-2e_2\) and \(p_4=s^4-4s^2e_2+2e_2^2+4s e_3\). Thus \(e_2,e_3\) are recovered, and the monic cubic recovers the triple with multiplicity. The pure-core field module *QuarticPairedMoments.lean* uses the equivalent fourth-moment identity \(8s p_3=6p_4-s^4+6s^2p_2-3p_2^2\).

A particularly simple finite example takes \(p/3<x<2p/3\) and encodes \(([x^4]_p,[x^2]_p,x)\) in that order, with a base \(B\) between \(4p\) and \(8p\). All possible triple first sums lie strictly between \(p\) and \(2p\). All digit sums are carry-free. Consequently the row is \(B_3\) with \(\asymp p\) sites and diameter \(O(p^3)\). Its vertex fibres modulo \(B^2\) have exactly two members, the parameters \(x,p-x\): the square already recovers an unordered sign pair. The resulting gaps are \(B^2d\) for every positive odd integer \(d<p/3\). Choosing \(B\) a power of two makes the paired residues survive every smaller dyadic modulus as well.

## Extending any finite prefix

For the infinite construction let \(F\) be the current finite ordinary \(B_3\) set, with maximum \(H\) (start for example at \(F=\{1\}\)). Choose a prime \(p>\max(20H,1000)\) and let \(B\) be the least power of two at least \(16p\), so \(B<32p\). Put \(c=\lfloor5p/6\rfloor\). Use the union of two sets of nonnegative integer parameters:
\[
  0\le x\le p/100,\qquad
     |2x-(2c-p)|\le p/50 .
\]
These intervals are disjoint and contained in \([0,p)\). Set \(y=x-c\bmod p\), with least nonnegative representative whenever used as a digit. Add all integers
\[
             a(x)=4p+[y^4]_p+B[y^2]_p+B^2x .
\]
All fresh vertices exceed \(H\). They are ordered by \(x\). The possible representatives of \(y\) are within \(p/100+1\) of \(p/6\) on the early interval and within \(p/100\) of \(p/2\) on the central interval. Hence the possible three-\(y\) sums are within \(3p/100+3\) of \(p/2,5p/6,7p/6,3p/2\). None is a multiple of \(p\). This shift of the moment parameter makes the small and central rank ranges compatible with nonzero triple sums.

In an equality of two integer triple sums, let \(j\) denote the number of fresh terms on either proposed side. Its low base-\(B\) contribution lies in
\[
          [4jp,\ 5jp+(3-j)H]
\]
and never reaches \(B\). These four intervals are pairwise disjoint. Equality therefore forces the same fresh count \(j\). The next digit sums are also below \(B\). Thus the upper two digits recover the actual sum of fresh \(x\)'s and, modulo \(p\), the squared \(y\)-moment; \(j\) and the common shift then recover their first \(y\)-moment too. For \(j=1,2\) these two moments recover the fresh multiset, leaving an old \(B_3\) equality (shorter old sums may be padded). For \(j=3\) the low digit also recovers the fourth moment because there are no old terms, and the three-moment argument applies. The case \(j=0\) is the original row. Thus each stage preserves ordinary \(B_3\).

The map \(x\mapsto 2c-p-x\) preserves the central interval and sends \(y\) to \(-y\) in the field. Both even digits agree, while the two high digits differ by the odd integer \(2x-(2c-p)\). Thus for every positive odd \(d\le p/50\) there is a different central pair with gap \(B^2d\); the fibres modulo \(B^2\) meet the previous row or early range only if they share the same low residue, and this cannot reduce the number of paired vertices. The stage contains \(\asymp p\) vertices altogether and has height \(\asymp p^3\).

## All physical scales

At each step take \(p\) to be the least eligible prime. Bertrand's postulate gives \(p\asymp H\) after the first stage. If \(p_j\) is the current prime, its terminal height is comparable to \(p_j^3\), so \(p_{j+1}\asymp p_j^3\). At that height the entire prefix has \(n_j\asymp p_j\) vertices, the fresh block dominates earlier counts, and \(M_j=B_j^2\asymp n_j^2\). The preceding matching gives the claimed positive fraction and all odd gap coefficients. It also proves the cubic lower bound for the count at these terminal heights.

For a height \(T\) between two consecutive terminal heights, write \(s=p_j\), \(p=p_{j+1}\). The old row gives \(\gg s\) vertices. The consecutive early parameters have \(a(x)\le(x+1)B^2\), hence once \(T/B^2\ge2\) they give \(\gg\min(p,T/p^2)\) additional vertices. If \(T\le s^7\), the old row suffices for \(A(T)\gg T^{1/7}\). If \(T>s^7\), then \(T/p^2\gg T/s^6\ge T^{1/7}\), and the other term \(p\) also exceeds a fixed multiple of \(T^{1/7}\) because \(T\ll p^3\). The early-parameter estimate applies for large \(s\) in this second case. This proves the all-scale bound. The exponent is exact for this construction. At $T=sB^2$ in the next stage, $a(x)\ge B^2x$ gives at most $s+1$ fresh sites. Later stages begin above this height, so $A(T)\asymp s\asymp T^{1/7}$ on this sequence. In particular the lower cubic density of this constructed row is zero. Each finite equality in the infinite union occurs in a finite stage, so \(A\) is \(B_3\). Its construction leaves open the lower cubic-density question.

## Prescribing the modulus

The square radix can be replaced by any sufficiently large prescribed integer \(M\), including a prime. Choose a prime \(p\) between \(\sqrt{M}/40\) and \(\sqrt{M}/20\), put \(B=16p\), and use \(4p+[y^4]_p+B[y^2]_p+Mx\). Assume \(p>20H\) for a given old prefix. Three lower-digit strings have total at most \(15p+48p^2 < M\). An integer equality therefore first recovers the sum of the top parameters by division by \(M\). The remaining equality recovers the middle and low sums by division by \(B\); the original argument now applies unchanged. Opposite central parameters differ by \(Md\) at every permitted odd \(d\). Terminal height is comparable to \(M^{3/2}\), and the next prescribed modulus may be any sufficiently large constant times \(M^3\) or larger. If the ratio \(M_{j+1}/M_j^3\) is also bounded above, the previous all-scale proof applies with \(M\) in place of \(B^2\), including exact lower exponent \(1/7\).

Every ordinary \(B_3\) row of diameter \(X\) has at most \(\lfloor X/M\rfloor\) unordered pairs congruent modulo \(M\), since each positive difference has at most one representation. Thus on cubic-diameter rows the number of nonsingleton vertices is \(o(n)\) at every \(M\gg n^2\) in the sense \(M/n^2\to\infty\). Prescribing the modulus above shows that the quadratic boundary is sharp even if only prime moduli are allowed.

## Sharp transition throughout the prescribed modulus range

One can achieve the full universal order of growth for the number of actual vertices in nonsingleton fibres. Fix \(p>\max(1000,20H)\), put \(B=16p,\ C=B^2\), and prescribe any integer \(1\le M\le Cp/50\). Choose the smallest positive multiple \(K\) of \(M\) satisfying \(K\ge8C\), and let \(r\) be the largest positive odd integer at most \(K/(4C)\). Then \(K/(12C)\le r\le K/(4C)\) and \(r\le p/200\), provided \(p\ge1000\). Here \(K=M\) if \(M\ge8C\); otherwise \(8C\le K<16C\). Encode the same parameter windows by
\[
 a(x)=4p+[y^4]_p+B[y^2]_p+C(x\bmod r)+K\lfloor x/r\rfloor .
\]
To recover the parameters of any three-term equality, start with division by \(K\). The sum of the three lower strings is strictly less than \(3Cr<K\), even allowing old terms. Division of that remainder by \(C\) recovers the sum of the remainders \(x\bmod r\), because three lower two-digit strings have total below \(C\). This identifies the exact sum of the fresh \(x\)'s on each side as \(r\sum\lfloor x/r\rfloor+\sum(x\bmod r)\). Division by \(B\) recovers sums of square digits and low digits just as before. Thus the graft is an ordinary \(B_3\) set.

For every positive odd \(j\le p/(50r)\), the central involution has a pair of parameters a distance \(rj\) apart. Their remainders by \(r\) are identical, their quotients differ by \(j\), and both even digits agree. The vertex difference is exactly \(Kj\). Different \(j\)'s use disjoint central pairs. Their total number of vertices is \(\gg p/r\asymp\min(p,p^3/M)\). All are in nonsingleton fibres modulo the originally prescribed \(M\). When \(M\ge8C\), every positive odd multiple \(Mj\) up to an absolute constant times \(p^3\) is an actual gap.

The encoding is strictly increasing in \(x\); at an \(r\)-digit rollover, \(K\) exceeds the entire previous lower string. Furthermore \(a(x)\ll (x+1)p^2\) uniformly in \(M\), since \(K/r\le12C\) and \(C(x\bmod r)\le Cx\). A central \(x\asymp p\) has \(a(x)\gg p^3\), since \(r\le p/200\) and \(K/r\ge4C\). Also \(a(x)\ge Cx\), since \(K\ge Cr\). Thus the infinite construction may choose an arbitrary modulus in the stated range independently at every stage, including after observing the preceding row. The all-scale lower logarithmic exponent remains exactly \(1/7\). This realizes, throughout the range up to a fixed multiple of the terminal height, the universal upper bound \(\min(n,2\lfloor X/M\rfloor)\) for the number of vertices in nonsingleton fibres of a cubic-diameter row.

## Simultaneous attainment at all multiples of the anchor

One row can realize the optimal alias order at every multiple \(dK\) with \(1\le d\le p/(1000r)\). Add to the parameter windows above all \(x=c+z\) and \(x=c-z\) with \(|z-p/9|\le p/400\). These sites are inside \([0,p)\). The four possible centers of \(y\bmod p\) now have numerators \(3,9,2,-2\) in units of \(p/18\). No three of these numerators, with repetitions, sum to a multiple of 18: when all three or just one come from the odd pair \(\{3,9\}\) their sum is odd; with two odd entries their sum before adding \(\pm2\) is \(6,12,18\); three entries in \(\{2,-2\}\) sum to \(\pm2,\pm6\). The total error of three representatives around their centers is at most \(3p/100+3<p/18\) for \(p\ge1000\). Thus the same nonzero-sum condition and the same ordinary \(B_3\) proof apply.

Fix \(d\le p/(1000r)\). There are \(\gg p/(rd)\) different integers \(z\) in the stated interval that are multiples of \(rd\), since its length is \(p/200\). For each such \(z\), the pair \(c\pm z\) has equal square and fourth-power digits and equal remainder by \(r\). The corresponding gap is precisely \(K(2z/r)\), a multiple of \(dK\). Distinct \(z\)'s give disjoint pairs. Since \(K/r\asymp p^2\) and terminal height \(X\asymp p^3\), this lower bound is \(\gg X/(dK)\). This holds for every eligible integer \(d\) on exactly the same row and includes every eligible dyadic supermodulus of \(K\). The upper bound \(2\lfloor X/(dK)\rfloor\) follows directly from distinct positive differences. The original small odd multiples of \(K\), the infinite grafting proof and its physical-scale count are preserved.
