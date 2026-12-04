# A three-term basis with separated two-term sums

There is a set of positive integers \(S\) for which every sufficiently large integer is the sum of three members of **every prescribed tail** of \(S\), yet no two members of \(2S_{\rm tail}\) differ by one. There is such an example with \(2S\) of upper Banach density zero, so that shortest length is three off a set of upper Banach density zero. This settles a proposed auxiliary implication in the negative. The example has infinitely many actual two-coin ties and does not refute MO489584.

## A finite cyclic certificate

Set \(K=10100\). For \(0\le i<100\), put \(b_i=i+100((i-2^i)\bmod101)\). Let \(a_i=b_i+K\epsilon_i\) in \(\mathbb Z/(2K)\), where the bits \(\epsilon_i\), in index order, are

~~~text
1101111110010010100110111011100010110100000100110110101101101000011000000110011111010110001001011000
~~~

For \(A=\{a_i\}\), the two finite identities needed are \(3A=\mathbb Z/(2K)\) and \(2A\cap(2A+K)=\varnothing\). The [exact verifier](verify_separated_three_basis.py) computes these with integer addition, reduction modulo \(2K\), and sets. It independently computes the final sumsets below as well.

The separation also follows directly. The \(b_i\) are Sidon modulo \(K=100\cdot101\). If \(b_i+b_j=b_k+b_l\bmod K\), reduction modulo 100 gives equality of \(2^i2^j\) and \(2^k2^l\) modulo 101. Reduction modulo 101 gives equality of the corresponding sums. The two unordered pairs of roots of the resulting quadratic over the field coincide. Since 2 has order 100 modulo 101, the unordered pairs of indices coincide. Thus a pair-sum in \(A\) cannot have another pair-sum differing by \(K\). The lift bits serve only to ensure that the triple sums hit both lifts of each residue.

In \(G=\mathbb Z/(8K)\) put
\[
 C=\{4a,\ 4a+4K+1 : a\in A\}.
\]
Every element of \(3C\) with precisely \(j\) shifted summands is of the form \(4t+j(4K+1)\) for \(t\in 3A\), and all these elements occur. As \(j=0,1,2,3\), the four choices exhaust \(G\). Writing \(T=2A\), the pair sums in \(C\) have the three respective forms
\[
                 4t,\qquad 4(t+K)+1,\qquad 4t+2,\qquad t\in T .
\]
No member is 3 modulo 4. Consecutive residues of the listed forms would require \(T\cap(T+K)\ne\varnothing\). Hence \(2C\cap(2C+1)=\varnothing\) cyclically. The exact cardinalities of \(C,2C,3C\) are \(200,15150,80800\).

Taking all positive integers in the residue classes \(C\) gives the first asserted cofinite three-term basis, even after deletion of any finite initial segment. For each residue pick one representing triple. Lifting its summands by independent positive multiples of \(8K\) realizes every sufficiently large total in that residue with all summands past the desired cutoff.

## A sparse basis whose triples cover every tail

Let \(D_i\) contain every nonnegative integer with binary digits only in positions congruent to \(i\bmod3\). Write \(D=D_0\cup D_1\cup D_2\), \(P=\{2^j:j\ge0\}\), and \(E=D+P\). Every sufficiently large \(n\) has a representation by three elements of \(E\), each greater than \(n/8\). Choose a power \(u\) in \((n/8,n/4]\). Split \(n-3u\) into its three binary-position classes, say \(d_0+d_1+d_2\), and use \(d_i+u\).

Moreover \(2E\) has upper Banach density zero. For unlike classes, a sum \(d_i+d_j\) has no bits in the third class. Two numbers from the same class produce digits only in that class and its cyclic successor, since each carry stops at the next position. Thus modulo \(2^{3k}\) all of \(2D\) occupies at most \(3\cdot2^{2k}\) residues. Since \(P\) occupies at most \(3k+1\) residues, \(2E=2D+2P\) occupies at most \(3\cdot2^{2k}(3k+1)^2\). The ratio to \(2^{3k}\) tends to zero. For each fixed modulus this ratio bounds upper Banach density by periodic counting, uniformly in interval location.

Let \(M=80800\), take \(C\)'s representatives in \([0,M-1]\), and set \(S_0=ME+C\). For each residue of \(n\bmod M\) fix a triple \(c_1,c_2,c_3\in C\) with this sum modulo \(M\). Then \((n-\sum c_i)/M\) tends to infinity and is the sum of three comparable elements of \(E\) by the preceding construction. Consequently every tail of \(S_0\) represents all sufficiently large \(n\) by exactly three terms. All its two-term sums lie in \(2C\bmod M\), so consecutive two-term sums are impossible. Also \(2S_0\) is a finite union of translates of \(M(2E)\), of upper Banach density zero. The same is true of \(S_0\), since a fixed translate of \(E\) is contained in \(2E\).

One may add a finite initial interval to \(S_0\) so that all positive numbers have shortest length at most three and each coin \(s\) has a successor at most \(2s\). Indeed \(M2^j+c\in S_0\) for a fixed \(c\in C\) and every \(j\), and successive elements on this sequence have ratio at most two. Choose the initial interval to cover the finite small range up to three-term coverage and the first element of this sequence. The resulting \(S\) retains upper-Banach-zero one- and two-term totals after finitely many translates of \(S_0\) are added to \(2S_0\). In particular \(S\) has unbounded gaps, and its shortest length equals three outside an upper-Banach-zero set. The tail separation persists after the finite initial interval is removed.

**Why this does not satisfy unique shortest representation.** Choose distinct \(c_1,c_2\in C\) congruent to 1 modulo 4 and arbitrary distinct sufficiently large \(e_1,e_2\in E\). The pairs
\[
 \{Me_1+c_1,Me_2+c_2\},\qquad \{Me_1+c_2,Me_2+c_1\}
\]
are different and have the same total, which is 2 modulo 4. All sufficiently large coins are 0 or 1 modulo 4, so these are both shortest. The same construction also repeats the fixed positive difference \(|c_1-c_2|\) infinitely often. Global shortest uniqueness and the source's bound on individual coin-difference multiplicity remain essential constraints in any argument based on this endpoint.
