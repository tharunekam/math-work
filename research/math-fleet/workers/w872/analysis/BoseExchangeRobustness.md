# Disjoint integer witnesses around the Bose–Chowla set

Let \(q\) be a prime power, \(M=q^3-1\), and \(A\subseteq[0,M-1]\) the canonical integer representatives of the cubic Bose–Chowla set. Partition the integer interval into ten consecutive blocks whose sizes differ by at most one. There are absolute constants \(c,C>0\) such that, for all sufficiently large \(q\), an exceptional set of at most \(Cq\) integers has the following property. Every integer \(y\in[0,M-1]\setminus A\) outside that set has at least \(cq^2\) ordered representations
\[
 y=a_1+a_2+a_3-b_1-b_2
\]
by five distinct elements of \(A\) in the block of \(y\). At least \(cq\) of these representations have pairwise disjoint five-element supports, after decreasing \(c\) if necessary. Thus inserting any such \(y\) into the set after erasing fewer than \(cq\) arbitrary old labels produces an integer triple-sum collision. One exceptional set works for every choice of erased labels and every block, including its endpoints.

## The finite-field input

Fix a generator \(g\) of \(\mathbb F_{q^3}^\times\) and an element \(\theta\) of degree three over \(\mathbb F_q\). The cyclic set \(A=\{\log_g(\theta+t):t\in\mathbb F_q\}\) has \(q\) elements. Equality of two three-term sums modulo \(M\) equates the evaluations at \(\theta\) of two split monic cubics. Their difference has degree at most two, so the cubics and their multisets of roots agree. Katz's Theorem 1 bounds the nonprincipal Fourier coefficients of \(1_A\) by \(2\sqrt q\). Indeed each frequency gives a multiplicative character of the full extension field evaluated along \(\theta+\mathbb F_q\). [Katz, *An Estimate for Character Sums*, JAMS 2 (1989), 197–200, Theorem 1](https://web.math.princeton.edu/~nmk/old/estcharsums.pdf). [Nathanson, *The Bose–Chowla argument for Sidon sets*, JNT 238 (2022), 133–146, Theorem 1](https://www.theoryofnumbers.com/melnathanson/pdfs/nath2022-198.pdf).

## Localizing the five-fold count

Use unnormalized convolution and Fourier transforms on \(G=\mathbb Z/M\mathbb Z\), with inverse transform divided by \(M\). Write \(\widetilde f(x)=f(-x)\). For a block \(I=[L,L+n-1]\), put \(H=\lfloor(n+1)/2\rfloor\), \(p=L+H-1\), and \(J=[0,H-1]\). Set
\[
 w(p+u)=\frac{(1_J*\widetilde{1_J})(u)}{H}.
\]
This nonnegative weight is supported on \([p-H+1,p+H-1]\subseteq I\). It equals \(1-|u|/H\) there and is bounded by one. Its Fourier coefficients have absolute values \(|\widehat{1_J}|^2/H\), so \(\sum_k|\widehat w(k)|=M\). Let \(\rho=q/M\), \(F=w1_A\), \(D=\rho w\), and \(E=F-D\). Fourier completion of this product, followed by Katz's bound, gives
\[
 \|\widehat E\|_\infty
 \le M^{-1}\|\widehat{1_A-\rho}\|_\infty\sum_k|\widehat w(k)|
 \le 2\sqrt q .
\]

For real \(f\) write \(R_f=f^{*3}*\widetilde f^{*2}\). Its transform is \(\widehat f^3\overline{\widehat f}^{\,2}\). The model \(R_D(y)\) is uniformly at least \(c_0q^2\) throughout \(I\), for some absolute \(c_0>0\). To check the endpoints as well, write \(Y=y-p\), so \(|Y|\le H\). Choose \(a_1,a_2\) independently within \(H/40\) of \(p+Y/5\), and \(b_1,b_2\) independently within \(H/40\) of \(p-Y/5\). Then \(a_3=y+b_1+b_2-a_1-a_2\) is within \(H/10\) of \(p+Y/5\). All five weights are at least \(1/2\). There are \(\gg H^4\) integer choices and \(\rho^5 H^4\asymp q^5/M\asymp q^2\).

The mixed terms in \(R_F-R_D-R_E\) have total pointwise magnitude \(O(q^{3/2})\). Each transformed monomial with \(j\in\{1,2,3,4\}\) copies of \(\widehat D\) or its conjugate is bounded under inverse Fourier transform by
\[
 \frac{(2\sqrt q)^{5-j}}{M}\sum_k|\widehat D(k)|^j
 \le \frac{(2\sqrt q)^{5-j}q^j}{M}.
\]
Here \(\sum_k|\widehat D(k)|=q\) and \(\|\widehat D\|_\infty\le q\). The highest exponent occurs at \(j=4\).

The pure error has squared spatial norm
\[
 \sum_y |R_E(y)|^2
 =M^{-1}\sum_k|\widehat E(k)|^{10}
 \le (2\sqrt q)^8\sum_x|E(x)|^2
 \le 256q^5 ,
\]
by Parseval and \(\sum_x|E(x)|^2\le\sum_x|1_A(x)-\rho|^2=q-q^2/M\). Equivalently one can bound the sixth moment first. Positivity and cyclic \(B_3\) give \(M^{-1}\sum_k|\widehat F(k)|^6\le6q^3\) by counting ordered triple pairs. The analogous model moment is at most \(q^6/M\), giving \(M^{-1}\sum|\widehat E|^6=O(q^3)\) and the same tenth-moment order. Consequently \(|R_E(y)|>c_0q^2/2\) for at most \(O(q)\) residues. Outside these residues \(R_F(y)\gg q^2\) for large \(q\), and the count without weights is at least this large. The ten blocks have a combined exceptional set of size \(O(q)\). Each contributing equality is an integer equality because the two integer sums \(a_1+a_2+a_3\) and \(y+b_1+b_2\) lie in the same interval of diameter \(3(n-1)<M\).

## Distinct labels and disjoint witnesses

In a \(B_3\) set an equality \(s=u+v-z\) with \(z\notin\{u,v\}\) determines \(z\) and the unordered pair \(\{u,v\}\) uniquely among representations of that form. This follows by moving the two negatives in any two representations across the equality and applying triple-sum uniqueness.

Fix a good \(y\notin A\). A cross-side repetition \(a_i=b_j\) costs at most \(12q\) ordered tuples in total. Choose the two positions in six ways and their common label in at most \(q\) ways. The other labels represent \(y\) by a proper signed expression in at most two orders. After these tuples are discarded, a specified repeated positive pair of value \(t\) leaves the proper equation \(b_1+b_2-a_k=2t-y\). This costs at most \(2q\) tuples for each of the three position pairs. Repeated negatives cost at most \(6q\) tuples, by fixing their common value and using triple-sum uniqueness on the positives. At least a constant times \(q^2\) ordered representations with five distinct old labels remain.

Among these representations, an old label \(t\) in a specified positive slot occurs at most \(2q\) times. Fix one other positive label \(u\) and apply signed uniqueness to \(b_1+b_2-a_k=t+u-y\). In a specified negative slot it occurs at most \(6q\) times by fixing the other negative and recovering the unordered positive triple. Its total incidence is at most \(18q\). Greedily keeping a representation and removing all representations that meet its five labels eliminates at most \(90q\) ordered tuples at each step. This yields the claimed disjoint family and simultaneous erasure bound.

The earlier W34 manuscripts *Four-label mixing for folded Bose–Chowla triples* and *Local integer densities in a compressed Bose–Chowla construction* use the same Katz estimate and the narrow-interval carry observation. They bound retained density after quotienting the cyclic construction. The assertion here concerns outside integer targets in the full, uncompressed construction, with a finite exceptional-set bound and disjoint witnesses at each good target. It gives an obstruction to bounded and sublinear exchanges at the density-one construction. An interval upper bound for general \(B_3\) sets would require further input.

## A Fourier criterion for general integer sets

Let \(A\subseteq[0,M-1]\) be any integer \(B_3\) set of size \(m\ge1\), and measure its Fourier bias on \(\mathbb Z/M\mathbb Z\) by \(\Delta=\max_{k\ne0}|\widehat{1_A}(k)|\). There are absolute constants \(c_1,c_2,C>0\) such that the following holds for sufficiently large \(M\). If \(\Delta\le c_1m\), then all but
\[
 C\frac{\Delta^8M^2}{m^9}
\]
outside sites have at least \(c_2m^5/M\) ordered integer representations in their block and at least \(c_2m^4/M\) witnesses with mutually disjoint old-label supports. An individual witness may repeat an old label. If \(m^4/M\) exceeds a sufficiently large absolute constant, both lower bounds hold with five distinct old labels per witness, after decreasing \(c_2\).

Indeed, repeat the triangular cutoff with \(\rho=m/M\). Its model now contributes at least \(c_0m^5/M\) throughout a block. Completion gives \(\|\widehat E\|_\infty\le\Delta\). Each mixed term containing \(j\) model factors has magnitude at most \(\Delta^{5-j}m^j/M\), so their total is at most \(30(\Delta/m)m^5/M\) when \(\Delta\le m\). Choose \(30c_1\le c_0/4\). Parseval gives \(\sum_y|R_E(y)|^2\le\Delta^8m\). Counting residues where \(|R_E(y)|\ge c_0m^5/(4M)\) and summing over the ten blocks gives the displayed exceptional-set bound. This argument uses no cyclic triple-sum uniqueness. The integer lift inside each block permits the signed and triple uniqueness arguments for the original integer set.

For \(y\notin A\), all cross-side cancellations together cost at most \(12m\) tuples by the signed uniqueness argument above. Among the remaining tuples, even allowing repetitions on a single side, at most \(18m\) contain a specified old label. Hence any old label meets at most \(30m\) of all ordered representations. Greedy selection removes at most \(150m\) tuples per witness and gives the claimed matching. Each representation obstructs insertion because the triple containing \(y\) differs from the one consisting solely of old labels. To obtain five distinct labels, discard at most \(24m\) tuples as in the preceding section. If \(m^4/M\) stays bounded, an increasing number of disjoint witnesses does not follow. At a good site the positive representation count still guarantees at least one witness.

For an inverse statement let \(T\) count outside sites that can each be inserted into a \(B_3\) set after erasing fewer than \(c_2m^4/M\) labels from \(A\). The erasures may depend on the site. If \(\Delta\le c_1m\), every such site is exceptional, so \(T\le C\Delta^8M^2/m^9\). Equivalently,
\[
 \Delta\gg (T m^9/M^2)^{1/8}.
\]
This last inequality also holds when \(\Delta>c_1m\), since \(T,m\le M\). In the cubic regime \(M\asymp m^3\), square-root Fourier bias \(\Delta=O(\sqrt m)\) leaves at most \(O(m)\) exceptional sites and supplies \(\Omega(m)\) disjoint witnesses at every other outside site.
