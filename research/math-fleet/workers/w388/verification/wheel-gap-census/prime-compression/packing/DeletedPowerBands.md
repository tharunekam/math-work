# Full long covers with specified prime power bands omitted

Let \(x\) tend to infinity and fix \(1/2<a<b<3/4\). There are absolute constants \(c,C>0\) such that a consecutive interval of length \(\gg x\log x\log_3x/\log_2x\) can be covered using only the primes
\[
 \{p:p\le Cx\}\setminus [x^a,x^b].
\]
Thus the original Ford–Green–Konyagin–Maynard–Tao lower order for the cutoff Jacobsthal function persists after removing an entire prescribed power band of prime divisors. Translating the interval to start at 1 adjusts each retained residue by the same translation. Every assignment imposed on the removed primes is then immaterial. All constants are independent of \(x\); the point at which the estimates apply can depend on \(a,b\).

## The events from the original long-gap proof

Use the notation in Ford, Green, Konyagin, Maynard and Tao, *Long gaps between primes*, §§3, 4 and 6. Put \(L=\log x\), \(y=cxL\log_3x/\log_2x\), \(z=x^{\log_3 x/(4\log_2 x)}\). Their small random primes are \(S=\{s:L^{20}<s\le z\}\), their final hypergraph primes are \(P=\{p:x/2<p\le x\}\), and \(Q\) is the set of primes in \((x,y]\). In the proof of Theorem 4 after (6.10), the residues at the primes in \(S\) are independent uniform classes. The probability that any fixed integer avoids them all is therefore
\[
 \sigma=\prod_{s\in S}(1-1/s)=L^{-1+o(1)}
\]
by the computation leading to (6.11). This marginal statement holds even for an integer divisible by some \(s\in S\). By their Theorem 4 and the deduction immediately following (4.29), with probability \(1-o(1)\) the chosen \(S\)-classes admit \(P\)-classes that leave \(O(x/L)\) elements of \(Q\) uncovered. Here \(c\) is chosen as in the original deduction of Theorem 2. Only this published high-probability and existential statement is used. [Original proof](https://doi.org/10.1090/jams/876)

## Counting the extra composites

Use class zero for every prime through \(x\) outside \(S\), \(P\) and the omitted set \(B=[x^a,x^b]\cap\mathbb P\). For large \(x\), \(B\subset(z,x/2]\). A surviving integer \(n\in(x,y]\) is prime, is \(z\)-smooth, or takes the form \(pm\) with \(p\in B\) and \(m\) \(z\)-smooth. Indeed, if \(n\) has any prime factor above \(x/2\), its cofactor is at most \(2y/x<L^{20}\); a cofactor greater than 1 has a retained prime divisor of zero class. Otherwise every prime divisor above \(z\) must lie in \(B\). Two of them, counted with multiplicity, would have product at least \(x^{2a}>y\).

The original proof in §3 bounds the total number of \(z\)-smooth integers through \(y\) by \(yL^{-4+o(1)}=o(x/L)\). For the new products, before applying any random rows there are at most
\[
 \sum_{p\in B}\Psi(y/p,z)\le yL^{-4(1-b)+o(1)}\sum_{p\in B}1/p\ll_{a,b}yL^{-4(1-b)+o(1)}.
\]
Here \(\Psi(H,z)\) counts the \(z\)-smooth integers through \(H\). The de Bruijn estimate employed by the original authors gives \(\Psi(H,z)\le H\exp[-u\log u+O(u\log\log(u+2))]\), \(u=\log H/\log z\), uniformly in this range of \(H\). As \(y/p=x^{1-t+o(1)}\) for \(a\le t\le b\), the log-power saving is at least \(4(1-b)-o(1)\). The prime reciprocal sum over this fixed exponent interval is bounded. The candidates are a deterministic set before sampling the \(S\)-classes.

By linearity of expectation, at most \(yL^{-1-4(1-b)+o(1)}=o(x/L)\) of these new products survive the \(S\)-classes on average. The strict hypothesis \(b<3/4\) supplies the power margin. Markov's inequality gives probability \(1-o(1)\) that the extra survivors number at most \(x/L\). Intersect this event with the high-probability event for the prime vertices \(Q\). Choose the \(P\)-rows guaranteed for that common \(S\). The remaining composite and prime sites now total \(O(x/L)\). The original final reserve of primes \(x<p\le Cx\), with \(C\) a sufficiently large absolute constant, supplies one fresh prime per remaining site. This covers the translated interval of \(\lfloor y\rfloor-\lfloor x\rfloor\) positions while all \(B\)-rows are absent.

## Multiple bands

More generally let \(B\subset[x^a,x^b]\cap\mathbb P\) for some fixed \(0<a<b<1\). Suppose there is a fixed \(\delta>0\) such that every product \(d\le y\) of primes in \(B\), with repetitions permitted, satisfies \(d\le x^{3/4-\delta}\). Every new candidate has the form \(dm\) with \(m\) \(z\)-smooth, and the same argument gives \(\Psi(y/d,z)\ll(y/d)L^{-1-4\delta+o(1)}\). The weights satisfy \(\sum_{d\le y}1/d=O_{a,b}(1)\), since each product has at most \(\lfloor2/a\rfloor\) prime factors and \(\sum_{p\in B}1/p=O_{a,b}(1)\). After the independent \(S\)-rows the error is again \(o(x/L)\).

For instance one may omit **both** exponent intervals \([0.34,0.36]\) and \([0.68,0.73]\). A single factor then has exponent at most \(0.73\); two small factors have exponent at most \(0.72\); three small factors or any other product of at least two factors has exponent at least \(1.02\) and cannot be at most \(y=x^{1+o(1)}\). This fixed positive separation justifies the stated uniform smooth-number bound.

The proof uses the published FGKMT high-probability event, their smooth-number estimate and the original prime repair. It asserts a consequence for specified omitted sets and makes no priority claim. It establishes a structural lower bound; the explicit asymptotic order in Erdős 687(i) remains open.
