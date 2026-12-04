# Binary correlated masks at the split Gaussian primorial scale

**Theorem.** For each \(r\), let \(p_1,\ldots,p_r\) be the successive rational primes \(1\bmod4\) starting after any fixed cutoff, and choose a Gaussian prime \(\pi_j\) over each \(p_j\). Put \(P=\prod_{j\le r}p_j\). At each residue field \(\mathbf Z[i]/(\pi_j)\), choose two **distinct** digits \(a_j,b_j\). Both colors use the same two elements with the same offsets. The digits can vary with the coordinate and with \(r\).

Let \(C_A,C_B\subseteq\{0,1\}^r\) have sizes \(2^{r-o(r)}\). An actual Gaussian point of color \(A\) realizes the word \(x\) if its \(j\)-th residue is \(a_j\) for \(x_j=0\) and \(b_j\) for \(x_j=1\). Use the same rule for \(B\). Assume every word in \(C_A,C_B\) has a representative in its respective color and all selected representatives lie in a common disk of radius \(R\) satisfying
\[
 4R^2\le P^{1+o(1)}.
\]
No spatial or modular distribution assumption is imposed on those representatives. Then the number \(k\) of actual cross squared distances satisfies
\[
 \boxed{\log_2 k\ \ge\ (1+1/64)r-o(r).}
\]
For one point per word this is an exponentially growing palette-to-size ratio, even for correlated subcodes of subexponential relative density. Additional points preserve the conclusion as a function of \(r\). Their total count can be larger than the number of occupied words, so the ratio conclusion specifically concerns the one-point-per-word model.

The same-offset hypothesis makes the three local difference digits \(0,\pm t_j\) with \(t_j=b_j-a_j\ne0\). Different offsets between the two colors can produce a translated ternary alphabet and require a separate argument. Disjoint physical colors are allowed even when their residue supports coincide. For example, take one centered fundamental-cell representative per word of one color and translate the second set of representatives by a fixed integer multiple of \(\prod\pi_j\) large enough to separate the two cells. This still has \(R=O(\sqrt P)\).

## 1. Prime products and a Gaussian collision inequality

The prime number theorem in the progression gives \(p_j\asymp j\log(j+1)\). Uniformly for every \(S\subseteq\{1,\ldots,r\}\),
\[
 \log\prod_{j\in S}p_j=|S|\log r+o(r\log r).
 \tag{1}
\]
Indeed each positive term in \(\log(p_j/r)\) is \(O(\log\log r)\), and the total negative contribution is \(O(r)\) since \(p_j\ge j\) and \(\sum_{j\le r}\log(r/j)=O(r)\). In particular \(\log P=(1+o(1))r\log r\). A primary source for the fixed-modulus prime estimate is Bennett, Martin, O'Bryant and Rechnitzer, *Explicit bounds for primes in arithmetic progressions*, Theorem 1.1 and its companion estimates, https://personal.math.ubc.ca/~bennett/BeMaObRe-IJM-2018.pdf .

Consider two nonzero actual difference vectors \(v,w\) of the same Gaussian norm \(s\le4R^2\), with ternary residue digits belonging to \(0,\pm t_j\). Write \(T=\{j:p_j\mid s\}\). Let \(N\) be the indices where both residues are nonzero. Let \(E\) be the indices in \(T\) where their zero versus nonzero status agrees. If \(v\ne\pm w\), then
\[
 \left(\prod_{j\in N}p_j\right)\left(\prod_{j\in E}p_j\right)\le2s.
 \tag{2}
\]

To prove this, divide by a Gaussian greatest common divisor \(g\), writing \(v=g a,\ w=g b\). The coprime \(a,b\) have the same norm. Gaussian unique factorization gives \(b=\epsilon\bar a\) with a unit \(\epsilon\in\{\pm1,\pm i\}\). At a split rational prime the two coprime allocations must occupy opposite conjugate factors with matching exponents. Inert and ramified factors cannot appear in coprime equal-norm elements.

At each \(j\in N\), the two residues are equal up to sign and \(g\) is invertible modulo \(\pi_j\). Thus \(\pi_j\) divides one of \(a-\epsilon\bar a,\ a+\epsilon\bar a\). Write \(a=x+iy\). For \(\epsilon=\pm1\), the two relevant integer factors up to Gaussian units are \(2x,2y\), whose absolute product is at most \(2N(a)\). For \(\epsilon=\pm i\), after removing a factor associated to \(1+i\), the two integers are \(x-y,x+y\), whose absolute product is at most \(N(a)\). Neither factor vanishes, since that would imply \(a=\pm\epsilon\bar a\) and \(v=\pm w\). Divisibility of an ordinary integer by \(\pi_j\) implies its divisibility by the rational prime \(p_j\). Distinct \(p_j\) therefore give \(\prod_{N}p_j\le2N(a)\).

At an index in \(E\) where both residues vanish, \(\pi_j\mid g\). Where both residues are nonzero and \(p_j\mid s\), the factor \(\bar\pi_j\) divides both vectors, since \(\pi_j\) does not divide them. Thus \(\prod_Ep_j\mid N(g)\). Multiplication proves (2), since \(N(g)N(a)=s\).

Suppose each vector under consideration has \(m+o(r)\) zero digits, with \(m=\lfloor r/64\rfloor\), and uniformly bounded \(o(r)\) error. Then \(|N|\ge r-2m-o(r)\) and \(|E|\ge |T|-2m-o(r)\). Equations (1), (2) and the disk bound imply
\[
 |T|\le4m+o(r) \tag{3}
\]
whenever a norm has two such representatives that are not antipodal. If all representatives are equal up to sign, there are at most two residue words for that norm.

## 2. A fixed zero mask allows only subexponentially many sign words per norm

Select at most one actual difference vector for each ternary word. Fix a norm \(s>0\) and a zero set \(Z\) of size \(m'=m+o(r)\). Necessarily \(Z\subseteq T\). Any two vectors \(v,w\) under consideration then yield binary sign words of length \(l=r-m'\) on the other coordinates. Let \(J\) consist of their matching sign positions.

For \(j\in J\), \(v\equiv w\not\equiv0\bmod\pi_j\). Reducing \(v\bar v=w\bar w\) modulo \(\pi_j\) and cancelling the nonzero residue gives \(\bar v\equiv\bar w\bmod\pi_j\). Conjugating gives the congruence modulo \(\bar\pi_j\) as well. Therefore the full rational Gaussian integer \(p_j\) divides \(v-w\), including the case \(p_j\mid s\). For \(j\in Z\), \(\pi_j\mid v-w\). Distinct words give \(v\ne w\), so
\[
 \left(\prod_{j\in Z}\sqrt{p_j}\right)\left(\prod_{j\in J}p_j\right)
 \le |v-w|\le4R.
\]
Using (1) and the radius hypothesis shows \(|J|\le l/2+o(r)\). Hence the fixed-zero sign words form a binary code of minimum Hamming distance at least \(l/2-o(r)\).

Such a code has size \(2^{o(r)}\), uniformly here since \(l/r\to63/64\). For any fixed \(\eta>0\), retain the most frequent pattern of \(\lceil\eta l\rceil\) prescribed coordinates. This loses a factor at most \(2^{\lceil\eta l\rceil}\). The remaining length is at most \((1-\eta)l\), and the minimum distance is unchanged. For a binary code of size \(M\) and length \(L\), the sum of pairwise distances over unordered pairs is at most \(LM^2/4\), by summing the products of the two bit counts in each position. At shortened length \(L\) and distance \(d>L/2\), this bounds \(M\le 2d/(2d-L)=O_\eta(1)\). Letting \(\eta\downarrow0\) proves the claim.

If a norm has a non-antipodal pair, (3) leaves at most \(2^{4m+o(r)}\) possible zero sets, and each gives \(2^{o(r)}\) sign words. Otherwise its multiplicity is at most two. Uniformly, a norm accounts for at most \(2^{4m+o(r)}\) of our words with \(m+o(r)\) zeros.

## 3. Full products and correlated subcodes

For full binary products, every one of the \(\binom rm 2^{r-m}\) ternary words with \(m\) zeros occurs as an actual cross difference. At a zero position choose equal digits in the two words, and at a nonzero position choose the ordered pair giving the prescribed sign. Selecting any realizing point pair gives one actual vector per word. As \(\binom rm\ge(r/m)^m\ge64^m\) for \(m\ge1\), there are at least \(2^{r+5m}\) words. Dividing by the norm multiplicity from section 2 gives \(k\ge2^{r+m-o(r)}\).

For correlated subcodes write \(|C_A|=2^{r-o(r)}\) and similarly for \(C_B\). A uniform binary vector is within \(o(r)\) Hamming steps of \(C_A\) with probability tending to one. For detail, its distance \(F\) to \(C_A\) changes by at most one upon changing one bit. The bounded-difference inequality gives
\[
 |C_A|/2^r=\Pr(F=0)\le\exp(-2(\mathbf EF)^2/r).
\]
Hence \(\mathbf EF=o(r)\), and Markov's inequality gives a deterministic \(s_r=o(r)\) such that \(\Pr(F\le s_r)\to1\). The same holds for \(C_B\) with a common choice of \(s_r\). The displayed concentration inequality follows directly by exposing the independent bits: each centered conditional expectation increment has conditional range length at most one, and its conditional exponential moment is at most \(\exp(t^2/8)\) by convexity of the exponential on an interval. Multiplying these bounds and optimizing the exponential Markov parameter gives the stated lower-tail inequality.

Choose \(X\) uniform on the binary cube and independently choose a uniform set \(Z\) of \(m\) indices. Let \(Y\) agree with \(X\) on \(Z\) and be its bitwise opposite elsewhere. Both marginals are uniform and their ternary difference word is uniform on the entire \(m\)-zero layer. With probability \(1-o(1)\), nearest mask points \(X'\in C_A,\ Y'\in C_B\) together change at most \(2s_r=o(r)\) coordinates. Thus a \(1-o(1)\) fraction of the initial ternary words has at least one realization which changes in \(o(r)\) positions to a word produced by the actual masks. Any resulting word has at most \(\sum_{j\le2s_r}\binom rj2^j=2^{o(r)}\) possible initial words at that distance. Consequently at least \(2^{r+5m-o(r)}\) distinct ternary words occur, each with \(m+o(r)\) zeros, where the error is uniform. Applying sections 1 and 2 again proves the theorem.

This argument uses norm equality for individual Gaussian vectors in preasymptotic disks. Its bounds apply to incomplete sectors whenever the stated numbers of distinct mask words are occupied. It leaves different local offsets, substantially smaller code rates, much larger disks, and several points per residue word as separate construction cases.
