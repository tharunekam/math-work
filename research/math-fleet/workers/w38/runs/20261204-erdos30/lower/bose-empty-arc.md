# An empty arc of length \(2b-2\) in every quadratic Bose ruler

Let \(b\ge3\) be a prime power, \(F=\mathbb F_b\), \(E=\mathbb F_{b^2}\), and \(g\) any generator of \(E^\times\). Choose \(\theta\in E\setminus F\) and identify the affine line \(\theta+F\) with the exponents of its elements in base \(g\). The resulting \(b\) marks form a cyclic Sidon set of order \(M=b^2-1\).

There is a translate in which the first \(2b-2\) exponents contain no marks. Consequently the actual integer Sidon maximum satisfies
$$
h\bigl((b-1)^2\bigr)\ \ge\ b .
$$
The statement applies to every choice of generator, including every unit dilation. The lower bound also holds throughout the interval from \((b-1)^2\) through \(b^2-1\), by monotonicity. The previously verified augmentation gives the additional mark at \(b^2\).

**A finite-grid fact.** A polynomial over \(F\) of total degree less than \(2(b-1)\) that is nonzero at the origin must also be nonzero elsewhere in \(F^2\). Indeed every monomial in such a polynomial has an exponent \(e<b-1\) in at least one variable. The sum of \(z^e\) over \(z\in F\) is zero, including \(e=0\) because the field has characteristic dividing \(b\). For \(1\le e<b-1\), scaling by a generator of \(F^\times\) proves the assertion. Hence the sum of all polynomial evaluations on the grid is zero. A function supported just at the origin with nonzero value there has nonzero sum. This is the polynomial argument underlying the Jamison–Brouwer–Schrijver punctured affine-plane bound. [Finite-plane covering theorem](https://doi.org/10.1007/s10801-009-0204-1)

Define the \(F\)-linear functional \(\ell:E\to F\) by \(\ell(u+v\theta)=v\). Then \(\ell=1\) cuts out exactly \(\theta+F\). For \(L=2b-2\), consider the polynomial in the two coordinates of \(x\in E\)
$$
P(x)=\prod_{i=0}^{L-1}(1-\ell(g^ix)).
$$
It takes the value \(1\) at the origin. Its degree-\(L\) homogeneous component is the product of the \(L\) homogeneous linear terms. That component vanishes at every point of \(E\). Indeed \(L\ge b+1\), and the classes of \(g^0,\ldots,g^b\) run through all of \(E^\times/F^\times\). For each \(x\ne0\) some \(g^ix\) with \(0\le i\le b\) belongs to \(F^\times\) and hence has \(\ell(g^ix)=0\). The same vanishing at zero is immediate.

Subtract the top component. The resulting polynomial agrees with \(P\) everywhere and has total degree less than \(2(b-1)\). The grid fact now supplies \(x\in E^\times\) with \(P(x)\ne0\). Write \(x=g^t\). None of the consecutive powers \(g^{t+i}\), \(0\le i<L\), lies in \(\theta+F\). Its complementary arc has \(M-L=(b-1)^2\) sites and contains all \(b\) marks. Translating that arc to \([1,(b-1)^2]\) preserves the Sidon property for integer sums, since equality of integer sums implies equality of their residues and representatives are unique on this arc.

The improvement from strict degree \(L<2(b-1)\) to equality uses the complete set of projective directions in the interval. The argument gives an absolute surplus of one over the square root at these squares. It leaves open whether the surplus over the square root is unbounded.
