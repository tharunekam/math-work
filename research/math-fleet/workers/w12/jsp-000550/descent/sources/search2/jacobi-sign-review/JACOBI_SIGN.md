# The permutation sign on an odd abelian group and the ideal residue symbol

Let $A=\bigoplus_{i=1}^r\mathbb Z/d_i\mathbb Z$ with positive odd $d_1\mid\cdots\mid d_r$. A column vector $x$ is acted on by an integral matrix $T$ by $x\longmapsto Tx$, reducing the $i$th component modulo $d_i$. This is well defined if and only if $d_i\mid T_{ij}d_j$ for all $i,j$. Put $d_0=1$ and $T_i=(T_{uv})_{i\le u,v\le r}$. For an automorphism,
\[
                \operatorname{sgn}(T\text{ on }A)=
               \prod_{i=1}^r\left(\frac{\det T_i}{d_i/d_{i-1}}\right),       \tag{1}
\]
where the symbol on the right is the ordinary integer Jacobi symbol. Any numerator with denominator one contributes $1$. The right side vanishes for a well-defined nonautomorphism. Its value is independent of the chosen integer representatives since all changes in row $u$ are multiples of $d_u$, and $d_i/d_{i-1}$ divides $d_u$ throughout $T_i$.

## Filtration proof

If $H$ is a $T$-stable subgroup and $T$ is an automorphism of the finite group $A$, it permutes the cosets of $H$. With one representative chosen for each coset, the block permutation contributes $\operatorname{sgn}(T_{A/H})^{|H|}$. Inside each fiber the induced map is $T_H$ followed by a translation. Translation has odd order on $H$, hence positive permutation sign. There are an odd number of fibers, all of odd size. Thus the sign on $A$ is the product of those on $A/H$ and $H$. This gives multiplicativity through any invariant filtration, including the prime-primary direct decomposition.

Fix an odd $p\mid d_r$ and put $e_i=v_p(d_i)$. The CRT coordinates on $A_p$ are reductions modulo $p^{e_i}$ of the original coordinates. They give precisely the same integer matrix action: from $v_p(T_{ij})+e_j\ge e_i$ the output mod $p^{e_i}$ depends only on those residues. In $p^jA_p/p^{j+1}A_p$ the vectors $p^j$ times the original basis vectors with $e_i>j$ form a basis over $\mathbb F_p$. They form a trailing interval because the invariant factors are ordered; the induced matrix is the corresponding principal block of $T$ modulo $p$. The block $T_i$ contributes for $e_{i-1}\le j<e_i$, taking $e_0=0$. Equal exponents contribute no level at their boundary.

The sign of an invertible $h\times h$ matrix on the set $\mathbb F_p^h$ equals the Legendre symbol of its determinant. A transvection has odd order and sign $+1$. Scaling one coordinate by $u\ne0$ repeats the permutation on $\mathbb F_p$ an odd $p^{h-1}$ times. On $\mathbb F_p^\times$ multiplication by a primitive element is a cycle of even length with sign $-1$, and on powers of that element the sign is exactly its quadratic character. Transvections and these coordinate scalings generate the invertible matrices by elimination (a swap is a product of transvections and a sign scaling). Taking the product over levels and primes gives (1), since $v_p(d_i/d_{i-1})=e_i-e_{i-1}$. Conversely a well-defined endomorphism with invertible maps on every graded quotient is invertible by induction through the filtration. Thus a nonunit map is detected by a zero Jacobi factor. The determinant of the full integral matrix need not be coprime to $|A|$: on $A=\mathbb Z/3\oplus\mathbb Z/15$, $T=\operatorname{diag}(5,2)$ is an automorphism with sign $-1$ and determinant $10$.

## Interpretation for an odd ideal

Let $\mathcal O$ be the ring of integers of a number field, $I$ a nonzero integral ideal of odd norm, and $b\in\mathcal O$ a unit modulo $I$. Then
\[
         \operatorname{sgn}(z\mapsto bz\text{ on }\mathcal O/I)
            =\left(\frac bI\right)
            :=\prod_{\mathfrak p^e\parallel I}
                  \chi_{\mathcal O/\mathfrak p}(\bar b)^e.               \tag{2}
\]
CRT separates the prime-power ideal factors, all with odd size. The additive quotients $\mathfrak p^j/\mathfrak p^{j+1}$, $0\le j<e$, are one-dimensional over $\mathbb F_q=\mathcal O/\mathfrak p$ because the local ring is a DVR. Multiplication by $b$ induces the scalar $\bar b$ on every layer. As a linear map over $\mathbb F_p$, for $q=p^f$, its determinant is the field norm $\bar b^{(q-1)/(p-1)}$. Its Legendre symbol equals $\bar b^{(q-1)/2}$, the quadratic character in $\mathbb F_q$. Apply filtration multiplicativity again to obtain (2), including all ramified and higher residue-degree primes with their actual ideal exponents. The unit ideal contributes one. The same statement holds for $b$ specified as a unit in every $\mathcal O_{\mathfrak p}$ for $\mathfrak p\mid I$ by choosing its CRT residue modulo $I$.

For column ideal lattice $H$ in an integral ambient basis, let $UHV=D$ be a Smith decomposition with positive ordered diagonal $D$. If $B$ denotes multiplication by $b$ in the ambient basis, then the quotient coordinates are $Ux$ and the action is $T=UBU^{-1}$. The right matrix $V$ changes the lattice generators only. A row-basis implementation must transpose consistently. Applying (1) to $T$ computes (2) with integer Smith form, determinants and Euclidean Jacobi evaluations; the proof uses prime factorizations, but the evaluation does not require factoring the ideal or its norm. Preserving the ideal lattice and verifying that the residue of $b$ is a unit are necessary. For instance in $\mathbb Z[i]$ take $I=(2+i)$ and $b=1+2i$. Both absolute norms are five, but $i\equiv-2\pmod I$ and $b\equiv2\pmod I$ is a unit with symbol $-1$.

The accompanying stdlib controls independently enumerate point permutations, include nonautomorphisms as zero, and compute local characters in Gaussian and ramified quadratic examples. The sign identity and ideal interpretation validate the indicated arithmetic operation. They do not by themselves compute a Cassels–Tate pairing entry or its other local factors.
