# A prime-modulus counterexample for cyclic convolution

At $n=2$ and $N=7$, two strictly positive, nonconstant vectors have constant cyclic convolution. This answers Jonathan Love’s prime-modulus follow-up to Phan’s MathOverflow question about ordinary convolution. The modulus is prime and satisfies the required $N>2n+1$. ArchiMa gave the earlier even-modulus example. [MathOverflow question and follow-up discussion](https://mathoverflow.net/questions/512339/an-inequality-related-to-the-unfair-0-1-polynomial-conjecture/512453#512453)

## The counterexample

For a finite real vector $u$, define

$$
F(u)=\left(\sum_i u_i\right)\left(\sum_i u_i^3\right)
     -\left(\sum_i u_i^2\right)^2.
$$

Grouping the terms of the expanded products by unordered index pairs gives

$$
F(u)=\sum_{i<j}\left(u_i u_j^3+u_j u_i^3-2u_i^2u_j^2\right)
    =\sum_{i<j}u_i u_j(u_i-u_j)^2.
$$

Thus $F$ vanishes on constant vectors and is strictly positive on every strictly positive, nonconstant vector.

Let $p(T)=T^3-T^2-2T+1$. Since $p(1)=-1$ and $p(2)=1$, choose a root $1<t<2$. Set $a=t^2-1$, so $0<a<3$ and $(t-1)a=t$. Take

$$
x=(1,t,1),\qquad y=(4,5,4-t,4+a,4-a,4+t,3).
$$

Both vectors are strictly positive. Index $y$ modulo seven, starting at zero. Its cyclic convolution with $x$ is $z_k=y_k+t\,y_{k-1}+y_{k-2}$. Subtracting $4$ from each entry of $y$ gives $d=(0,1,-t,a,-a,t,-1)$. For $k=0,\ldots,6$, the seven values of $d_k+t\,d_{k-1}+d_{k-2}$, in order, are

$$
\bigl(0,\ 0,\ 0,\ a-t^2+1,\ (t-1)a-t,\ t-(t-1)a,\ t^2-a-1\bigr).
$$

Each is zero by the two identities for $a$. Hence $z_k=4(2+t)$ for every $k$, and $F(z)=0$. The pair identity gives $F(x)=2t(t-1)^2>0$. For $y$, its first two entries alone contribute $4\cdot5(4-5)^2=20$, and every other term is nonnegative. The same pair therefore violates $C F(x)F(y)\le F(z)$ for **every $C>0$** with $n=2$ and $N=7$ fixed.

The original Lean argument obtains positivity from the moment expansion. With $S=1+t^2+a^2$, the inequalities $1<t<2$ and $0<a<3$ give $0<S<14$, and direct expansion gives $F(y)=4S(56-S)>0$. The stronger bound $F(y)\ge 20$ above is an explanatory consequence of the pair identity; it is not an additional claim about the theorem compiled in the historical run.

Uniform convolution factorizations on finite groups have an established literature. Sherstnev treats the general mechanism in *Theory of Probability and Its Applications* 43(2), 329–335, Theorem 1 and Remark 2, and 47(3), 550–555, §3. [Sherstnev, 1999](https://doi.org/10.1137/S0040585X97976957) · [Sherstnev, 2003](https://doi.org/10.1137/S0040585X97979937)

## Historical Lean verification and archive status

**Original proof and verification evidence recovered.** The original standalone run checked source commit `112c214b7e5dd7c0a53c874af2e80425f2078c1d` through test merge `f0db095286d27db53d6dedac5a94873c8b6fbc83`. The historical receipt records exit code 0 for both the proof and the independent statement guard on Lean 4.33.1. Each axiom report lists exactly `propext`, `Classical.choice`, and `Quot.sound`. [Original source directory](https://github.com/tharunekam/open-math-agents/tree/112c214b7e5dd7c0a53c874af2e80425f2078c1d/research/mo512339) · [Standalone verification run 46837302565](https://github.com/tharunekam/open-math-agents/actions/runs/46837302565)

The original [proof](PrimeCyclic.lean), [independent guard](Guard.lean), [verifier](verify.py), and [workflow source](ci/original-workflow.yml) are preserved byte-for-byte. The workflow is stored as inert evidence. The [original ZIP](ci/prime-cyclic-evidence.zip) matches its recorded SHA-256 digest; all ten [extracted evidence files](ci/original-run) match the ZIP, including the dependency pins, successful command receipts, and actual axiom reports. The [source-tree readback](ci/source-tree-at-112c214b.txt) binds all four original source blobs to source commit `112c214b7e5dd7c0a53c874af2e80425f2078c1d`. All compiler results refer to the historical run. [Complete provenance and hashes](provenance.json)

## Scope and publication

The completed result concerns the prime-modulus cyclic follow-up. Phan’s ordinary-convolution inequality and the unfair 0–1 polynomial conjecture remain outside this result. The historical standalone kernel check is separate from the catalog checker and from canonical registration. Registration and external statement review were requested in [canonical issue #182214](https://github.com/lefttosolve2/open-math-agents/issues/182214). This archive records a standalone counterexample. See Sherstnev's earlier work for the general uniform-convolution mechanism.

The [whole-statement archive](../math-fleet/workers/w01/runs/20261203-prime-cyclic-whole-statement/) preserves the quantified counterexample, statement guard, and standalone Lean verification. The catalog registration request is open.
