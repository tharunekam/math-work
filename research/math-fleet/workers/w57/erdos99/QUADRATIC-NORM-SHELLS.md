# Rational Gram denominators in a triangle-free Erdős 99 optimizer

**Claim.** Let an original triangle-free planar diameter optimizer have diameter $D>1$ and at least three sites. Suppose its unit displacement vectors have a common positive integer $q$ satisfying $2q\langle u,v\rangle\in\mathbb Z$ for all unit directions $u,v$. There is a positive integer $N\le16q^4D^2$ with $D\le3\tau(N)$, where $\tau$ counts the positive divisors. Consequently, for each fixed $s\ge0$ there is a diameter bound depending only on $s$ for every such optimizer with $q\le D^s$. Along any counterexample sequence with $D\to\infty$ and rational Gram entries, the least eligible denominator eventually exceeds $D^s$ for every fixed $s$.

## Geometric input

Apply `W57.ChordCount.exists_connected_core_with_many_diameters` to the original optimizer. Its unit-connected subset $C$ has diameter $D$ and $k\ge D$ unordered diametral pairs. The Gram assumption is needed only for the unit edges of $C$. Each directed diameter vector is a sum of oriented unit steps along a path in $C$. The $2k$ directed vectors are distinct by `W57.DisplacementCluster.card_vectors`. Indeed, if two parallel ordered pairs have the same displacement $z$ and initial points differing by $h$, their cross distances have squares summing to $2|z|^2+2|h|^2$. Neither exceeds $D^2$, so $h=0$. If all steps were parallel, the extreme points of the collinear set $C$ would give its only diametral pair, contradicting $k\ge D>1$.

## A common imaginary quadratic field

Choose nonparallel unit steps. Rotate and, if necessary, reflect to make the first equal to $1$ and the second equal to $v$ with positive imaginary part. Define $c=2q\operatorname{Re}v\in\mathbb Z$ and $\Delta=4q^2-c^2>0$. Then $v=(c+i\sqrt\Delta)/(2q)$. For any oriented unit step $w$, write $a=2q\operatorname{Re}w$ and $b=2q\langle v,w\rangle$. These are integers, and the dot-product equation gives

$$

 (-i\,2q\sqrt\Delta)w=(2qb-ca)-a i\sqrt\Delta.

$$

Thus multiplying by the same nonzero scalar sends each step, and hence every diameter vector, into $\mathbb Z[i\sqrt\Delta]\subseteq\mathcal O_K$, where $K=\mathbb Q(i\sqrt\Delta)$. This field is imaginary quadratic for every positive integer $\Delta$, including perfect squares. All $2k$ resulting algebraic integers have the same field norm

$$

 N=4q^2\Delta D^2\le16q^4D^2 .

$$

The existence of a diameter vector ensures that $N$ is a positive integer.

## Counting and growth

In the maximal order of any imaginary quadratic field, at most $6\tau(N)$ elements have norm $N>0$. Sending an element to its principal ideal has fibers of size at most six, the maximum number of units of an imaginary quadratic field. For a rational prime $p$ dividing $N$ to exponent $e$, a split prime contributes $e+1$ ways to distribute that exponent between two prime ideals. A ramified prime contributes one possibility. An inert prime contributes one if $e$ is even and none otherwise. Unique factorization of ideals gives at most $\prod_{p^e\parallel N}(e+1)=\tau(N)$ ideals of norm $N$. These field facts are uniform in $K$. [Reed College notes, §§2, 4, 6 and 15](https://people.reed.edu/~jerry/361/lectures/iqclassno.pdf)

It follows that $2D\le2k\le6\tau(N)$. Given $\epsilon>0$, the bound $\tau(N)\le A_\epsilon N^\epsilon$ follows prime by prime. For $p\ge2^{1/\epsilon}$, one has $e+1\le2^e\le p^{\epsilon e}$. The product of $\sup_{e\ge0}(e+1)p^{-\epsilon e}$ over the finitely many smaller primes is finite and can be used as $A_\epsilon$. For $q\le D^s$, choose $\epsilon=1/(8s+4)$. Then $D\le3A_\epsilon16^\epsilon\sqrt D$, so $D\le(3A_\epsilon16^\epsilon)^2$.

**Verification status.** This is a written deduction from the Lean geometric core and standard ideal factorization. The quadratic embedding, uniform norm count and asymptotic conclusion remain to be formalized. The unrestricted Erdős 99 theorem also allows irrational Gram entries and arbitrarily large rational denominators.
