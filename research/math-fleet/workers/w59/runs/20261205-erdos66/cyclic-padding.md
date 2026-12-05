# From two prime-field coordinates to a cyclic group of integers

The encoding below is the one used by Cilleruelo, Ruzsa and Vinuesa in Theorem 4.1 of *Generalized Sidon sets*. Their Theorem 3.1 supplies the translated-interval parabolas for an upper bound. Here the repaired origin and the two explicit carry weights also control the lower bound. [Cilleruelo, Ruzsa and Vinuesa](https://arxiv.org/abs/0909.5024)

Suppose $A\subseteq\mathbb F_p^2$ has ordered sum counts $R(s,v)$ satisfying $|R(s,v)-\mu|\le\delta$ on every vector row. With $K\ge1$ an integer, set $M=Kp^2$. Using canonical representatives $0\le x,y<p$, form the following set of residues modulo $M$:

$$ C=\{x+p i+Kp y:(x,y)\in A,\ 0\le i<K\}. $$

This is an injective mixed-radix encoding. Every target has a unique representative $s+p j+Kp v$ with $0\le s,v<p$, $0\le j<K$. For a pair with $x+x'\equiv s\pmod p$, write $c=(x+x'-s)/p\in\{0,1\}$. In the vector row $(s,v)$ the inserted digits must satisfy $i+i'=j-c$. There are $j+1-c$ choices, including the case $j=0,c=1$ with none. In the vector row $(s,v-1)$ the digits must satisfy $i+i'=j+K-c$. There are $K-j-1+c$ choices, including the other endpoint $j=K-1,c=0$. The upper coordinate here is taken modulo $p$, so the same formula includes $v=0$.

Thus, writing $C_0,C_1$ for the numbers of original pairs with $c=1$ in these two vector rows, the cyclic row count is exactly

$$ (j+1)R(s,v)+(K-j-1)R(s,v-1)-C_0+C_1. $$

Since $0\le C_i\le\mu+\delta$ and the two nonnegative main weights sum to $K$, the error from $K\mu$ is at most $K\delta+\mu+\delta$, uniformly in all three target digits.

Apply the prime-field mask with $\mu=L^2$, $\delta=O(L^{3/2})$, taking $K=L=\lfloor(\log p)^{1/3}\rfloor$ for sufficiently large primes $p$. Then $K\mu\sim\log p\sim\frac12\log M$. There is a family of finite cyclic integer groups in which the maximum over all residues of $|r_C(n)/\log M-1/2|$ tends to zero. Pairs are ordered, and all sums in this statement are taken modulo $M$.

A single copy on $[0,M)$ need not have uniform ordinary row counts: an unrestricted cyclic row includes pairs with both possible total sums $n$ and $n+M$. Passing from these finite cyclic masks to one subset of $\mathbb N_0$ with control of all ordinary rows is an additional requirement.
