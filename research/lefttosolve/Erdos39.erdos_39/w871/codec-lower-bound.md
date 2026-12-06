# Counting the sums and smaller dyadic labels an encoder must distinguish

Put $N=2^L$ with $L\ge1$, and let $E$ map the positive integers below $N$ to nonnegative integers. Suppose equality of $E(a)+E(b)$ and $E(c)+E(d)$ implies equality of both the ordinary sums and the smaller labels $\min(\lfloor\log_2 a\rfloor,\lfloor\log_2 b\rfloor)$ and $\min(\lfloor\log_2 c\rfloor,\lfloor\log_2 d\rfloor)$. This property follows if the encoded sum recovers the ordinary sum and the unordered pair of labels. Write $M_L=\max_{1\le n<N}E(n)$.

**Exactly $L(N-1)$ pairs of ordinary sum and smaller label occur.** All of them must have distinct encoded sums across classes, so

$$
2M_L+1\ge L(N-1),\qquad
M_L\ge\left\lfloor\frac{L(N-1)}{2}\right\rfloor
=L2^{L-1}-\left\lceil\frac L2\right\rceil.
$$

To count one label, fix $0\le k<L$, set $B=2^k$, and order the inputs as $b\le a$. The smaller label is $k$ precisely when $B\le b\le 2B-1$. Thus $2B\le a+b\le N+2B-2$. Every integer $s$ in that interval occurs. For $2B\le s\le N+B-1$, take $(a,b)=(s-B,B)$. For $N+B\le s\le N+2B-2$, take $(a,b)=(N-1,s-(N-1))$. In the second range $B+1\le b\le 2B-1\le N-1$. When $k=L-1$, the interval is $[N,2N-2]$ and its upper endpoint uses $(N-1,N-1)$. The interval has exactly $N-1$ integers at every label. Counting all $L$ labels gives the class count. Choosing one representative of each class gives the displayed lower bound, since all encoded sums lie in $[0,2M_L]$.

For a nondecreasing real envelope $g$ satisfying $E(n)\le 2^{\lfloor\log_2 n\rfloor}g(\lfloor\log_2 n\rfloor)$, nonnegativity of $E$ ensures $g\ge0$ at each occupied label. Consequently $M_L\le2^{L-1}g(L-1)$ and

$$
g(L-1)\ge L-\frac{\lceil L/2\rceil}{2^{L-1}}.
$$

An integer-valued envelope therefore satisfies $g(L-1)\ge L$ for $L\ge2$. A single encoder satisfying the decoding property at every cutoff also rules out any uniform bound $E(n)\le Cn$, since that would give $L(N-1)\le2C(N-1)+1$ for arbitrarily large $L$.

The result applies to decoders required to handle every positive input below the cutoff. A fixed family of sparse Sidon blocks can avoid some decoded classes. The count gives a necessary bound for the general decoder and leaves the attainable minimum codeword range and the Erdős 39 construction open.
