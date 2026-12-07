# A weighted upper-half estimate for Erdős 13

Let $r\ge3$, let $N=(r+1)m$, and let $A\subseteq[1,N]$ be a set of integers. Assume no $a\in A$ divides a sum of $r$ strictly larger members of $A$, allowing repetitions. Put $U=A\cap(N/2,N]$ and $T=|A\cap(rm,N]|$. Then

$$
(r+1)|U|\le rm+T+201r(r+1).
$$

This proves the mathematical statement of the upper-half reduction hypothesis. The exact Lean target is `Erdos13.erdos_13.variants.general.R2.H4.R1.H1`. It suffices to prove the inequality without the catalog's additional upper cutoff on $r$.

The residue argument follows Yi Yu's least-element and stabilizer method from [the interval estimates for the general Erdős 13 problem](https://zenodo.org/records/24752966). The calculation below retains the size of the terminal block as a separate term. The reduction statement and the suggested extremizers come from [the upstream reduction by McCune1](https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/Erdos13.erdos_13.variants.general.R2.H4.R1.lean).

## Residues at the least element

At any stage let $S$ be a nonempty suffix of $U$, write $s=|S|$, $a=\min S$, and let $T_S=|S\cap(rm,N]|$. If $a>rm$, then $s=T_S\le m$ and the desired estimate holds without any loss. A singleton has weighted size at most $r+1$. Otherwise suppose $a\le rm$ and $s\ge2$.

Let $D$ consist of the residues modulo $a$ of all members of $S$ larger than $a$. Those integers lie strictly between $a$ and $2a$, so $|D|=s-1$. Admissibility says exactly that $0$ is absent from the $r$-fold sumset $rD$.

The stabilizer of $rD$ has order $h$ and index $q$, so $a=qh$. Write $C$ for the image of $D$ in the cyclic quotient of order $q$, and let $c=|C|$. The quotient identifies membership in the same class with congruence modulo $q$. The set $rC$ is aperiodic and omits zero because $rD$ is a union of stabilizer cosets omitting zero. Any period of $jC$ for $1\le j\le r$ is a period of $rC$. Applying [Kneser's addition theorem](https://www.sfu.ca/~mdevos/notes/misc/kneser.pdf) successively gives

$$
r(c-1)+1\le |rC|\le q-1,\qquad rc\le q+r-2.
$$

Also $0\notin C$, because $r$ copies of zero would place zero in $rC$.

## Small indices can be removed at bounded cost

When $q<100r$, delete $a$ and repeat. The index $q$ divides $a$ and divides no surviving member larger than $a$. It can therefore never occur again as the index of a deletion. At most $100r$ such deletions occur. Restoring one deleted member increases $(r+1)s-T_S$ by at most $r+1$.

## Terminal estimates

If $h<100r$, each quotient class contains at most $h$ distinct residues modulo $a$. It follows that

$$
r(s-1)\le rhc\le a+(r-2)h.
$$

The surviving elements outside the terminal block lie in $[a,rm]$, hence $s-T_S\le rm-a+1$. Adding the inequalities gives $(r+1)s-T_S\le rm+r+1+(r-2)h$.

When $h,q\ge100r$, each occupied residue class modulo $q$ contains at most $(N-a)/q+1$ integers in $(a,N]$. Using ordinary real division, $a>N/2$, and $q\le N/(100r)$, we obtain

$$
s-1\le (q/r+1)((N-a)/q+1)
 \le \frac{1.01}{r}\left(\frac{N}{2}+\frac{N}{100r}\right)
 \le \frac{9N}{16r}
 \le \frac{rm}{r+1}.
$$

The last inequality uses $r/(r+1)\ge3/4$. Thus $(r+1)s-T_S\le rm+(r+1)$.

An empty suffix has weighted size zero. Combining the worst terminal loss and all deletion losses gives the explicit constant stated above. This proves the upper-half estimate. The lower-half hypothesis in the parent reduction is a separate open step.

## Dependence on the arity

The unrestricted estimate cannot hold with $C_r\le Kr$ for a single absolute $K$. This also explains why the proof counts small indices separately.

Choose any $k$ distinct primes $p_1,\ldots,p_k$. Let $P_0=1$, $P_i=p_1\cdots p_i$, and $L=P_k$. The Chinese remainder theorem gives arbitrarily large $r$ satisfying $r\equiv -P_{i-1}\pmod{p_i}$ for every $i$. Take $r>2L$ and set $m=1$ and $a_i=r-L+P_{i-1}$. These $k$ distinct points lie in $((r+1)/2,r]$. For each $i$, $p_i$ divides $a_i$, whereas every $a_j$ with $j>i$ is congruent to $r$ modulo $p_i$. A sum of $r$ such larger elements is congruent to $r^2\ne0\pmod{p_i}$. It cannot be divisible by $a_i$.

Here $T=0$ and $|U|=k$, so $C_r\ge (r+1)k-r$. Because $k$ is arbitrary, $C_r/r$ is unbounded along a sequence of arities in the unrestricted formulation. For a concrete instance inside the catalog's stated range, take $r=649$, $m=1$, and $U=\{440,441,445,469\}$, using primes $2,3,5,7$. This forces $C_{649}\ge1951$.

## A lower bound for each odd arity

For every odd \(r\ge 5\), take \(m=r\), \(a=r(r-1)\), and \(A=\{a\}\cup\{a+1,a+3,\ldots,a+2r-1\}\). All \(r+1\) elements are in the upper half. The only even member is \(a\), and every sum of \(r\) larger members is odd. For any odd member \(b\), such a sum is odd, strictly exceeds \(rb\), and is at most \(r(a+2r-1)=(r+2)(a+1)-2<(r+2)b\). It lies strictly between consecutive odd multiples of \(b\). Thus \(A\) is admissible, including repeated summands.

Precisely \((r-1)/2\) members exceed \(r^2\). Substitution gives \(C_r\ge (r+1)^2-r^2-(r-1)/2=3(r+1)/2\). This family gives the bound at every allowed odd arity. The construction with primes above gives larger ratios along a sequence. Independent enumeration attained maximum excess \(9,12,15\) in the individual cases \(r=m=5,7,9\), respectively.
