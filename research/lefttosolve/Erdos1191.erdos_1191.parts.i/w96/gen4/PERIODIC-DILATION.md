# Sharp density of periodically allowed tail marks

When a finite prefix contains two consecutive marks, a periodic device that separates all old–new sums from all new–new sums by residues has density at most one third. This limits the dilation in the prescribed-prefix construction.

**Exact finite statement.** Let $M\ge1$, let $Q\subseteq\mathbb Z/M\mathbb Z$, and let $a$ be a residue. Suppose
$$
(Q+Q)\cap\big((a+Q)\cup(a+1+Q)\big)=\varnothing.
$$
Then $|Q|\le\lfloor M/3\rfloor$. The bound is attained at every modulus. Here all sums permit repeated summands.

**Proof.** Translate $Q$ by $-a$. The condition becomes $(Q+Q)\cap(Q\cup(Q+1))=\varnothing$. The empty case is immediate. Let $H$ be the stabilizer of $Q+Q$. Project to the cyclic quotient of order $m=M/|H|$, and write $T$ for the image of $Q$ and $P$ for the image of $Q+Q$. Since $Q+Q$ contains full $H$-cosets, $P$ is disjoint from $T\cup(T+1)$. Moreover $P=T+T$ has trivial stabilizer in the quotient. By Kneser’s addition theorem, $|P|\ge 2|T|-1$. The set $T$ is nonempty and proper. The element $1$ generates the quotient, so $T+1$ contains at least one point outside $T$. Therefore
$$
m\ge |P|+|T\cup(T+1)|\ge (2|T|-1)+(|T|+1)=3|T|.
$$
It follows that $|Q|\le |H||T|\le M/3$.

For equality put $k=\lfloor M/3\rfloor$ and, for $a=0$, take $Q=\{k+1,\ldots,2k\}$, empty if $k=0$. Its union with its unit translate lies in $[k+1,2k+1]$. Sums of two representatives lie in $[2k+2,4k]$. Any sum wrapping modulo $M$ ends at or below $4k-M\le k$. These intervals are disjoint. Translation gives the examples for every $a$.

[DeVos, *Kneser’s Addition Theorem*, Theorem 1](https://www.sfu.ca/~mdevos/notes/misc/kneser.pdf)

**Consequence for the construction.** An increasing map of all natural inputs into allowed residues $Q$ has $\liminf_{n\to\infty}\phi(n)/n\ge M/|Q|\ge3$. Indeed, there are at most $(\lfloor x/M\rfloor+1)|Q|$ allowed outputs through $x$. The [prescribed-prefix embedding](../PRESCRIBED-PREFIX.md) attains dilation $3+\epsilon$ for each $\epsilon>0$. Thus three is the sharp limiting factor for these periodic separation maps on arbitrary inputs. A construction may still depend on the specific input Sidon set or use additional integer information to distinguish collided residues. The bound concerns the residue-separation requirement alone.
