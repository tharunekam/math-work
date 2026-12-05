# A positive proportion of phases force a linear loss for the small-overlap charts

Fix odd $e$, put $q=2^e$, $V=q^2-1$, and let $D$ be the trace-one Bose logarithms and $E=5D$ in $G=\mathbb Z/V$. Use four consecutive, disjoint windows of $V$ integer sites each. Two windows use translates of $D$ with the same phase, and two use translates of $E$ with the same phase. Represent these pools as $b+D$ and $b+a+E$. The phases $a,b$ range independently over $G$. Each window can retain any allowed subset, and the four window types may be ordered in any of the six ways.

For all sufficiently large $q$ in this family, at least $1/400$ of the phase pairs have the following property **simultaneously for every window order**. Every integer Sidon ruler using those charts has at most $2q-q/10000+3$ marks. Although no translate of $D$ and $E$ shares more than three labels, the two pools together can require an ordinary difference longer than the available integer representatives permit.

## Counting charged residues

Let $C(t)=|D\cap(t+E)|$ and $R=\{t:C(t)=3\}$. The quintic intersection calculation gives $|R|=(q-2)^2/6$. Doubling permutes $G$. Partition the standard integer representatives of $U=2^{-1}R$ into 16 consecutive bins whose sizes differ by at most one. The total number of pairs $u<v$ in the same bin is at least

$$
\frac{|U|^2}{32}-\frac{|U|}{2}
=\left(\frac{1}{1152}-o(1)\right)V^2.
$$

Each pair gives $a=u+v\bmod V$ and $r=v-u$ with $0<r\le V/16+1$. Then $C(a+r)=C(a-r)=3$. Distinct pairs give distinct $(a,r)$ because $2$ is invertible. Discard $r\in H=(q+1)G$, the forbidden difference subgroup. At most $|U||H|=O(q^3)=o(V^2)$ pairs are discarded.

Treat each of the $2q$ labels in $D$ and $a+E$ as a distinct typed label, including when residues coincide. For one of these retained pairs $(a,r)$, there are exactly eight ordered typed pairs with difference $r$ modulo $V$. Each individual pool contributes one by the relative-difference property, and the two cross-pool counts are $C(a+r)$ and $C(a-r)$.

For any fixed directed pair $(x,y)$ with $x-y=r\bmod V$, exactly $r$ common translations $b$ give $[x+b]-[y+b]=r-V$, with brackets denoting representatives in $[0,V-1]$. Consequently at least $V-8r\ge V/2-8$ translations give no such wrapped difference for any of the eight pairs. Call $r$ charged at $(a,b)$ when the bin construction supplies $(a,r)$ and this absence of wrapping holds. Averaged over uniform $(a,b)$, the number $B(a,b)$ of charged residues is at least $(1/2304-o(1))V$.

## Passing from residues to an ordinary ruler

If all endpoints of the eight pairs at a charged residue are retained, choose one physical occurrence of each retained typed label. The eight directed physical differences must be distinct by the Sidon property, and all are $r$ modulo $V$. In an interval of $4V$ sites there are exactly eight possible signed differences with this residue, from $r-4V$ through $r+3V$ in increments of $V$. The value $r-4V$ would require the first and fourth windows and base representatives differing by $r-V$. The charge excludes this. Thus each charged $r$ is incident to an omitted typed label, independently of the window order.

A specified omitted label can account for at most $2q-1$ distinct charged residues: each other typed label yields at most one of its two signed differences in $(0,V/16+1]$ for all sufficiently large $V$. Thus any choice of one representative per retained typed label omits at least $B(a,b)/(2q-1)$ labels. Extra occurrences of a typed label beyond its first use distinct physical differences among $V,2V,3V$, hence add at most three marks over the entire ruler.

In particular the average mandatory omission is at least $(1/4608-o(1))q$. Since $B(a,b)\le V/16+1$, its mean implies that at least $1/400$ of the phase pairs satisfy $B(a,b)\ge V/5000$ for all sufficiently large $q$. For these phases the missing-label count is at least $V/[5000(2q-1)]\ge q/10000$. This proves the assertion.

## The natural square target and arbitrary physical placement

The proof only used the two typed residue pools and the full physical diameter. In fact it bounds **every** Sidon subset of $[0,4V-1]$ with residues in $(b+D)\cup(b+a+E)$, irrespective of window assignments. To apply it when two types can represent the same mark, first assign that physical mark to just one available type. Choosing one occurrence per retained typed label then gives distinct physical points. If a directed difference of residue $r$ were $r-4V$, the two integer representatives would have period indices differing by at most three. Their base representatives would have to differ by $r-V$. This is exactly what the charged residue excludes.

For the natural target $[0,4(q+2)^2-1]$, retain its first $4V$ sites. The discarded strip has $s=16q+20$ sites. If it contains $k$ marks, their $\binom{k}{2}$ positive differences must fit into $s-1$ integers, giving $k\le 1+\sqrt{2s}$. Therefore the same positive proportion of phase pairs imposes a total upper bound

$$
2q-q/10000+4+\sqrt{32q+40}\le 2q-q/20000
$$

for all sufficiently large $q$. This applies to four windows of $(q+2)^2$ sites or any other physical placement inside the target with the stated two residue pools. More generally, adding $o(q^2)$ sites at the end adds $o(q)$ possible marks. The phases excluded here have positive density. The existence of a good exceptional pair of phases, the use of four independent phases, and the uniform Erdős 30 estimate remain open.
