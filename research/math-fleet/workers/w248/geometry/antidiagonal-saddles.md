# Noncentral strict maxima, translation saddles, and their exact distances

Let $G_n=\mathrm{SL}_2(\mathbb Z/n\mathbb Z)$ have the four registered generators and $Q_n=G_n/\{I,-I\}$. Put $D=\operatorname{diag}(1,-1)$ and $J=\left(\begin{smallmatrix}0&1\\1&0\end{smallmatrix}\right)$. The matrices $D,J$ act as integral auxiliaries of determinant minus one. For every root $u^2=-1\bmod n$, both $uD$ and $uJ$ lie in the original determinant-one group.

## Every negative square root gives a noncentral full local maximum

For every $n>2$, the element $x=uD$ is a strict local maximum of distance in $G_n$ and in $Q_n$: each generator neighbour is one step nearer to the identity. Indeed, conjugation by $x$ agrees with conjugation by $D$ and sends both $S$ and $T$ to their inverses. A word for $x$ must contain a rotation and a translation. A pure translation has diagonal entries one, and pure rotations give $\pm I,\pm S$; none gives $\pm uD$. If a shortest spelling is $a w=x$, the equally long spelling $w\,(x^{-1}ax)=x$ moves that letter to its end. Iterating brings letters of both types to the end of shortest spellings. Conjugating the entire word by $D$ fixes $x$ and interchanges each generator with its inverse. Thus all four generator directions occur as final letters. The same argument works after quotienting by $\pm I$.

This accounts for every original-group inner automorphism preserving the signed marking. Since $n>2$, the traces $0$ and $2$ distinguish the rotations from the translations. If a matrix $A$ conjugates $T$ to $T^\epsilon$ and $S$ to $S^\delta$ with $\epsilon,\delta\in\{1,-1\}$, the first equation gives $A=\left(\begin{smallmatrix}a&b\\0&\epsilon a\end{smallmatrix}\right)$. The second forces $b=0$ and $\epsilon a=\delta a$. The determinant makes $a$ a unit. Therefore the full set of such conjugating matrices is $aI$ with $a^2=1$ together with $aD$ with $a^2=-1$. The nontrivial mixed scalar members yield the previously established central maxima. The $aD$ members give the noncentral ones.

## The adjacent translation saddle exists for every negative square root

For every $n>2$ and $u^2=-1$, put $x=uD$, $y=uJ$, and let $L$ be the distance of $x$. The relation $yS=x$ and the strict maximum just proved imply that $y$ is at $L-1$. Its other rotation neighbour is $-x=x^{-1}$ at distance $L$. Therefore a shortest spelling of $y$ must end in a translation. Such a spelling also contains a rotation, because the first column of any pure translation is $(1,0)^t$, while that of $y$ is $(0,u)^t$. Conjugating that shortest spelling by $D$ negates its endpoint and reverses its last translation sign. Exchanging an earlier rotation with its inverse then negates the endpoint once more, while leaving that last translation sign fixed. Hence shortest spellings of $y$ end in both $T$ and $T^{-1}$. Both translation neighbours have radius $L-2$. In the projective group the sign correction is unnecessary.

For example, the complete $n=1189$ calculation gives global peak $39$ and diameter $50$. The root $u=360$ yields a saddle at $27$ with diagonal maximum at $28$, while $u=278$ in the very same group yields a saddle at $43$ with diagonal maximum at $44$. The projective and original distances agree for these cells. [Full $1,677,916,800$-element sphere census and every root cell](https://github.com/tharunekam/math-work/blob/4a6d7e3f2a6052a6603d7503a20c1886feb5ef2a/research/math-fleet/workers/w248/enumeration/anti-diagonal-10-109-1189.json)

## A depth estimate for every arithmetic root

For an integral lift $M$ of $x=uD$, the determinant-minus-one matrix $X=MD$ reduces to $uI$. Since its off-diagonal entries and the difference of its diagonal entries are multiples of $n$, its discriminant satisfies
$
n^2\mid(\operatorname{tr} X)^2+4.
$
The discriminant is a strictly positive integer, giving $|\operatorname{tr}X|\ge\sqrt{n^2-4}$. Its spectral radius is at least $(n+\sqrt{n^2-4})/2$. Twisted cyclic rotation can place the cut at a rotation letter, allowing one rotation per translation run, so the norm bound for a shortest spelling has exponent $L$ rather than $L+1$. Thus every such $x$ has $L\ge\operatorname{arcosh}(n/2)/\log\alpha$.

For odd $n$, the residue of $\operatorname{tr}X$ modulo $n$ is $2u$ and distinguishes the different roots. Write $R$ for their number. If a selected shortest representative for a root has $|\operatorname{tr}X|\le Hn$, the positive integer $((\operatorname{tr}X)^2+4)/n^2$ is at most $H^2+4/n^2$. Each such integer determines at most two possible traces. Hence at most $2\lfloor H^2+4/n^2\rfloor$ roots can have a representative that small. Taking $H$ a fixed small constant times $\sqrt R$ shows that at least $R/2$ original noncentral strict maxima have depth at least $(\log n+\frac12\log R-O(1))/\log\alpha$. Mixed scalar maxima satisfy the analogous count with discriminant $(\operatorname{tr} X)^2-4$; the exceptional traces $\pm2$ are excluded by their mixed scalar residue.

## An exact adjacent pair

Write $C=T^3J=\left(\begin{smallmatrix}3&1\\1&0\end{smallmatrix}\right)$, $B=C^2$, $\lambda=(3+\sqrt{13})/2$ and $\alpha=\lambda^{1/4}$. Define $F_0=0$, $F_1=1$, $F_{i+1}=3F_i+F_{i-1}$. For odd $k\ge3$ let $n=F_k$ and $u=F_{k-1}\bmod n$. Cayley–Hamilton gives $C^k=F_k C+F_{k-1}I$, so $C^k\equiv uI\bmod n$ and $u^2\equiv-1\bmod n$. In both groups, the exact radii are

| Element | Radius | Rotation neighbours | Translation neighbours |
|---|---:|---:|---:|
| $uJ$ | $4k-1$ | $4k$ | $4k-2$ |
| $uD$ | $4k$ | $4k-1$ | $4k-1$ |

To prove the first length lower bound, take any integral lift $M$ of $uJ$. The determinant-minus-one matrix $MJ$ reduces to $uI$. Determinant-minus-one lifts of the same invertible scalar have congruent traces modulo $n^2$: expand both determinants at $uI$, subtract, divide by $n$, and cancel the unit $u$ modulo $n$. The trace of $C^k$ is $3F_k+2F_{k-1}<4n<n^2/2$ for $n\ge10$, as $F_{k-1}<n/3$. Hence every $MJ$ has trace of absolute value at least $\operatorname{tr} C^k$. The eigenvalues of a determinant-minus-one matrix are real of opposite signs. Its spectral radius increases with the absolute trace and here is at least $\rho(C^k)=\lambda^k=\alpha^{4k}$.

The Euclidean operator norm of a spelling of length $L$ is at most $\alpha^{L+1}$. Each translation run of length $j$ contributes at most $(j+\sqrt{j^2+4})/2\le\alpha^{j+1}$, with equality only for $j=3$. The number of translation runs exceeds the number of rotation letters by at most one. Right multiplication by $J$ preserves the operator norm. We obtain $L\ge4k-1$. Conversely $C^kJ=B^{(k-1)/2}T^3$ has a spelling of exactly $4k-1$ letters using $B=T^3ST^{-3}S^{-1}$. The bounds persist in $Q_n$ by choosing the sign of a lift before applying the trace estimate.

## All shortest spellings and the two distinct local shapes

To attain the open-word norm bound, the word must start and end in translations, with each run consisting of exactly three equal translations and the intervening separators consisting of one rotation each. Successive translation runs have opposite signs. Indeed, the Frobenius norm of $T^3 S T^3$ (or the sign-conjugate pattern) is $\sqrt{83}<\alpha^8$, whereas the product of the two maximum block norms is $\alpha^8$. A same-sign adjacent pair would make the global norm inequality strict.

There are thus just two projective candidates, with the two possible signs of the initial translation run. The displayed spelling gives one, and conjugation by $D$ gives the other since it takes $uJ$ to $-uJ$. Both last translation signs occur, so the two translation neighbours have radius $4k-2$. These two geodesics have distinct first and distinct last letters. If they met at an intermediate vertex, one could join the prefix of either to the suffix of the other at that vertex, producing another shortest spelling. Consequently every strictly intermediate layer of the projective shortest-path interval contains exactly two vertices. Each of the $k-1$ rotations has two lifts; toggling one negates the endpoint. Each original signed target has exactly $2^{k-1}$ shortest spellings.

The rotation neighbours are $\pm uD$. For any lift $L$ of $uD$, the matrix $LD$ has the same determinant-minus-one trace lower bound, giving length at least $4k-1$. Equality would force one of the same two globally norm-optimal projected spellings, both of which end at the class of $uJ$. That class differs from $uD$. The one-step upper bound from $uJ$ proves that the diagonal neighbour has radius $4k$. Its four-neighbour conclusion also follows from the general twisted-rotation argument above.

For completeness, the diagonal target has exactly eight projective geodesics and $2^{k+2}$ original spellings to each signed lift. Twisted cyclic rotation permits placing the cut just after a rotation letter. The resulting spelling still gives $uD$, and every translation run now has an available rotation; the sharpened norm bound is $\alpha^{4k}$. Equality forces $k$ length-three runs separated by single rotations. The signs alternate across each rotation away from the cut and reverse under the twist across the cut. Since $k$ is odd these rules are consistent. There are at most four possible positions of the initial letter in a three-translation/one-rotation block and two translation signs. All eight occur: take a known length-$4k$ spelling from $uJ$ followed by $S$, twist-rotate to the four cut positions, and conjugate by $D$. The initial translation directions (or the direction immediately after an initial rotation) distinguish the pairs. The $k$ original rotation signs have $2^{k-1}$ choices for either endpoint, independently for each projected word.

The examples $(n,u)=(10,3),(109,33),(1189,360)$ give saddle radii $11,19,27$ and neighbouring full maxima at $12,20,28$. At the first two moduli, an independent breadth-first shortest-spelling count gives respectively $2,2$ projective and $4,16$ original saddle spellings, and $8,8$ projective and $32,128$ original diagonal spellings.

## Noncentral maxima and saddles at the diameter lower-bound scale

The same proof works for any divisor $n>2$ of $F_k$ satisfying $\operatorname{tr}C^k<n^2/2$. This permits choosing a substantially smaller modulus than $F_k$. Fix odd $d>1$ with $2\varphi(d)>d$, and let $j$ tend to infinity through odd integers. Put $k=dj$, $\mu=-1/\lambda$ and use the homogeneous cyclotomic polynomial to define

$$
N_j=\Phi_d(\lambda^j,\mu^j).
$$

The polynomial is reciprocal for $d>1$, hence symmetric in its two variables. The two inputs are conjugate algebraic integers. Therefore $N_j$ is a rational integer, positive for large $j$. The cyclotomic factorization of $(\lambda^{dj}-\mu^{dj})/(\lambda^j-\mu^j)$ shows that $N_j$ divides $F_{dj}/F_j$, since the other homogeneous factors are also integers. As $\mu^j/\lambda^j\to0$, monicity gives $\log N_j=j\varphi(d)\log\lambda+o(1)$. The condition $2\varphi(d)>d$ gives $\operatorname{tr}C^{dj}<N_j^2/2$ eventually. The saddle and strict diagonal maximum hence have exact radii $4dj-1$ and $4dj$, respectively, at $n=N_j$.

The quotient $\varphi(d)/d$ for odd squarefree $d$ can approach $1/2$ from above. Indeed the product of $1-1/p$ over all primes beyond any threshold converges to zero, whereas the individual factors approach one. Stop immediately before that partial product first drops below $1/2$. Equality with $1/2$ is impossible since $d$ is odd. Taking the threshold to infinity gives the claim. It follows that the limsup of the maximum saddle depth divided by $\log n$, and the limsup for the noncentral diagonal strict maxima, are both at least $2/\log\alpha$. The explicit choice $d=255$ already gives the lower bound $255/(128\log\alpha)$.

[The mixed-scalar central family and sharp norm constant](https://github.com/tharunekam/math-work/tree/cd66962c9be444028751b45477078a45f80a3ec6/research/math-fleet/workers/w248/structure/scalar-extrema) · [All shortest spellings for the central family](https://github.com/tharunekam/math-work/blob/9abc1848134380d8c2b8ce059652e0d2fe414832/research/math-fleet/workers/w248/structure/scalar-extrema/all-shortest-spellings.md)

## Strict translation minima on the same shortest paths

Let $y=uJ$ in the trace-sharp family and fix either of its two projective geodesics. For each $1\le i\le k-1$, its prefix $v_i$ of length $4i$ ends in a rotation. This vertex has exactly one projective geodesic. Otherwise a second prefix could be followed by the fixed suffix to give a second geodesic of $y$ sharing its last letter, whereas the two shortest words for $y$ have distinct last letters. Thus the rotation predecessor of $v_i$ has depth $4i-1$, and neither translation neighbour can have this depth. In even modulus the parity of word length is well-defined by reduction modulo two. Both translation neighbours therefore have depth $4i+1$. Lifting the prefix to either original sign is possible at length $4i$ by flipping a rotation. The projective lower bounds and one-step upper bounds then give precisely the same strict translation minimum at either sign. The two projective paths have different vertices at this layer, so this exhibits four distinct original minima at every displayed radius.

For the original full family $n=F_k$, the same conclusion holds at *odd* moduli. An edge whose endpoints both have depth $d$ yields a closed odd spelling of length $2d+1$. For a projectively closing odd spelling, choose the sign of an integral lift so that the lift is $I$ modulo $n$, which preserves the absolute trace. A hyperbolic such lift has absolute trace at least $2n^2-2$: the determinant identity forces trace $2\bmod n^2$, and reduction of an odd word in the two transpositions of $\mathrm{SL}_2(\mathbb F_2)$ has trace zero modulo two. A parabolic congruence relation has length at least $n$ by the cyclic translation normal form. See the odd-girth proof for these two estimates. For odd $k\ge5$ the recurrence gives $F_k>8k-7$ (at $k=5$ it is 109; two more steps multiply by more than nine). For a hyperbolic word of length at most $8k-7$, cyclic reduction and the sharp norm estimate would give
\[
 |\operatorname{tr}|\le\alpha^{8k-7}+1=\lambda^{2k}\alpha^{-7}+1 < 2F_k^2-2 .
\]
Indeed $F_k=(\lambda^k+\lambda^{-k})/\sqrt{13}$, $\lambda>3$, and $\alpha>4/3$. Squaring the formula gives $2F_k^2-3\ge(2/13)\lambda^{2k}-35/13$. The strict rational comparison $(2/13-(3/4)^7)3^6>35/13$ suffices for $k\ge3$. Thus an odd closed spelling of length $2(4k-4)+1$ or less is impossible. All the preceding rotation-ending minima, up to $4k-4$, retain both strict outward translation edges in this odd family. The first permitted parameter $k=3$ has even modulus 10.

The cyclotomic subfamilies also give genuine *strict minima* at the diameter lower-bound scale. Take $j$ odd and divisible by three in the above factor construction. Then $F_{dj}$ is even because the recurrence reduces modulo two to the Fibonacci recurrence of period three. Choose $n=\operatorname{lcm}(2,N_j)$. This even $n$ divides $F_{dj}$, differs from $N_j$ by a factor at most two, and satisfies the same trace separation. The strictly minimal translation vertex at the last rotation then has depth $4dj-4$. Consequently
\[
 \limsup_{n\to\infty}
 \frac{\max\{d(v): d(vT)=d(vT^{-1})=d(v)+1\}}{\log n}\ \ge\ \frac2{\log\alpha}.
\]
Here the distances are in the original marked group. The same lower bound for the translation maxima was obtained above from $uJ$, just three layers after these last explicit minima.

[Odd congruence systole and the first horizontal translation](https://github.com/tharunekam/math-work/tree/2ff05f96d4ae90078364153d9d6e69f0e063c702/research/math-fleet/workers/w248)
