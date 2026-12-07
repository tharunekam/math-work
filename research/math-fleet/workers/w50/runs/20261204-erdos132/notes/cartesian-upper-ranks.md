# Upper ranks in incomplete Cartesian products

Let $A$ be a finite set of planar sites. Choose orthogonal axes and write $X,Y$ for its coordinate projections, in increasing order. Let $n=|A|$. Let $h$ be the largest number of vacancies in a row or column of $X\times Y$. For a realized distance $d$, write $j$ for the number of distinct realized distances strictly greater than $d$, and $m_A(d)$ for the number of unordered pairs at distance $d$.

For an arbitrary subset of the product,
$$m_A(d)\le 2(j+h+1)^3.$$
For a complete Cartesian product of any two finite sets of real coordinates,
$$m_A(d)\le 2\binom{j+3}{3}.$$

## Incomplete products

For an unordered pair at distance $d$, take its smaller and larger coordinates in each direction. Let $a,b,c,e$ count the coordinate values strictly left, right, below and above the four extremes of this bounding box. To bound $a$, move the left endpoint along its own row to each occupied site strictly to its left. Keep its partner fixed. The horizontal separation strictly increases and the vertical separation stays fixed. At least $a-h$ distinct lengths greater than $d$ occur. Hence $a\le j+h$. The same argument bounds the other three deficits. A tie in one coordinate allows either endpoint choice for that comparison.

Fix $a,b,c$. These determine both horizontal coordinates and the lower vertical coordinate. The nonnegative vertical separation is uniquely determined by its square $d^2-(x_{\max}-x_{\min})^2$. Thus the upper vertical coordinate is forced. The two diagonals of the bounding box account for at most two unordered pairs. The same bound accommodates horizontal and vertical pairs. This proves the first inequality by counting triples in $\{0,\ldots,j+h\}^3$.

## A joint bound on the four deficits

Distinguish the endpoints and choose the bounding-box diagonal, including when one coordinate ties. Move the left endpoint through each available site to its left in its original row, and move the right endpoint through each available site to its right in its original row. The new endpoints still have their original vertical coordinates. Move the lower endpoint through every available site below it in its current column, then advance the upper endpoint through every available site above it in its current column. Every step strictly increases one coordinate separation while keeping the other unchanged. The lengths along the entire path increase strictly, including across sweep boundaries. Hence
$$
(a-h)_++(b-h)_++(c-h)_++(e-h)_+\le j,\qquad (z)_+=\max(z,0).
$$

For each of the first three deficits, a value at most $h$ gives $h+1$ choices. If exactly $t$ of them exceed $h$, their positive excesses have sum at most $j$, allowing $\binom jt$ choices once the $t$ positions are fixed. Projection onto the first three deficits and the diagonal therefore gives
$$
m_A(d)\le 2\sum_{t=0}^3\binom3t(h+1)^{3-t}\binom jt .
$$
At $h=0$ this becomes $2\binom{j+3}{3}$. In particular, the second-largest distance in every full Cartesian product occurs at most eight times. The $3$ by $3$ square grid attains eight at distance $\sqrt5$.

One can also distinguish the maximum number $u$ of missing horizontal coordinates in a row from the maximum number $v$ of missing vertical coordinates in a column. The two horizontal deficits are at most $j+u$ and the two vertical deficits are at most $j+v$. Either a horizontal or a vertical coordinate may be omitted from the encoding, giving
$$
m_A(d)\le 2(j+u+1)(j+v+1)\min(j+u+1,j+v+1).
$$
Thus $(u+1)(v+1)\min(u+1,v+1)=o(n)$ already forces the number of rare lengths to diverge.

## Consequences for rare distances

If at least $k$ distances occur and $2(k+h)^3\le n$, all of the largest $k$ are rare. The published two-anchor inequality $n-2\le 2s^2$, where $s$ counts distinct distances, ensures that any fixed $k$ exists eventually as $n$ grows. Consequently every sequence with $n\to\infty$ and $\limsup h/n^{1/3}<2^{-1/3}$ has a number of rare distances tending to infinity. In particular this covers $h=o(n^{1/3})$. This conclusion permits total distance counts that grow faster than $n$. In the complete case every realized rank $j$ with $2\binom{j+3}{3}\le n$ is rare.

## Finite verification

The accompanying integer program checks the rank inequalities on 1,024 complete products with 87,040 unordered pairs. Twenty-four products attain multiplicity eight at the second-largest distance. It also checks every nonempty subset of four different $4$ by $4$ arrays. These 262,140 sets contribute 7,864,320 unordered pairs. The general geometric bounds above have a paper proof. Five additional incomplete products have 380 to 930 sites and 984,982 unordered pairs in total. Their nonzero vacancy counts still allow the cubic bound to guarantee between three and six rare largest distances. The accompanying Lean source gives a candidate formalization of the cubic vacancy bound, a threshold for rarity divergence, and the monotone path bound in an indexed squared-distance spectrum. Native certification is pending. The sharper joint counting polynomial remains a paper argument.

## Grids in the intermediate range of distance counts

For every fixed $0<\theta<1$, full integer rectangles can have $s/n\to\theta$. To see this, let $s_m(w)$ be the number of positive squared lengths in a $w$ by $m$ rectangular grid. For fixed $w$, the sets $\{b^2+a^2:0\le a<w\}$ belonging to consecutive sufficiently large $b$ are disjoint, because their widths are at most $(w-1)^2$ and the gaps between consecutive squares tend to infinity. Thus $s_m(w)/(wm)\to1$. At the other extreme the usual square-grid sum-of-two-squares bound gives $s_m(m)/m^2\to0$. Choose the first width $w_m$ for which $s_m(w_m)/(w_m m)\le\theta$. Then $w_m\to\infty$. Increasing width from $w-1$ to $w$ preserves every old length. Consequently the ratio at the first crossing is greater than $(1-1/w_m)\theta$. This proves the limit. For $0<\theta<1/2$, these rectangles lie outside both the sublinear-spectrum hypothesis and the range in which a total-pair count alone forces the number of rare distances to diverge. The complete-grid upper-rank bound still applies.

For a $586$ by $1536$ rectangle the integer displacement formula counts $900{,}096$ sites, $449{,}724$ different distances and exactly $319{,}565$ rare distances. The multiplicity sum equals $\binom{900096}{2}=405{,}085{,}954{,}560$. The joint upper-rank bound guarantees that the largest $138$ distances are rare. Their maximum actual multiplicity is $150$. The squared-length histogram weights a displacement $(a,b)$ by $(w-a)(m-b)$ for an axis displacement and twice that quantity when both coordinates are positive.

The square-grid distance estimate is also stated in Proposition 1.8 and its discussion in [Clemen, Dumitrescu and Liu](https://arxiv.org/abs/2505.04283).
