# The coefficient 3 exclusion at length five

There are no integers $y>x\ge3$ for which $F(y)=3F(x)$ and the five-term blocks centered at $x,y$ have equal least common multiple, where $F(x)=x(x^2-1)(x^2-4)$. This covers both overlapping and disjoint positive blocks at this coefficient.

The proof uses the entire rational Jacobian modulo four, the local Jacobian at 3 and a finite test at 2. The elliptic curve over the degree-15 pair field does not enter this argument.

## Four rational divisor classes

Put $t=y/x$ and $Z=2(t^5-3)x^2-5(t^3-3)$. Dividing the product equation by the positive lower center gives
$$
 (t^5-3)x^4-5(t^3-3)x^2+4(t-3)=0,\qquad
 Z^2=D(t)=9t^6+48t^5-150t^3+48t+81 .
$$
Let $J$ be the Jacobian of this genus-two curve, $O_\pm$ its rational infinities with $Z/t^3\to\pm3$, and $D_P=[P-O_+]$. In order, use the four rational divisor classes
$$
 G_1=D_{(-1,12)},\quad G_2=D_{(1,6)},\quad G_3=D_{(-2,15)},\quad G_4=[O_--O_+].
$$
The complete 2-descent in the linked packet proves that these generate $J(\mathbb Q)/2J(\mathbb Q)$. The three finite classes have independent fake coordinates $4,26,18$ in the specified basis. Subtracting the alternative finite basepoint $P_0=(0,9)$ gives the same fake coordinates because its coordinate is trivial. The infinity difference generates the true-to-fake kernel. Generation modulo two implies generation modulo four by applying the statement twice and includes any contribution from torsion. [Jacobian descent](../../../search2/ratio3/JACOBIAN_TWO_DESCENT.md)

At coefficient 3 the successive defect and squareclass tests at $2^7$ and $3^4$ give the single fake index 8. If $D_P=\sum m_iG_i+4R$, the equality $26\mathbin{\mathrm{xor}}18=8$ and independence give $m_1$ even and $m_2,m_3$ odd. [Root-class descent](../COEFFICIENT_THREE.md)

At 3, the defect valuations force $3\mid x, 3\nmid y$. The ramified change $Y=Z/\sqrt3$ has special fiber $Y^2=t(t^2-1)^2$. Every such direction reduces to the same smooth point at infinity as $O_+$. The two node components and their torus coordinates specialize the four generators to $(1,0),(0,1),(0,1),(0,0)$ in $(\mathbb Z/4)^2$. Thus $m_1=0, m_2+m_3=0\pmod4$. Combining both statements leaves eight classes
$$
 Q=\epsilon(G_2-G_3)+jG_4,\qquad \epsilon\in\{1,-1\},\quad j\in\{0,1,2,-1\},
 \qquad D_P-Q\in4J(\mathbb Q_2).
$$
The signs in this display refer to the original $Z$-model. [Local computation at 3](../../../search2/ratio3-local3-review/TERNARY_SPECIALIZATION.md)

## A dyadic integral model and formal congruence bound

With $Y=(Z-h(t))/2, h=t^3+1$, the model is
$$
 Y^2+hY=f,\qquad f=2t^6+12t^5-38t^3+12t+20 .
$$
Its components over the residue field are the rational curves $Y=0$ and $Y=h$. They meet at the three simple roots of $h$, one over the prime field and a conjugate pair over its quadratic extension. The two infinity points are smooth.

The completed local equation at a node has split branches over the unramified extension having the node in its residue field. For $B=Y^2+hY-f$, solving $B_t=B_Y=0$ puts the critical abscissa at the unique root of $D'/6=9t^5+40t^4-75t^2+8$ lifting the node. Indeed $h'$ is a unit and $Y=f'/h'$. At the critical point $B=-D/4$. The quadratic homogeneous term after translation has two distinct linear factors in the residue field, so it splits into two transverse lines over the unramified ring by Hensel lifting. Higher terms of degree at least three can be removed successively in the complete ring by substitutions starting with the identity, since each homogeneous term of degree at least three lies in the ideal of the two linear variables. The local equation therefore has the form $uv=2^L\cdot\text{unit}$, with $L=v_2(D/4)$ at that critical point. Exact finite Hensel arithmetic in model.py gives lengths $8,2,2$.

The resolved graph consists of two vertices joined by three paths of these lengths. Its cycle length-pairing matrix can be taken to be $\left(\begin{smallmatrix}10&8\\8&10\end{smallmatrix}\right)$, of determinant 36 and elementary divisors 2 and 18. The geometric component group has exponent 18. Equivalently this follows from the reduced graph Laplacian of the regular semistable model. The torus in the identity component of the special fiber has order 3 over $\mathbb F_2$. Gluing trivial bundles on the rational components uses one $\mathbb F_2^\times$ parameter and one $\mathbb F_4^\times$ parameter, modulo the relative component scalar $\mathbb F_2^\times$. Rational chains inserted by resolution preserve this identity component. Hence $54J(\mathbb Q_2)\subseteq \mathcal F_1$, where $\mathcal F_e$ is the kernel of reduction modulo $2^e$ on the Néron model. The formal group law gives $2\mathcal F_e\subseteq\mathcal F_{e+1}$ for every $e\ge1$. In particular $108J\subseteq\mathcal F_2$ and $864J\subseteq\mathcal F_5$. [Component groups and intersection matrices, Bosch and Lorenzini](https://doi.org/10.1007/s002220100195)

Two integral directions with the same $t,Z\bmod 2^{14}$ have the same regular-model reduction modulo 32. Their $t,Y$ already agree modulo $2^{13}$. At a node, passage to integral power-series coordinates $u,v$ retains this precision. For $uv=2^L\cdot\text{unit}$, the regular resolution inserts the chain indexed by the valuations of the branches. A section meeting this node has $1\le v_2(u)\le L-1$. In its regular chart, at most $L-1\le7$ powers of two are divided out from the original branch coordinates. The other section has the same valuations and agrees in this chart modulo $2^6$, which suffices. At smooth points the initial precision already suffices. Sections of the resolved model meet its smooth locus, and the Abel map from that locus to the Néron model extends its generic-fiber map. Thus points in the same signed direction cell give the same $D_P\bmod\mathcal F_5$.

## Eight local table entries

The two field factors of the root algebra over $\mathbb Q_2$ have degrees 2 and 4. The only nontrivial rational order-two point of $J$ comes from the unordered pair of roots of the first factor. Indeed the 15 nonzero geometric order-two points correspond to pairs of distinct branch roots. The compact dyadic Lie group has dimension 2, so $J(\mathbb Q_2)/2J(\mathbb Q_2)$ has dimension $2+1=3$. The local witnesses in the complete Jacobian descent have three independent fake images, hence their true classes span. In the coordinates of this note their $t$'s are $-1/3,2/3,-2/3$, obtained by dividing the monic-coordinate witnesses by 3. Either ordinate sign has the same fake image. Replacing the basepoint by $O_+$ has no effect on these fake values. Call the resulting local classes $L_i$. [Dyadic witnesses and proof of dimension](../../../search2/ratio3/JACOBIAN_TWO_DESCENT.md)

By successive generation modulo 2, every element modulo $8J(\mathbb Q_2)$ is represented by $\sum a_iL_i$ with $0\le a_i<8$. The containment $864J\subseteq\mathcal F_5$ shows that the 512 sums $108\sum a_iL_i$ include every residue of $108J\bmod\mathcal F_5$. The finite calculation finds eight distinct residues. A necessary condition for $D_P-Q\in4J(\mathbb Q_2)$ is that $27(D_P-Q)$ has one of these residues.

To compare them, change to $s=1/(t-5), W=s^3Z$, and represent a generic Jacobian element by a degree-two effective divisor minus a hyperelliptic fiber. Add the fixed reference class whose divisor consists of $(t,Z)=(0,9)$ and $O_+$. The two sections are smooth on opposite components, with distinct reduced $s$-values 1 and 0. The regular differential basis is $ds/(2Y_s+h_s)$ and $s\,ds/(2Y_s+h_s)$, where $Y_s=s^3Y, h_s=s^3h(5+1/s)$. On the nodal fiber these differentials have only simple poles at the nodes with opposite residues on the two branches. They are independent and span its dualizing differentials. Contracting or inserting the rational chains preserves them. Evaluation at the two reference points gives an invertible matrix modulo two, because the denominators are units and the two abscissas differ. The degree-two Abel map is therefore étale at this reference pair. It identifies its completed local chart with the translated formal group. The generic degree-two effective divisor is unique here because its two points are not conjugate.

Write $U=s^2+u_1s+u_0$ for the abscissas and $V=v_1s+v_0$ for the interpolating **minimal ordinate $Y_s$** at the two points. Thus formal congruence modulo 32 at the reference implies equality of the four integral chart coefficients modulo 32. A point with a nonintegral coefficient cannot lie in this chart disk. The program arithmetic.gp computes first in the $W$-coordinate, then reduces $(V_W-h_s)/2$ modulo $U$ before forming the four test coefficients. For generic addition it fits the cubic through the four points, divides the sextic difference by their abscissa polynomial, and reflects the residual pair. Doubling uses the corresponding Hermite cubic. The eight offsets involving global divisors use exact rational arithmetic. The local computations use PARI's finite-precision $2$-adic balls with 800 starting digits and require absolute precision at least five on all four output coordinates before any comparison.

## Exhaustion of integral directions

An equal LCM forces equal 2-defect valuation at the two centers. Thus both are odd, both are twice odd numbers, or both are divisible by four. In the last case $v_2(F(u))=v_2(u)+2$. The product equation forces the two center valuations to agree here as well. Hence $t=y/x$ is a 2-adic unit in all cases. With $k=x$, enumerate every odd $t\bmod2^{14}$ and every $k\bmod2^{14}$ satisfying the divided equation in the first display. Retain the pair $(t,Z)$ with $Z=2(t^5-3)k^2-5(t^3-3)$ at the same precision. The recursive Python search and an independent direct enumeration of all $8192\cdot16384$ pairs give exactly the same 6,236 distinct signed cells.

For each cell $(t_0,z_0)$, write $e=v_2(2z_0)<14$. Search the $2^e$ possible lifts of $t_0\bmod2^{14+e}$ for one with $D(t)\equiv z_0^2\bmod2^{14+e}$. The exact Hensel inequality $14+e>2e$ produces a root $Z\equiv z_0\pmod{2^{14}}$ at that abscissa. Every cell here has such a representative. The regular-model bound makes one representative sufficient for each entire cell.

Testing all eight global classes at each of these 6,236 representatives gives **49,888 comparisons and zero intersections** with the complete eight-entry local table. Every possible integral LCM collision would yield an intersection. This proves the claimed coefficient-three exclusion.

## Reproduction

Use Python 3 and PARI/GP 2.17.2. The optional C++17 enumeration is independent of the Python lifting path. The auxiliary elliptic rank, other coefficients and lengths are outside the scope of this theorem.

    python3 model.py > /tmp/ratio3-model.json
    cmp model.json /tmp/ratio3-model.json
    python3 centers.py 14 > /tmp/ratio3-centers.gp
    cmp centers14.gp /tmp/ratio3-centers.gp
    c++ -O2 -std=c++17 verify_centers.cpp -o /tmp/ratio3-cells
    /tmp/ratio3-cells > /tmp/ratio3-centers-direct.gp
    cmp centers14.gp /tmp/ratio3-centers-direct.gp
    gp -fq -s 512M arithmetic.gp formal.gp /tmp/ratio3-centers.gp exhaust.gp > /tmp/ratio3-exhaust.txt
    cmp exhaust.txt /tmp/ratio3-exhaust.txt

The checksum manifest binds the upstream rank, local-third-place and root-class sources. The argument uses unconditional algebraic rank and finite local computations.
