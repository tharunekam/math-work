# Testing marks transferred between different Sadowski fibers

Take Sadowski's two positive Pell orbits with seeds $A=(4,27)$ and $B=(47,274)$. Write $j$ for the index of the receiving curve, $k$ for the index that supplies a known mark as a candidate input, and $d=k-j$. Both indices start at zero. The receiving curve has cubic
$$F_t(x)=(1+x)(1+(12t+7)x)(1+(12t^2+19t+8)x).$$

**For every pair of different fibers with $|d|\le64$, at every index in both orbits, a transferred mark yields a square only in the following shared-section case.** At the same index, the upper conjugate mark on orbit A equals the lower conjugate mark on orbit B. The transfer works in either direction, and the receiver already counts that input. The classification includes all five source sections, both orders of the two orbits, both signs of the shift, and transfers within an orbit.

A separate complete computation for $0\le j,k\le100{,}000$, with no restriction on $|d|$, gives the same classification. It covers 200,003,000,010 ordered distinct-fiber and donor-section choices. Of these, 200,002 give the proved common mark. Every other choice fails a modular square test. The unrestricted six-input problem remains open.

## Definitions and the common mark

The recurrence is $(t,s)\mapsto (1057t+184s+736,6072t+1057s+4232)$, with $s^2=33t^2+46t+17$. The donor sections, indexed 0 through 4 in the data, are
$$t,\quad4t+1,\quad(21t+13-3s)/2,\quad(21t+13+3s)/2,\quad
(16t^2+20t+5)(144t^3+276t^2+157t+24).$$
The family and the five original sections are Christopher Sadowski's. The [preceding packet](../sadowski-index/README.md) proves that these two seeds exhaust the positive Pell parameters.

With $U=33t+23$, the state $U+s\sqrt{33}$ is multiplied at each step by $\lambda=1057+184\sqrt{33}$. The seed-B state is the seed-A state times $(41+7\sqrt{33})/8$. Hence $21(t_B-t_A)=3(s_A+s_B)$ at every shared index, proving the claimed equality of sections. The two parameters interlace strictly, $t_{A,j}<t_{B,j}<t_{A,j+1}$. [OrbitOverlap.lean](OrbitOverlap.lean) verifies the transport, equality and interlacing with core Lean 4.33.1. Reversing the sign of $s$ just exchanges the two conjugate formulas. All reported donor and receiver states have positive parameters and nonnegative indices.

## Exact upper cutoff at a fixed relative shift

Work in $E=\mathbb Q(\sqrt{33})$, with conjugation denoted by a bar. For a seed $(t_0,s_0)$ put $c=(33t_0+23+s_0\sqrt{33})/66$. The parameter functions of $z=\lambda^j$ are
$$
t(z)=cz+\bar c z^{-1}-23/33,\qquad
s(z)=\sqrt{33}cz+\overline{\sqrt{33}c}z^{-1}.
$$
At relative shift $d$, substitute $\lambda^d z$ into the donor section. Write $P(z)$ for the resulting cubic value on the receiver. Its highest and lowest powers are $2m$ and $-2m$, with $m=3$ for the four linear donor sections and $m=9$ for the fifth section.

Its leading coefficient has a positive square root in $E$. In fact, if $T$ is the recipient's leading parameter coefficient and $D$ is the donor section's leading coefficient, the leading cubic coefficient is $144(TD)^3$. The conjugate-section leading multipliers $(21\pm3\sqrt{33})/2$ equal $((3\pm\sqrt{33})/2)^2$, the fifth section's leading multiplier is $48^2$, and $\lambda=(23+4\sqrt{33})^2$. Finally the ratio of the seed parameter leading coefficients is $((7+\sqrt{33})/4)^2$. Each computation also verifies the chosen positive leading root by squaring in $E$.

Determine $b_m,\ldots,b_0\in E$ by matching the coefficients of $z^{2m}$ down through $z^m$ in the square of $\sum_{i=0}^m b_i z^i$, choosing $b_m>0$. Set
$$B(z)=b_0+\sum_{i=1}^m(b_i z^i+\bar b_i z^{-i}),\qquad D(z)=P(z)-B(z)^2.$$
Every nonzero term of $D$ has exponent at most $m-1$. Let $Q$ clear all rational denominators of the two components of every $b_i$. Since $\lambda$ and $\bar\lambda=\lambda^{-1}$ belong to $\mathbb Z[\sqrt{33}]$, the sum of traces $B(\lambda^j)-b_0$ belongs to $Q^{-1}\mathbb Z$.

Write $Qb_0=u+v\sqrt{33}$ with $u,v\in\mathbb Z$. If $v\ne0$, for every integer $y$ we have
$$|y-B(\lambda^j)|\ge [Q(12|v|+1)]^{-1}.$$
Indeed, if an integer $a$ is within one of $v\sqrt{33}$ then $|a+v\sqrt{33}|\le12|v|+1$, while $|a^2-33v^2|\ge1$. Other integers satisfy the same bound. If $v=0$, either $y=B(\lambda^j)$ or $|y-B(\lambda^j)|\ge Q^{-1}$.

For $w=a+b\sqrt{33}$ let $U(w)=|a|+6|b|$. When $z\ge1$, use $E_0=U(1/b_m)$, $T=\sum_{i<m} U(B_i)$ and $C=\sum_i U(D_i)$. Once $z>2E_0T$, we have $B(z)>z^m/(2E_0)>0$. When $P(z)$ is a nonnegative square,
$$|\sqrt{P(z)}-B(z)|=|D(z)|/(\sqrt{P(z)}+B(z))\le 2E_0 C/z.$$
Requiring $z>2E_0 C Q(12|v|+1)$ leaves only the exact equality $\sqrt{P(z)}=B(z)$ in the rational-constant case, and excludes the irrational-constant case. If $D$ is nonzero with highest nonzero coefficient $D_h$, then $z>U(1/D_h)\sum_{i<h}U(D_i)$ also ensures $D(z)\ne0$. These are rational bounds on $z$. Because $\lambda>2^{11}$, testing them against $2^{11J}$ gives an exact integer cutoff $J$ valid for every $j\ge J$. For the two exact squares with rational constant, the section equality above supplies the result at every index.

There are 2,570 combinations after leaving out transfers to the identical fiber. Across the other 2,568 polynomials the largest cutoff was 1,956. The finite check covered every $\max(0,-d)\le j<J$. Its modular sieve excluded every candidate. The independent checker evaluates each Laurent polynomial on $4m+1$ distinct arguments $\lambda^i$, using the original cubic and direct integer orbit values. This proves the polynomial by interpolation after multiplying by $z^{2m}$. It separately reconstructs the leading-root terms with integer pairs and a denominator, verifies each cutoff inequality, then repeats the complete finite test. Evaluations used for interpolation may use the reversible algebraic recurrence at negative indices. Those evaluations do not supply any positive-fiber witness.

## Two-index modular classification and larger finite box

The grid gives some exclusions at **all** relative shifts. A mark from orbit A tested on another A curve requires $k\equiv j\pmod{2520}$ in every section. On a B curve, only A's upper conjugate can ever give a square. That section requires $k\equiv j$. In the opposite transfer direction, B's section $4t+1$ never gives a square on any A curve. B's lower conjugate requires $k\equiv j$, while each of B's other three sections requires $k\equiv-1$. The source and receiving indices in these necessary conditions have no bound.

For every ordered orbit pair and donor section, the complete $2520\times2520$ grid of index residues was tested at 68 primes with verified periods dividing 2,520. Every genuine transfer must pass all residues of its row. The [compact description](residue-classes.json) stores whole diagonals, whole columns $k\equiv-1\pmod{2520}$, and any exceptional pairs. Each key gives recipient orbit, donor orbit, and section index, with 0 denoting A and 1 denoting B. The two programs agree on all 127,008,000 row/cell choices. For the finite box, 69,850,807 cases remained after removing proved equalities from the first sieve. Additional primes eliminated every one. The C++ replay reconstructs the Pell residues from the scalar second-order recurrence and enumerates the surviving congruence classes with a different loop order.

Exact positive controls at indices 64, 1,956, 10,000, and 100,000 reconstructed and squared all five ordinates on both orbits. At index 100,000 the shared input has 1,104,583 bits. The two receiving ordinates have 3,313,745 and 3,313,750 bits. [GMP source](positive.cpp) · [Checked bit lengths](positive.tsv).

The column $k\equiv-1$ cannot be treated as an actual negative donor. The algebraic inverse of the B seed has $t=-1,s=2$ and supplies $x=-1$ in three formulas. Finite periodic tests can therefore preserve these residue classes even for positive donors. The trace bound and the further positive-index tests handle them as described above.

## Reproduction

Run the following commands here with Python, NumPy, SymPy and a C++17 compiler.

```sh
python cross.py
python grid_check.py
python trace.py 64 --output trace-64.json
python verify.py trace-64.json
python deep.py 100000 deep-100000.json
g++ -std=c++17 -O3 -Wall -Wextra -Wconversion deep_check.cpp -o deep_check
python replay_deep.py ./deep_check
lean OrbitOverlap.lean
```

The generated binary NumPy grid is reproducible from the 68 primes. The committed text description encodes its exact residual sets. [Fixed-shift output](trace-64.json) · [Independent trace verification](verify-64.log) · [Finite-box output](deep-100000.json) · [Scalar C++ replay](deep-check.log) · [Lean axiom report](lean.log).
