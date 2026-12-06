# Exactly five positive inputs for (1, 11, 316075)

For every positive integer \(x\),
\[
 (x+1)(11x+1)(316075x+1)\text{ is a square}
 \quad\Longleftrightarrow\quad x\in\{3,15,29,28733,237629\}.
\]
This is the known five-input triple of Vinko Petričević. The [earlier project proof](../sadowski-special-fibers/PublishedExamples.md) already determined these five inputs at every height using a rank-five Mordell–Weil computation and a certified exponent of 876. That work and its companion computations cover all twelve numerical five-input examples listed on MathOverflow. The certificate here gives an independent proof using square classes and generalized Pell sequences, without a Mordell–Weil basis. The same triple is the first specialization in [the varying coefficient family](../b18-unit/ChangingFamily.md). [Original problem and earlier five-input examples](https://mathoverflow.net/questions/511399)

## Fourteen square classes

Let \(a_1=1,a_2=11,a_3=316075\), and write \(a_ix+1=d_i y_i^2\) with each \(d_i>0\) squarefree. A prime dividing \(d_i\) must divide another factor, so it divides at least one difference \(a_i-a_j\). The differences are \(10,\ 316074=2\cdot3\cdot11\cdot4789,\ 316064=2^5\cdot7\cdot17\cdot83\). The third class is the squarefree part of \(d_1d_2\). Enumerate these finite choices, and at each modulus \(64,81,125,49\) check that a single residue \(x\) satisfies all three square-class equations. The successive survivor counts are 88, 44, 28 and 14. The [certificate](fixed-five-316075.json) lists every remaining triple.

For each class put \(D=11d_3,\ U=11x+6\). The squarefree part of \((x+1)(11x+1)\) is \(d_3\), hence for some nonnegative integer \(V\)
\[
 U^2-DV^2=25.
\]
All 14 values of \(D\) are nonsquares. Use a positive norm-one unit \(\epsilon=P+Q\sqrt D\), obtained from the continued fraction of \(\sqrt D\) and checked by direct substitution. Every pair with \(U>0,V\ge0\) lies on a sequence \(U+V\sqrt D=(u+v\sqrt D)\epsilon^k,\ k\ge0\), where \(5\le u+v\sqrt D<5\epsilon\), hence \(5\le u<5P\), \(v\ge0\). Reduction is by a power of the chosen unit, so the proof only needs a unit of norm one.

The elementary enumeration of these seeds is included in the verifier. If \(v>0\), \(g=\gcd(u,v)\) is 1 or 5. Put \(u'=u/g,\ v'=v/g,\ M=(5/g)^2\). Then \(\gcd(v',M)=1\) and \(u'\equiv zv'\bmod M\) for a root \(z^2\equiv D\bmod M\). In the trivial modulus choose \(z=0\). The reduced fraction \((u'-zv')/(Mv')\) has denominator \(v'\) after the numerator is divided by \(M\), since \(\gcd(u',v')=1\). Its distance from \((\sqrt D-z)/M\) is \(1/[v'(u'+v'\sqrt D)]<1/(2v'^2)\). Thus it occurs among the continued fraction convergents. Check these through denominator \(5P\), beyond the positive seed bound, and add \((5,0)\). Across all 14 classes this gives 40 sequences. A separate implementation using products of continued fraction matrices gave identical units and seeds. [Earlier generalized Pell engine](../projective-grids/balanced-pell-orbits.mjs)

## An explicit bound on every index

Use the monic cubic \(V_0^2=(U_0+11)(U_0+316075)(U_0+3476825)\) with \(U_0=3476825x,\ V_0=3476825y\). Set \(S=3792911,\ X=9U_0+3S,\ Y=27V_0\). Then \(Y^2=X^3+AX+B\), where
\[
 A=-299409380170092,\quad B=1933640326452345670224,\quad
 0<\Delta=-4A^3-27B^2<10^{43}.
\]
Theorem 1 of Hajdu and Herendi bounds \(\log \max(|X|,|Y|)\) by \(5\cdot10^{64}c_1\log(c_1)(c_1+\log c_2)\), with
\[
 c_1=\tfrac{32}{3}\sqrt{\Delta}(8+\tfrac12\log\Delta)^4,\qquad
 c_2=10^4\max(16A^2,256\Delta^{2/3}).
\]
Here \(\log\Delta<100,\ c_1<2\cdot10^{30},\ c_2<10^{36}\), so the logarithmic bound is less than \(10^{128}\). Since \(\epsilon>e,\ u+v\sqrt D\ge5\), and \(U+V\sqrt D\le2U<X\), every relevant index satisfies \(0\le k<10^{128}\). [L. Hajdu and T. Herendi, *Explicit bounds for the solutions of elliptic equations with rational coefficients*, Theorem 1](https://math.unideb.hu/sites/default/files/inline-files/ellracuj.pdf#page=2)

## Certified congruences and exact recovery

For each of the 40 seeds, test \(k\bmod L\), initially \(L=720720\). For every listed test modulus, construct the admissible residues \(U=11x+6\) by enumerating \(x\) and all three square classes. For a modulus divisible by 11 the \(U\) table is taken modulo eleven times that modulus. Multiply the seed by its norm-one step until the pair returns, check its period divides \(L\), and remove every incompatible index. Thirty sequences have no possible index left. The ten remaining sequences have only the classes of their known indices \(0,1,-1\), as recorded per seed.

In a lift introducing a prime \(q\), inspect every class \(k=k_0+jL,\ 0\le j<q\) for each surviving signed representative \(k_0\). The independent verifier computes \(\epsilon^L\) directly by modular binary exponentiation. At each listed prime it checks return to the initial pair after \(q\) steps, so these tests apply to all integer indices. The only surviving lift is \(j=0\) for every signed representative. Replace \(L\) by \(qL\) and continue. Each surviving sequence admits 70 such lifts. Together they use 4,939 prime tests and yield a common 147-digit modulus exceeding \(10^{145}\).

The explicit height bound forces \(k=0\) or \(1\) wherever those values remain, and eliminates the residue \(-1\) on a nonnegative sequence. Reconstruction tests the original product itself. It returns \(x=0\) as the zero-input control and exactly the five positive inputs stated above. This individual fiber has no sixth input.

~~~sh
node fixed-five-316075-verify.cjs
~~~

[Complete verifier](fixed-five-316075-verify.cjs) · [Modular certificate](fixed-five-316075.json)
