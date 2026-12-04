# Complete bounded follow-up on the eleven positive harmonic charts

The preceding direct census found eleven primitive ordered harmonic coefficient charts with a positive mark subject to bx≤1,000,000. This second computation completes every integer x with 1≤x≤10^80 on each of those eleven individual charts. It recovers all eleven known marks. No chart has a second mark in this new range.

For a,b,c fixed with a<b<c, any solution has δ=sf(cx+1)=sf((ax+1)(bx+1)). Every prime dividing δ divides (c−a)(c−b): one of ax+1,bx+1 must share that prime with cx+1, and the prime cannot divide x. The source factors the two integer differences separately and enumerates every squarefree product δ of their prime support. This can include irrelevant classes and cannot exclude the class of a solution.

Set D=abδ, N=(b−a)², U=2abx+a+b and V=2√((ax+1)(bx+1)/δ). Then U²−D V²=N. The cap on x gives a direct Umax and Vmax. If D is a square the code enumerates all positive factor pairs of N for (U−√D V)(U+√D V). If D is not a square, write (U,V)=g(u,v) in coprime integers. Then g|(b−a); all g are enumerated. Put M=N/g². Since gcd(v,M)=1, there is a residue z=u/v modulo M with z²≡D mod M. At each prime-power modulus all roots are computed by complete one-digit lifting, including the singular roots; CRT then produces all residues. For M=1 the loop uses z=0.

The reduced fraction (u−zv)/(Mv) approximates (√D−z)/M with absolute error 1/(v²(u/v+√D))<1/(2v²). Its denominator is v, since (u−zv)/M is an integer coprime to v. By Legendre's criterion it occurs at a continued-fraction convergent. The code enumerates these to the exact v≤Vmax/g cutoff, with mathematical floor for either sign of a complete quotient. For convergent p_j/q_j and following complete-quotient denominator Q_(j+1), the standard continuant identity gives

    (M p_j+z q_j)²−D q_j² = (−1)^(j+1) M Q_(j+1).

This also follows by substituting the convergent matrix into M T²+2z T+(z²−D)/M and comparing the leading coefficient; the alternating sign is fixed already at j=0. Thus Q_(j+1)=±1 is a necessary norm filter, followed in the code by the full positive norm equality. Finally the implementation maps U back to x, checks its bounds and integrality, the projected square class of cx+1, and the square root of the original three-factor product. It stores exact ordinates.

All 1,816 classes completed across the eleven charts. The solver traversed 153,901 primitive residue roots and 24,182,802 continued-fraction terms; 10 square-D cases were handled by factorization. The final receipt checks every chart's ordered class intervals for full, nonoverlapping coverage. Two budget-truncated exploratory chunks on (326040,608399,4541160) were discarded. All 256 classes for that chart subsequently completed in sixteen independent 16-class chunks. Its 10^80 coverage relies only on these completed intervals.

This is a bounded direct check of the original target on eleven specialized curves, using the previously independently audited modular-root Pell algorithm. The generic harmonic proof in pell-integral-specializations.md concerns rational formulas on the designated Pell family. Neither result supplies six positive inputs.
