# Complete positive inputs from two square-norm Pell equations

For (1,571,27409) the only positive integral inputs are 47, 89, 189, 911 and 564932600111. Petričević found all five listed inputs. The proof uses all 28 positive squareclass triples surviving congruences inside the full two-Selmer upper bound, without requiring a rank computation in PARI.

For the reflected triple (1183805013,1183924203,1183924204), the only positive input is 18942787256. Its product has positive square root 106201294189194222626501014065. This model arose by permuting the branch points of Sadowski's rank-five t = 9932 specialization.

For the reflected model write (a,b,c) = (v−u,v−1,v), with u = 119191, v = 1183924204. The gcd of two linear factors divides the difference of their coefficients, so the squarefree parts of the last two divide u−1 and u respectively and are coprime. The first squarefree part is their product. This gives 64 candidates. Reduction at 2, 3, 5 and 11 leaves just the triple (1,1,1). reflected.py verifies these necessary residue conditions. For (1,571,27409) the starting classes and all local tests are in integral-classes.json.

Fix one allowed ordered triple of squarefree parts and coefficients a,b from the model. Put k = b−a, h = 2ab, g = a+b and D = squarefree(ab d), where d is the squarefree part at the omitted factor. If x is integral and the product square, U = hx+g satisfies U²−D V²=k² for some integer V ≥ 0. Indeed U²−k² = 4ab(1+ax)(1+bx), and the squarefree part of the final product of the two factors is d. Choose a positive integral unit ε = E+F√D of norm 1. For α = U+V√D choose m ≥ 0 so γ = α/ε^m lies between k/√ε and k√ε. Then γ = v+w√D has |v| ≤ k√((E+1)/2). The code enumerates all such positive v with v²−Dw² = k² and includes both signs of w, as well as w=0.

Here is the finite norm enumeration. Divide the equation by gcd(v,w)² to get a primitive solution z²−D y²=M, with M the square of a divisor of k. For M>1 the integer y is invertible mod M. The class z/y mod M gives a square root j of D mod M and (z−jy)/(My) approximates (√D−j)/M with error 1/(y²(z/y+√D)) < 1/(2y²). The same formula applies for M=1. The fraction is reduced because the primitive z and y are coprime. Legendre's criterion puts it among the ordinary continued-fraction convergents, including any initial convergents of denominator one. The complete-quotient recurrence in fast_project.py enumerates these for every modular root and tests the norm exactly. The bound on y follows from the bound on v. The square case follows instead by finite divisor pairs. Independently the finite projection uses the same proven norm enumeration with a bound on x.

For a second pair use h',g',k',β = δ η^n. Subtraction of the identities α + k²/α = 2(hx+g) and β + k'²/β = 2(h'x+g') gives
h'α − hβ = 2(h'g−hg') − h'k²/α + hk'²/β.
Set Λ = h'α/(hβ) − 1. Its underlying algebraic number has norm (h'k/(hk'))⁴ in the degree-four compositum. The certificates check the fields are distinct and h'k ≠ hk', so Λ is nonzero.

In both models h,h' < 10²⁵, g,g',k,k' < 10¹⁵, and all displayed units have fewer than 1400 bits. For x ≥ 1 the last formula and α ≥ hx, β ≥ h'x imply |Λ| < 10⁸⁰/x. Put B = max(3,m,n). Since α ≤ 2(hx+g), γ ≥ k/√ε and similarly for the second pair, log x > B log 2 − 10⁴ for B ≥ 4. The reduced seeds and their conjugates are less than k√ε < exp(2000) and exceed exp(−2000), so the logarithmic heights of ε, η and h'γ/(hδ) have four times their values below 10⁵. For the last height use the algebraic-integer numerator h'γδ' and denominator hk'². The maximum of each absolute real logarithm is also below 10⁵. The explicit positive-real version of Matveev's theorem gives log|Λ| > −10³⁰(1+log B). Comparison yields B < 10⁵⁰.

With τ = log ε / log η, μ = log(h'γ/(hδ))/log η, every representative pair has a rational interval certificate showing |mτ−n+μ| > 10⁻¹¹⁸, by exactly the integer inequality in GlobalT4.md. For x > 10²⁰⁰ the analytic upper bound gives |mτ−n+μ| = |log(1+Λ)|/log η < 2×10⁸⁰/x, a contradiction. The complete projections through 10¹⁰⁰⁰ then prove both assertions. There are 1842 certified pairs for (1,571,27409) and three for the reflected model.

To replay these results run python paired_pell.py 47 all, python paired_reduction.py 47 all, python reflected.py, then python paired_reduction.py reflected-9932. Each compressed ledger is a base64 encoding of deterministic gzip-compressed JSONL. The summary includes the SHA-256 of the uncompressed JSONL bytes. Python 3, SymPy and PARI/GP suffice.

Original problem and example attribution: https://mathoverflow.net/questions/511399/how-often-can-an1bn1cn1-be-a-square .
Matveev's theorem used above: https://www.maths.tcd.ie/EMIS/journals/JIS/VOL17/Bravo/luca37.pdf , Theorem 4.
