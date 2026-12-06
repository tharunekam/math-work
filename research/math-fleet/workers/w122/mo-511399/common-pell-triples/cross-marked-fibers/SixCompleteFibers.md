# Every positive square input on six four-mark cubics

For each row the table gives **all** positive integers x for which (1+ax)(1+bx)(1+cx) is a square. In particular the new diagonal row λ=2, h=209, j=1 has exactly four inputs. There is no bound on x in the result.

| (a,b,c) | Complete positive inputs |
|---|---|
| (1,17,120) | 1, 6, 161, 1680 |
| (1,32,193) | 5, 7, 61, 195 |
| (1,120,1921) | 1, 7, 15, 69168 |
| (11,48,231851) | 1, 105, 439, 222088 |
| (1,168,640596097) | 56, 944850, 3813071, 48257294570 |
| (1,627,122697479521) | 209, 48805749, 195689759, 34273447140869 |

The coefficient rows came from the cross-catalogue and the pronic construction. For the fourth row take t=12, a=t−1 and b=4t. Its first positive Pell pair is (34,71). For the last row, the regular construction has μ=3, h=209, consecutive P values 835 and 699729, and S=350282. The table establishes completeness for the specified curves. The original six-input existence question concerns all triples. [Original MathOverflow question](https://mathoverflow.net/questions/511399/how-often-can-an1bn1cn1-be-a-square)

The original square-class checker partitions the three factors into squarefree parts. A prime appearing in one squarefree part has to occur in exactly one other and divide the coefficient difference. Local square tests reduce the six rows to 4, 8, 8, 8, 16 and 28 classes respectively. On the first five rows the prior paired and single Pell-orbit algorithms finish all 44 classes. On the final row they finish 23. The certificate lists the exact square roots and per-class receipts. [Original norm verifier](../../sadowski-special-fibers/verify_generic_norm_cover.mjs)

## The remaining five square classes

Two classes have middle squarefree part 122697478894 and first squarefree part 44845570 or 134536710. Since 2447 is prime and divides the middle part, x≡722 modulo 2447. In both cases the product of the first squarefree part and 723 is a quadratic nonresidue. The verifier checks the nonresidue by testing every square modulo 2447.

For the last three classes let d₁,d₂,d₃ denote the squarefree parts in coefficient order and put D equal to the squarefree part of ab d₃. Set K=b−a=626 and H=2abx+a+b. Any positive input gives positive integers H,V satisfying H²−DV²=K². Indeed H²−K²=4ab(1+ax)(1+bx) and the first two factors have squarefree product d₃. The three D values are 4480556965402439658, 1493518988467479886, and 78409746894542694015. The case V=0 gives H=K and x<0.

Write g=gcd(H,V), m=(K/g)², h₀=H/g and C=V/g. Then gcd(m,C)=1 and there is a unique z mod m with h₀≡zC mod m and z²≡D mod m. Factoring 626 and checking square roots gives three lines for each class, namely (1,0) and two roots modulo 313². Set A=(h₀−zC)/m. The reduced fraction A/C satisfies

    |(√D−z)/m − A/C| = 1/[C²(√D+h₀/C)] < 1/(2C²).

Thus A/C is a regular continued-fraction convergent by Legendre’s theorem. All positive solutions are covered by testing these convergents on these three lines. [Legendre's approximation theorem, Theorem 8.1.5](https://webspace.science.uu.nl/~beuke106/getaltheorie/getalscript.pdf#page=88)

Start a complete quotient at (√D+P)/Q with P=−z, Q=m. Its next state is P′=aQ−P, Q′=(D−P′²)/Q where a is the integer part. After n partial quotients, let Aₙ,Cₙ be the first column of their ordered product of matrices [[a,1],[1,0]]. Direct induction on this substitution gives

    (m Aₙ+z Cₙ)²−D Cₙ² = (−1)ⁿ m Qₙ.

For example, this identity also follows by transforming the binary quadratic form mX²+2zXY+(z²−D)Y²/m by each quotient matrix. Its leading coefficient after n matrices is (−1)ⁿ Qₙ. A successful convergent must have even n and Qₙ=1, since the complete quotients after the first step have positive denominators in these nine lines.

## Why a finite congruence check covers every height

The checker traverses the states from immediately after the first partial quotient until P, Q and the step parity return exactly to their starting values. The deterministic recurrence then repeats forever. Its three cycle lengths are 13,698,580, 13,383,914, and 13,895,354. Each of the three lines per class has one qualifying position in its cycle. Across all nine lines the replay accounts for **122,933,544** continued-fraction steps.

Let R be the two-by-two matrix of a whole cycle and v the prefix column at such a position. The numerator H in the t-th repetition is obtained modulo a test prime by applying the fixed row vector g(ma₀+z,m) to Rᵗv. The program enumerates the complete finite orbit of this column. At each prime it independently enumerates the possible residues of 2abx+a+b subject to all three square-class constraints. It retains the cycle numbers that can produce one of these residues. Every exponent period used divides 720720. Testing all residue classes modulo 720720 leaves zero on each line, hence no nonnegative repetition can give a positive input.

The modular matrix products use arbitrary-precision integers. Short blocks use exact machine integers below the stated thresholds. The complete-quotient recurrence uses Q′=Q_previous+a(P−P′). Here 0<P<√D and Q<2√D after the first step because the positive complete quotient exceeds one and its conjugate lies between −1 and zero. Thus aQ and a(P−P′)=Q′−Q_previous stay within the exact integer range; the largest √D in the calculation is below 9 billion. The initial division and the final invariant use arbitrary precision. The two independent matrix implementations, one direct modulo 6561555 and one using blocks, agreed on every checked entry for the two largest certificate prime lists.

Run `node verify-six-complete.mjs` from this directory. It reconstructs the local square classes and every modular cycle, checks all 72 case receipts, and evaluates the original cubic at every listed input. The full source, minimal prime lists and intermediate residue counts accompany this paper.
