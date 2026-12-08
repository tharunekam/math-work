# Classification of every six-term arithmetic progression in the original shift set

Write (x,d) for the six shifts x,x+d,…,x+5d with d>0. The full list consists of the three early cases (2,1),(2,5),(6,8), and the following infinite families. For each n≥5 with n mod 6 equal to 0, 4 or 5, take
    
    d=F_(n+2),
    x=F_(n+1)+F_((n−2)/2)²  if n is even,
    x=F_(n−1)+F_((n−1)/2)²  if n is odd.

Every such pair occurs, with no other starts or steps. Every nonconstant progression of six original inputs sharing one actual odd prime p is exactly a translate by p of one of these listed progressions. The maximum length of a progression with one common prime is six by proof.md. Neither result asserts the registered original conjecture for every input.

**Necessity for small steps.** Repeat the bounded-rectangle proof in proof.md for six positions and d≤30,000,000, using diameter 150,000,000. Six points cannot lie in a single ordinary or square axis. Enumerating every start and first step in the resulting complete rectangle yields exactly the 19 pairs recorded in six-term-classification.json. Direct evaluation of the families above gives exactly that list in this interval (the three explicit early pairs included).

**Necessity at unrestricted large steps.** Normalize d by n with φ^n≤d<φ^(n+1). For six rows there are twelve exponents, so one of 13 disjoint width-16 bands above n+20 is empty. The same norm argument as in proof.md removes an identical high sum from every row. The retained normalized exponents may safely be bounded by 228, and the lower cutoff is still −38. At Q=100,000, the rational discarded-error bound 6(5/8)^35+4(5/8)^39 is less than 1/Q. Search all permissible endpoint pairs with the same conservative ±8 margin and test the four intermediate rows. Retain *every exponent label*, including the optional zero slots, within the necessary integer interval at each position. At phases 1,2,3 no candidate remains. At phases 0,4,5 precisely one candidate remains per phase, and all its terms have *both* exponents retained. Hence there was no removed high term and there is no unknown small term to add back at these candidates. The label table below gives normalized exponent pairs, the first ordinary and the second twice the squared index. Add n to each exponent before recovering the original index.

| n mod 6 | position 0 | 1 | 2 | 3 | 4 | 5 |
| --- | --- | --- | --- | --- | --- | --- |
| 0 | (−1,2) or (1,−2) | (3,−2) | (4,−2) | (1,6) | (5,2) | (4,6) |
| 4 | (1,−2) | (3,−2) | (4,−2) | (1,6) | (3,6) | (4,6) |
| 5 | (−1,−1) | (1,3) | (3,3) | (4,3) | (5,−1) | (0,7) |

For even n, positions 1 and 2 have the same squared index and consecutive ordinary indices n+3,n+4. For odd n they have the same squared index and ordinary indices n+1,n+3. In either case their difference is exactly F_(n+2). Position 0 gives the stated x. The two listed even-phase-0 possibilities give the same integer as follows from the exact trace argument below.

**Existence for every parameter.** The field identity at every label (a,b) in row h is

    √5 φ^a+φ^b=c+h√5 φ²,

where c=4 at phases 0 and 4 and c=2 at phase 5. Each identity is checked as equality of the two integral coefficients in the basis (1,φ). Multiply by φ^n and take the field trace. The trace of √5 φ^s equals 5F_s. For a squared index t the trace of φ^(2t) equals 5F_t²+2(−1)^t. Within each phase every listed b is equal modulo four, so all participating squared indices have the same parity and this last correction is constant across the six positions. Differences of the resulting integer rows are therefore exactly F_(n+2). All selected ordinary and squared indices are at least two for the permitted parameters n≥5, and the original parity constraint is checked by the index classes modulo six. This constructs the six values at every n in the families. For the three early isolated pairs the finite certificate supplies six actual witnesses directly. In particular the bound six is attained at arbitrarily large common differences. The necessity and sufficiency use exact integer computations together with the common-high-sum norm argument, not floating-point fitting.

Run `node classify-six.cjs` to reproduce the complete finite list, all six exact interval searches, all exponent labels and every field identity. This is currently a written result with exact computational certificates; separate kernel verification is being developed.
