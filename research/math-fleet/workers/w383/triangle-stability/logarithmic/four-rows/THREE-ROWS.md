# The least window length for a defect-to-white-excess inequality

Let E_t=5W_t−2(2t+1), where W_t counts white cells at all physical sites in row t of the moving triangle. Let b_t be its true seven-window defect count. The following three-row inequality holds for every orbit, without a left-hand boundary assumption:

    15 b_t ≤ 84 E_t + 63 E_(t+1) + 13 E_(t+2) + 731.

The coefficient sum per defect is exactly 32/3, and no smaller coefficient sum is possible for a three-row linear charge with bounded spatial boundary terms. Two consecutive rows cannot yield any positive defect-to-white-excess conversion at all.

For a left-blank initial row the previously established finite alternative gives b_t≥3s once t≥J·P, with P=2^(s+8), J=3s(2P+1)+8. Consequently

    max(E_t,E_(t+1),E_(t+2)) ≥ (45s−731)/160
    liminf_t max(E_t,E_(t+1),E_(t+2))/log₂t ≥ 9/64.

The four-row and whole-triangle coefficients 3/14 from FOUR-ROWS.md remain stronger in their respective settings. This assertion concerns row populations of the physical triangle. The density of the single cell's central column remains open.

## Finite certificate and optimality

On the seven physical sites z−1 through z+5, record the initial bit at z, the first successor at z+1 and the second successor also at z+1. With e(X)=5·1_(X=white)−2, all 128 transitions satisfy 15·bad+rank(left six)≤84e(X₀)+63e(X₁)+13e(X₂)+rank(right six). The maximum rank is 375. When the ranks telescope, enlarging each of the three observation windows to its full future physical cone costs at most 4·(63+2·13)=356. The total boundary cost is 731.

The three spatially periodic initial rows below are written from left to right. Each excess is computed over its full period. The last column counts its bad seven-windows per period.

| Row | Initial excess | Next excess | Second successor excess | Bad |
|---|---:|---:|---:|---:|
| 10010011 | 4 | −6 | 9 | 5 |
| 100100111 | 2 | −3 | 12 | 9 |
| 01110011 | −1 | 4 | −6 | 6 |

One copy of each of the first two tests plus three copies of the last has excess totals (3,3,3) and 32 defects. Any alleged charge with coefficients a,b,c and a positive defect weight d must therefore satisfy 32d≤3(a+b+c). The displayed rank realizes equality, since 15·32=3(84+63+13). A bounded spatial endpoint term also disappears by repeating each periodic test arbitrarily many times before summation.

For two time rows use the single spatially periodic word 1111100100. It and its first successor each have four whites in a period of ten. The two excesses therefore vanish. All ten initial seven-windows are bad. This rules out every two-row linear bound of this type for arbitrary initial configurations, including arbitrary real coefficients and an arbitrary bounded endpoint term. It does not rule out different deductions particular to the singleton.

The executable source checks the 128 rank transitions, every entry in the table, and the two-row counterexample. The sharpness argument is a finite exact comparison. No claim of new publication or of solving a prize is made.
