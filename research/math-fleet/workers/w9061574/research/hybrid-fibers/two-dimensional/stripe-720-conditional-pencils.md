# Phase-dependent prime pencils in the 25 remaining cells

The compatible extension uses **73,147 ordinary prime-coordinate factors** and **11,055 further factors** whose phases depend on the old coarse cell. It preserves all 1,431 earlier factors and the 22-prime witness packet. The 84,202 fresh factors eliminate at least **99.9231928548% of the previously uncovered density in each one of the 25 cells**. The resulting lower bound on coverage of the full `l=720t` stripe is

$$
\frac{2592332031589316648383995291259330853051384043865574520373971104862625625952223}
{2592332031786237091903784554581714425544200108423048197445675043090176409600000}
>99.999999992403733\%.
$$

Run `python3 stripe_720_conditional_pencils.py` in this directory. The program reconstructs the complete prime tables, verifies each cell-dependent phase against its generating characters, and bounds all 25 finite rational products using upward-rounded integers.

## Coordinates

Write `k=267+288u`, `l=720t`. In cell `i`, the previously certified coarse pair modulo 4320 fixes `u=u_i mod 15` and `t=t_i mod 6`. All four previously selected centers in the 41, 43, 47 and 53 coordinates are retained. Every other coordinate has center zero. Different prime coordinates are coprime to the earlier period `L`.

The basis consists of all eligible prime-order characters up to 5,000,000, keeping one prime for each degree and direction. Its construction is identical to the preceding prime-pencil proof. For a fresh prime `p≤2,000,000`, let `a=2^288 mod p`, `b=3^720 mod p`, and let `e` be the order of their generated subgroup. Also allow `e=hq` where `h=gcd(e,30)>1`, `q` is prime and coprime to `L`, and `a^(15q)=b^(6q)=1`. In particular `h,q` are coprime. Distinct factors are selected in the two disjoint order classes.

Raising the monomial `a^u b^t` to the qth power gives a quantity constant throughout each old cell. Choose one of its possible signatures by selecting a cell index. Independently, raise the same monomial to the hth power to obtain its order-q character. This gives one of the ordinary lines through the chosen q-center. Two phases of order dividing `hq` coincide exactly when their hth and qth powers coincide, by Bézout. Thus a fresh row contributes its line throughout precisely those old cells with the selected coarse signature.

For clarity, the required multiplier congruence can be constructed directly. At a q-center `(s,v)` choose integers `U,T` with `U=s mod q, U=u_i mod15`, and `T=v mod q, T=t_i mod6`. Assign

$$
M\equiv -\bigl(2^{267}a^U b^T\bigr)^{-1}\pmod p .
$$

All fresh primes are distinct and coprime to the previous modulus. CRT preserves the earlier residues, and sufficiently large representatives make all displayed divisors proper.

## Phase data and exact counting

There is one letter per selected factor of composite character order in increasing order of `(q,p)`. Letters A through Y index the 25 cells in the JSON order. The letter string has SHA256 `2f68743cb78e6e6f7a3ca41a9390a357eec54ec85c7096edbe5ab980b27ad8ee`. It was selected by repeatedly improving the most weakly covered cells. Verification only uses the recorded letters and integer arithmetic; it does not depend on the search objective or its floating-point evaluations.

For each cell `i` and q, the program counts the distinct active directions `s_i(q)`. If this count is positive, the q pencil occupies exactly `1+s_i(q)(q−1)` of the `q²` local pairs. Its empty counterpart occupies zero. Since all 50,404 prime coordinates are independent of `L` and of each other, these uncovered fractions multiply, conditional on any old periodic survivor set in that cell. The JSON records all 25 upward-rounded remaining numerators over `2^128`. The maximum numerator is `261361171359458927244369145346918605`. Multiplying this worst case by the previous upper bound for the old missed stripe density gives the whole-stripe result above.

In every cell and every coordinate the selected lines leave at least one pair. Combining such pairs by CRT with an existing witness yields an exponent pair still missed by the full extended set of ordinary factors. The construction therefore records a density bound and a reproducible limitation for one fixed progression.
