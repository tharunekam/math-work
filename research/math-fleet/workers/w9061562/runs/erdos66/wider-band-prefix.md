# Wider square-root band, with a certified frozen-prefix limit

For t(n)=floor(log₂(n+1)), use the band |r_A(n)−t(n)|≤ceil(2√t(n))+4. This coefficient is twice the [excluded band](explicit-band-cutoff.md). The [certificate](wider-band-65632.json) contains 1,036 summands and passes every one of the 65,633 constraints from 0 through 65,632. Exact integer enumeration finds 278 lower-bound equalities, 62 upper-bound equalities, and 6,603 positions failing the narrower coefficient-one band. [Run the verifier](verify_wider_band.py) with Python's standard library.

The displayed witness has 0, 1, and 2. Here are its raw ordered counts, and those after adjoining 65,633.

| Target | Original | After adding 65,633 | Required range |
| --- | ---: | ---: | --- |
| 65,632 | 18 | 18 | 4 to 28 |
| 65,633 | 2 | 4 | 4 to 28 |
| 65,634 | 18 | 20 | 4 to 28 |
| 65,635 | 28 | 30 | 4 to 28 |

If its entire prefix through 65,632 is held fixed, the only possible new member that can change the sum at 65,633 is 65,633 itself, paired with 0. Thus that addition is forced. Its pairs with 2 then force the upper violation at 65,635 in every extension, and the addition alone meets the intervening target at 65,634. Therefore **65,634 is the exact largest feasible horizon with this particular 65,632 prefix fixed**. It is a certified lower bound for unconstrained finite feasibility. The larger question of whether the wider band works through arbitrarily large horizons is open.

The search used fractional initialization, local bit changes and a final finite repair. Only the listed integers and their enumerated ordered counts are needed to reproduce the assertions. The [exact fractional profile](exact-fractional-profile.md) supplies the reference weights. The verifier's original certificate byte SHA-256 is 916d7f97420cdd0f2fa2fbd8b77317e02dcb958fdc1fca0f53ffb8e2bc9ac2a3.
