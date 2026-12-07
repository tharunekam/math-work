# A compulsory change among 67 projected ordinary phases

Start with the stage-16 roster of 17,696 ordinary primes. Add all 3,295 further ordinary primes through 5,000,000. Grant arbitrary multiplier residues to every prime in this enlarged pool, subject only to the 67 rows in `stripe-720-ordinary-direction-core.json`. A row `[p,e,h,a,b,c]` preserves just the coarse character phase `c mod h`, where `h = gcd(e,2520)`. The phase modulo the true order `e` can otherwise vary. Even with arbitrary phases on the 148,593 audited exterior primes and any allowed algebraic degree, the resulting family cannot cover the full exponent plane. A positive low share of at least 536871850825393027703/101687676706323903283200 admits escaping high-coordinate lifts.

The fixed rows come from all 71 original primes of order at most 350. Four of them have `h=1`, allowing all phases. Each of the remaining 20,920 ordinary primes has an independently arbitrary phase as well. The 67 nontrivial residue restrictions have SHA-256 `11d02af914b5ce7e55bc2425f5c7174a2546370301a492efdb4b4328d7baad60` as ascending-prime rows of decimal integers separated by spaces and newline-terminated.

For the proof, let `T=2520`. For each coarse exponent pair, take the conditional lower bound `w` for mass surviving the 71 small-order rows and all low algebraic grids. The construction and upward rounding are as in `stripe-720-ordinary-change-budget.md`. Let `U` be the union of coarse cells with `w>0`. The total guaranteed surviving mass on `U` is 4617006328308636/(2^32 · 2520²).

A free row of order `e` meets only coarse cells with `a k+b l=c mod h`, with conditional mass `h/e` in those cells. Thus the loss from its best possible phase is at most `H h/(T²e)`, where `H` is the largest intersection count of this character's level sets with `U`. The count depends only on the character up to multiplication by a unit modulo `h`. The replay builds integer histograms for 4,458 such directions for `h≤420`. For larger `h`, the unconditional `1/e` is used. The low directions for the 3,295 new primes are computed from the actual reductions of 2 and 3 in the subgroup of order `h`. The sum of all free costs, each rounded upward at scale `2^64`, is 3025229090035238386/2^64. Subtraction gives the claimed positive fraction. The original exterior capacity theorem then supplies simultaneous high lifts for the remaining low classes.

```bash
python stripe_720_power_centers_export.py /tmp/w74-7735.json
node stripe_720_ordinary_direction_core.mjs /tmp/w74-7735.json
```

This is an exact integer computational witness for the stated ordinary and exterior prime universe. Enlarging the exterior universe can invalidate the independent high-coordinate lift.
