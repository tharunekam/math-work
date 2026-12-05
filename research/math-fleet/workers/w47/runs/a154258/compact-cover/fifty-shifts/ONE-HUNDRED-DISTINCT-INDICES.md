# Fifty admissible prime forms with one hundred different Fibonacci indices

Strengthen the matching condition by requiring that **all one hundred labels across both index roles** are different. Indices start at two, so the hundred Fibonacci values are all different as well. The exact smallest attainable maximum shift for an admissible family of fifty is as follows.

| Input parity | Sharp maximum shift |
|---|---:|
| even | F_150+1 = 9969216677189303386214405760201 |
| odd | F_151+1 = 16130531424904581415797907386350 |

For even inputs every eligible shift is odd. Each pair uses one even Fibonacci value and one odd Fibonacci value. Fifty pairs therefore need fifty different indices divisible by 3. The largest index is at least 150. When it is an ordinary index, its shift is at least F_150+1. When it is a squared index, its shift satisfies the same lower bound. For odd inputs both Fibonacci values must be odd. The hundredth admissible odd-valued index beyond 1 is 151: indices 2 through 150 contain only 99 nonmultiples of 3. The corresponding lower bound is F_151+1. More generally these same counting arguments give F_(3k)+1 and F_(3k+1)+1 for k pairs with all 2k indices different.

The data attain both lower bounds with equality. The high-index row in each certificate uses t=2 and s=150 or 151. Each prime through 47 misses the supplied common shift residue; primes above 50 miss a residue by counting. Running check_global_matching.py verifies every integer, index and small-prime check from scratch.

By the presieved DHL[50;2] theorem and composite padding argument in EVERY-NEARBY-PRIME.md, infinitely many inputs of each parity have at least two consecutive prime residuals within the indicated fixed sharp height. Every prime in that entire fixed window can simultaneously be required to arise from these specified rows. In particular the ordinary and squared Fibonacci summands at all these primes are pairwise different even when compared across their two roles.
