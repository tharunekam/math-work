# Exact modular representation counts through the authoritative interval

Let M be the product of the primes p with 5≤p≤1999. For each n from 1 through 16384, count all ordered triples of residues (a,b,c) modulo M representing n by three square-pyramidal values. The count for n=8782 is strictly smaller than the count for every other n in this interval. It also ranks first for the cutoffs 499 and 997. The ordering can change at smaller cutoffs: at 199 there is one smaller n. The last prime cutoff through 1999 at which 8782 did not uniquely minimize the count is 761.

For p≥5 both 2 and 24 are units. With f(x)=x³−x, the local count is therefore the number c_p(24n) of ordered triples with f(x)+f(y)+f(z)=24n in the prime field. The code forms the frequency table of f, convolves it twice over the additive group, and checks that the total mass is p³. At all primes through 13 the resulting table is independently compared with a direct three-nested-loop count. Each entry fits an exact signed 32-bit integer below the stated cutoff. All CRT products and all rank comparisons use arbitrary-precision integers.

CRT gives the exact count product_p c_p(24n). All n have the same denominator M² when normalized against a uniform fiber. For 8782 the normalized count at 1999 is approximately 0.079899694005298; the receipt includes its exact numerator and denominator. The running values do not assume convergence of an infinite Euler product or predict a height bound. A small positive count modulo M is compatible with both existence and nonexistence of an integer witness.

    node rank.mjs | diff -u receipt.json -
