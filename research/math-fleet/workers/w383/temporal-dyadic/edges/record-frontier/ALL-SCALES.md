# An all-scale bound on the position of the first dyadic discrepancy

Let e(r) be the smallest right-moving coordinate differing at times 0 and 2^r in the genuine single-seed orbit. The discrepancy persists with lag 2^r at every subsequent age. The coordinate sequence is strictly increasing.

Define T(0)=265 and T(n+1)=T(n)+2^(T(n)−1). For every n and every integer s satisfying 9≤s<T(n), Lean proves 2s+7≤e(s)+n. The base interval uses the actual kernel calculation e(8)=24, e(9)=25. As each new unit of loss becomes possible, the certified range of scales increases by an exponential in the preceding threshold.

To see the extension, suppose the bound with n units of loss first fails at time j before the next threshold. Then j≥T(n). At j−1 that bound holds. Strict increase forces the step from e(j−1) to e(j) to be exactly one, and the resulting deficit is exactly one. The already verified Newton restart then gives e(j+u)≥e(j)+2u for every u<2^(j−1). This covers the rest of the new interval. The argument tracks the actual turning coordinate in this orbit. It implies neither a corresponding upper bound nor the stationary center's requested density.

Independent mathematical review checked the first-failure quantifiers and endpoint. The file FrontierDebt.lean and its receipt provide the exact kernel acceptance.
