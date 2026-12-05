# Complete classification of powers with two positive antipodal bits and one negative bit

Let q=2^m with m≥6, and take 1≤j≤m. On GF(q²) the power with exponent

    d=q+1−2^j

is a four-uniform permutation **exactly when m is odd and j=m−1**. There it is the classical Gold power 2^(m−1)+1. For even m and j=m−1 it is an APN nonpermutation. For every other j its differential uniformity is at least six. The odd midpoint j=(m+1)/2 has exact uniformity eight. The statement applies for arbitrary j growing with m, throughout the full index range.

Consequently, after cyclic rotations, this classifies every exponent 2^a+2^(a+m)−2^b modulo 2^(2m)−1. Conjugating the exponent by the q-Frobenius changes j by m and preserves the two antipodal positive bits. Thus it suffices to use the indicated index interval; j=m and j=0 are equivalent and give a Frobenius power. This is an ordinary theorem assembled from the subfield reduction and prior results credited below.

## Generic indices

For 2≤j<m put r=j−1 and t=m−r=m−j+1. Over GF(q) the exponent d reduces to 2−2^j=2(1−2^r). The negative exponent is a binary Frobenius rotation of the positive single-run exponent 2^t−1. In particular the complete derivative distributions agree up to permuting output labels. The distinguished output one is fixed by these rotations. Its ground fibre has size 2^gcd(m,r+1)=2^gcd(m,j). All other fibre sizes are of the form 2^e−2, including the possible exceptional output zero. These identities are the linearized fibre formulas of Blondeau–Canteaut–Charpin.

For odd m the ground power can have uniformity at most four only if it is APN: the fibre at one is two or at least eight, and no other fibre has size four. Cheng and Hu's December 2026 preprint proves that the APN run lengths in this range are exactly 2,(m+1)/2,m−1. These correspond to j=m−1,(m+1)/2,2.

For even m and odd j the endpoint exponent gcd(m,j) is odd. The same fibre-size argument again turns “at most four” into APN. Göloğlu's even-degree theorem leaves only t=2, or j=m−1. For even m and even j, r=j−1 is odd. If gcd(m,r)>1, the zero fibre already has 2^gcd(m,r)−2≥6 inputs. Otherwise the ground run is a permutation. The complete [even-dimensional single-run classification](../mersenne-all/ALL-CYCLIC-RUNS.md) then leaves only t=m−1 (j=2) in the present non-Frobenius range. Ground-field fibres persist in the ambient field.

## The surviving indices

* At j=1 the exponent is q−1; every nonzero ground element maps to one and the fibre at zero contains at least q−2 inputs. At j=m the exponent is one and its derivative is constant.
* At j=2 the exponent is q−3. The prior [W23 all-degree certificate](../../../../w23/runs/20261204-a401119/inverse-index/QMINUS3-COMPLETE.md) supplies at least six inputs for every m≥6.
* At j=m−1 the exponent is 2^(m−1)+1. Its differential uniformity is 2^gcd(m−1,2m). For odd m this is four and the exponent is a unit since 2m/gcd(m−1,2m)=m is odd. For even m it is two and the exponent is divisible by three.
* At j=(m+1)/2 for odd m, set A=2^j. Here A²=2q. Hence (q+1−A)(q+1+A)=q²+1≡2 modulo q²−1. Both powers are permutations. The negative-bit power is an inverse followed by binary Frobenius of the positive-bit power q+1+A. Xiong, Yan and Yuan determined the differential spectrum of that positive power; its exact maximum is eight in every odd m≥5. Inverting a permutation preserves its differential uniformity, as it interchanges input and output differences. Hence this last candidate is also settled without a finite search.

The reduction through single-run ground exponents and the reciprocal midpoint identity are the steps connecting these earlier results. The global four-uniform-power conjecture includes other exponents.

### References

* [Blondeau, Canteaut and Charpin (2011)](https://arxiv.org/abs/1108.4753), linearized derivative fibres of binary runs.
* Göloğlu, IEEE Transactions on Information Theory 58 (2012), 6986–6988, even-degree APN classification.
* [Cheng and Hu, Theorem 1.1](https://arxiv.org/abs/2612.01066), the December 1, 2026 odd-degree APN classification, currently a preprint.
* [Xiong, Yan and Yuan](https://doi.org/10.1007/s10623-017-0416-7), On a conjecture of differentially 8-uniform power functions, Designs, Codes and Cryptography 86 (2018), 1601–1621.
