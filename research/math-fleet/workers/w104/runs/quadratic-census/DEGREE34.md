# Exact computational classification in degree 34

The 33 known Frobenius orbits exhaust the differentially 4-uniform power permutations of GF(2^34). This is a finite computational upper bound combined with W23's universal lower bound. The exhaustive upper bound was independently replayed in ordinary code. It has no Lean kernel verdict.

Let m=17, q=2^m, A=q-1, H=q+1 and M=q²-1. For a unit d modulo M define s=d mod A and r=d mod H. The Frobenius orbit has 34 members. Each orbit has a unique pair with s the least rotation of its 17-bit word and 1≤r≤q/2. In fact the first condition fixes an exponent rotation up to adding 17 to its rotating index. This last rotation interchanges r and H-r. The first condition is unique since 2 has order 17 mod A and s is a unit. There are 11,452,896,600 unit exponents, hence 336,849,900 orbits before screening.

1. Restrict to the subfield K=GF(q). Of its 7,710 unit Frobenius orbits, 7,675 admit explicit six-input collisions. The remaining 35 have uniformity precisely two on K. Each surviving residue has φ(H)/2 = 43,690 possible normalized r coordinates, leaving 1,529,150 orbits upstairs.
2. For each of those candidates test the derivative at 1 on K and on the relative-trace-one set. Let z generate the norm-one subgroup. For z^j ≠ 1, take x=1/(1+z^j), so x^q=x+1. Put t_j=z^j+z^(-j). Then (x(x+1))^(-1)=t_j and (x^d+(x+1)^d)^2=t_(rj)/t_j^s. Distinct j from 1 through q/2 give distinct unordered pairs. Combine their output squares with the derivative output squares from the subfield. Each third pair at the same output gives six distinct inputs. This produced 1,528,519 certificates from 1,175,392,787 trace-one pair evaluations. A separate binary-exponentiation implementation verified every certificate in the full quadratic extension, independently of the Dickson-polynomial calculation.
3. Exactly 631 normalized classes survived the two slices. Of them 33 are the known families. Enumerate them from ordinary inverse, the Gold powers 2^j+1 and Kasami powers 2^(2j)-2^j+1 for 1≤j<17 and gcd(j,34)=2, and the compositional inverses of the last two families. The archived W23 lower-bound theorem gives each of the 33 classes uniformity four.
4. The other 598 classes fall into 299 inverse pairs. The finite-field search found six inputs at a single output for one class in every such pair. The CSV stores actual elements of the full field in the tower basis. Independent Python carryless multiplication checked both orientations of each of the three pairs. Inversion preserves differential uniformity: for a permutation f, f(x+a)=f(x)+b corresponds bijectively to f⁻¹(y+b)=f⁻¹(y)+a. A nonzero input difference yields nonzero b. Power-map scaling restores difference one if desired.

The base model uses X^17+X^3+1. Multiplication by X goes once through all 131,071 nonzero words before returning to 1, certifying a field. The extension basis satisfies u²+u+1=0, irreducible over K because m is odd. Integer x represents its lower 17 bits plus u times its upper 17 bits. Addition is XOR. In the archived full-field CSV, x0, x1, x2 are even integers and the other three inputs are their XOR-with-one partners.

## Reproduction

From the folder containing these sources, use a new output directory. The largest intermediate CSV is about 57 MiB and its SHA-256 binds all normalized trace-one witnesses. The smaller full-field certificate and its 598-class inventory are included directly.

```sh
mkdir -p replay34
for name in subfield_sieve two_slice replay full_collision
do
  c++ -O3 -std=c++17 -Wall -Wextra -Werror "$name.cpp" -o "replay34/$name"
done
replay34/subfield_sieve 17 0x9 > replay34/base.csv
python3 check_base.py 17 0x9 replay34/base.csv
replay34/two_slice 17 0x9 replay34/base.csv > replay34/slice.csv
replay34/replay 17 0x9 7 replay34/slice.csv
python3 nonstandard.py 17 replay34/slice.csv > replay34/residual.tsv
replay34/full_collision 17 0x9 replay34/residual.tsv 2100000 0 > replay34/final.csv
python3 check_final.py 17 0x9 replay34/residual.tsv replay34/final.csv
sha256sum replay34/{base.csv,slice.csv,residual.tsv,final.csv}
```

| Output | SHA-256 |
|---|---|
| base.csv | 270335bf5d746cda4756364f9b5691116d0a9883b3e5deeaff489af2090a6fb9 |
| slice.csv | d0b1c6932beb9f44f2763befb17c54bbf7b33cf133ca6edd7a7a22e9d1d208b5 |
| residual.tsv | 7de2548ce60104af5140bfabafc6b08a36c155812c48ccad51f05b5e5ade31ae |
| final.csv | 9a8818390021adc3f7c68b6b1c9267a23c64150540a3e2662271eebb049a875e |

The six-input obstructions also lift to any field degree divisible by 34 for exponents reducing to these nonstandard classes modulo 2^34−1. The universal exclusion for all other even degrees remains open.
