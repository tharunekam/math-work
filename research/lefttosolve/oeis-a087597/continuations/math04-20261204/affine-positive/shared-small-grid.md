# Shared supplier primes at the joint maximum 56,598,313

Suppose a nonterminating input leading tail with cyclic denominator (d^2) has a positive adjacent-difference leading tail whose cyclic denominator is (e^2), in the full-degree affine construction. Assume the largest prime dividing (de) is (Q=56{,}598{,}313). Then every prime dividing (de) belongs to ({3,31,487,Q}).

The [split supplier result](mixed-small-grid.md) states that each supplier (q=127,23,599) occurs on both sides or neither. Suppose one is shared. In each row below use the corresponding order prime (p), shift (H=L/p) for the joint period (L), and the same generator (g) for the two sets of fractional positions
$$
  y_i+α_i g^j/q^2+ℓ_i j/p,     y_o+α_o g^j/q^2+ℓ_o j/p (mod 1).
$$
As derived in the split result, both (α)'s are units modulo (q^2) and both (ℓ)'s belong to (ℤ/pℤ). The actual generator is a unit power of the fixed choice (g=10^{ord_{q²}(10)/p}); use the *same* permutation of (j) on both sides. This retains componentwise equality and merely changes the two possible slopes within their allowed sets. Labels (j=0,…,min(p,8)-1) already suffice.

Fix an input parameter profile ((α_i,ℓ_i)). Enumerate its translated three-digit words for the retained (j)'s with all 1,000 integer translates and the finite fractional phase transitions from the split result. This gives vectors of the two consecutive absolute differences, written as integers (b_j) in ([0,99]), with leading zero allowed. Store the exact ordered signature (((b_j-b_0) mod  100)_{j=1}^{min(p,8)-1}) as an integer in base 100. The length is fixed, so this encoding is injective. On the output side enumerate its two-digit words through their finite fractional phase transitions. Each integer phase adds a common constant to all words modulo 100 and disappears in the signature. Equality of signatures is necessary for true equality of labeled words. We allow arbitrary independent real shifts on the two sides at every ordinary position.

Under one ordinary decimal digit shift the update on each side is (F(α,ℓ)=(10α mod  q^2,10ℓ mod  p)), a permutation. Normalize only the input profile to one representative of its ordinary orbit. Every possible labeled pair reaches a state with the input in this list and the output among all (p q(q-1)) possibilities. A retained pair must still pass the same comparison at its simultaneous update by (F). The code keeps the identity of the normalized input in a bit mask with at most 21 used bits. A hash-table comparison uses equality of the full encoded signatures.

| (p,q) | Input representatives | Possible outputs per representative | Joint representatives | After first test | After next ordinary shift |
|---|---:|---:|---:|---:|---:|
| 7,127 | 21 | 112,014 | 2,352,294 | 5 | 0 |
| 11,23 | 11 | 5,566 | 61,226 | 1 | 0 |
| 13,599 | 6 | 4,656,626 | 27,939,756 | 0 | — |
| 23,599 | 4 | 8,238,646 | 32,954,584 | 0 | — |

Consequently none of the three suppliers can occur on both sides. Together with the split result this removes 127, 23 and 599 entirely. The [order inequality](prime-order-descent.md) and [order table](exceptional-q.md) then remove their dependents 7, 11 and 13, proving the stated support containment. The counts are over a necessary comparison allowing extra arbitrary phases, so no untested middle coefficient, input numerator bound, or terminal digit is assumed. This is a conditional affine endpoint result.

Compile the [source](shared_small_grids.cpp) with `g++ -O3 -std=c++17 shared_small_grids.cpp -o /tmp/a087-shared` in this directory. Execute the binary with one argument 7, 11, 13, or 23. Each finished with status zero. [7](shared-grid-p7.json) · [11](shared-grid-p11.json) · [13](shared-grid-p13.json) · [23](shared-grid-p23.json)
