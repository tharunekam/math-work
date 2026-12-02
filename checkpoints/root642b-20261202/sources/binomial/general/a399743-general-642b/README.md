# Signed binomial rows and the limits of a local repair

Row 147 has an exact 51-term witness for A399743. This note addresses whether the improvement from the 59-term standard representation can be repeated by using bounded-width changes. The all-rows inequality remains open in this investigation.

## A uniform bound on bounded-width changes

For a fixed row n write w_k = binom(n,k), with 0 ≤ k ≤ floor(n/2). Folding the two equal coefficients at k and n-k gives integer coefficients x_k in [-2,2]. When n is even its middle coefficient is in [-1,1]. The cost is the sum of |x_k|. A change between feasible folded vectors has coordinates in [-4,4].

Fix L ≥ 1. Consider all exact changes supported in some folded interval [k,k+L] and with each coordinate of magnitude ≤ 4. Assume the interval lies in the folded row. For a fixed nonzero coefficient template c_0,...,c_L, the number of admissible starting positions in any row is at most L. To see this, divide the integer relation by binom(n,k) and multiply by (k+1)...(k+L). This gives P(k)=0 for the polynomial

    P(X) = sum_{j=0}^L c_j (n-X)(n-X-1)...(n-X-j+1) (X+j+1)...(X+L).

Here an empty product is 1, and the degree is at most L. If P vanished identically, evaluation at X=-L would force c_L=0. Next X=-(L-1) forces c_{L-1}=0. Continuing to X=-1 eliminates all c_j with j≥1, because the surviving diagonal term at X=-j is a nonzero product of positive integers. Evaluation at X=0 then gives c_0=0. The polynomial is therefore nonzero and has at most L roots.

There are at most 9^(L+1)-1 nonzero templates. The union U of coordinates touched by all such moves in an entire row satisfies

    |U| ≤ (L+1)L(9^(L+1)-1).

For rows shorter than L+1 folded coordinates the same upper bound holds directly. A shorter interval can be padded with zeros on either end. The bound holds for any adaptive sequence of moves with intermediate feasible vectors. Every coordinate outside U retains its initial value, and the total saving on U is at most 2|U|. Arbitrarily many bounded-window steps therefore save at most a constant depending on L.

For the standard five-period signed representation, the positive and negative residue classes remain disjoint after folding. In an odd row 2m+1 the positive residues are m,m+1 and the negative residues are m+2,m-1 modulo 5. In an even row 2m the positive folded residues are m±1 and the negative folded residues are m±2. Its cost is 2n/5+O(1), while A399743 requires n/3+O(1). Any strategy that starts from this representation and stays within a uniformly bounded move width and the folded coefficient bounds therefore fails for all sufficiently large n. Obtaining a saving n/15-O(1) requires widths satisfying n=O(L² 9^L). The argument leaves room for long-range moves, for shifts involving coefficient sizes that grow with n, and for direct constructions.

## What changed in row 147

The exact 51-term vector differs from the standard folded vector at 59 of 74 coordinates. Its total absolute change is 78, and the affected indices run from 1 to 73. The only consecutive block of nonzero changes whose *entire* weighted sum is zero is the entire range from 1 through 73.

A change is conformal to their difference d when each affected signed coefficient has the same sign as d_k and magnitude in [1,|d_k|]. Exhaustive meet-in-the-middle on one, two and three distinct indices per half finds no nonempty zero-sum conformal change on at most six distinct folded indices. This checks arbitrary locations across the entire row. It leaves open decompositions with larger support or intermediate reversals. The script uses integer arithmetic and reads the independently checked 51-term witness.

## A modular transport family

Let p be an odd prime other than 5 and let χ equal (5/p). Write φ=(1+sqrt(5))/2 and ψ=(1-sqrt(5))/2 in the field of p² elements. The p-th power map fixes both roots for χ=1 and interchanges them for χ=-1. Binet's formula gives F_(a p^e) = χ^e F_a (mod p) for every nonnegative a and e. In the same characteristic, (1+X)^(a p^e)=(1+X^(p^e))^a.

Consequently, whenever an exact signed row-a witness uses indices j, scaling those indices to j p^e and multiplying the signs by χ^e yields a signed row-(a p^e) representation modulo p with precisely the same number of terms. In particular the row-147 witness supplies a 51-term modular witness for infinitely many larger rows. For p>147 all other indices have binomial weight zero modulo p. This construction supplies no bound for the integer residual divided by p.

A more restrictive exact identity for possible folded solutions holds in every row n=2p+1 with p≥11. Modulo p the six active original positions have indices 0,1,p,p+1,2p,2p+1, with weights 1,1,2,2,1,1. Frobenius gives F_(2p+1)=F_3=2 (mod p) for χ=1, and F_(2p+1)=(φψ²-ψφ²)/(φ-ψ)=1 (mod p) for χ=-1. Thus, for a folded vector representing F_n over the integers,

    x_0 + x_1 + 2 x_p = 2 if χ=1, and 1 if χ=-1.

This equality is exact because its left side lies in [-8,8]. It explains one family of sparse modular constraints used in the row-147 search, with p=73. Neither this condition nor the modular transport proves an exact integer representation for the larger rows.

## Replay

Use Python 3.10 or later with its standard library, from this directory.

    python witness_delta.py > /tmp/row147-delta-replay.json
    cmp witness-delta.json /tmp/row147-delta-replay.json
    python modular_transport.py > /tmp/row147-transport-replay.json
    cmp modular-transport.json /tmp/row147-transport-replay.json
    sha256sum -c SHA256SUMS
