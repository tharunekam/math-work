# What the neighbor stars predict about an edge

For a cube graph write f_i(x) for the 0/1 status of the i-edge at x, X_i=(−1)^{f_i}, b=1−2p, v for vacancy, F for full-square frequency. Choose a uniform root x and uniform ordered distinct axes i,j. Then the predictor D_i f_j(x), the XOR of the two j-edges at the endpoints of the queried i-edge, predicts its status with exact accuracy

    Pr[D_i f_j(x)=f_i(x)] = p+v−F.

In particular a square-free graph has accuracy p+v. This is the short cross-correlation identity in degree_and_empty_pairs.md averaged over directions; its derivation does not require polynomial rows. It can also be checked by splitting squares by number and positions of retained edges.

At any cofinal density-extremizing sequence, no predictor reading only o(n) ordinary vertex bits in expectation can exceed accuracy p*+o(1), where p* is the limiting extremal cube density. This follows from the marked-direction face restriction theorem; independent auxiliary randomness and a random distinct axis j are allowed in the predictor. Any such algorithm approximating D_i f_j therefore has error at least v−o(1). The two explicit neighboring edge-status queries compute this same derivative exactly. This conclusion concerns the derivative, which may be much simpler than computing the individual row.

## A finite bound for coherent derivative Fourier energy

Put Z_ij(x)=X_j(x)X_j(x+e_i), r=E_ijx Z_ij, and Y_i(x)=E_{j≠i} Z_ij(x). The quantity Y_i is the signed agreement rate of the two endpoint stars in all axes other than i. The predictor identity gives

    D := E_{i,x}[(X_i−b)Y_i] = 2(v−F)−b(1+r).

Use normalized Walsh coefficients of functions on the whole cube. For a cutoff d set L=E_i[(EX_i−b)²+Σ_{0<|S|≤d} X̂_i(S)²]. For each i restrict supports to S not containing i and set t_S=|S|/(n−1). Define

    A=E_i Σ_{|S|>d} (1−t_S) X̂_i(S)²,
    C=E_i Σ_{|S|>d,t_S<1} Ŷ_i(S)²/(1−t_S),
    Q=E_{i,j} Σ_{|S|>d} Ẑ_ij(S)².

Then |D|≤√L+√(AC), C≤Q and A≤(1+r)/2−b². Indeed Z_ij ignores j as well as i, so only a fraction 1−t_S of the terms in Ŷ_i(S) can be nonzero. Cauchy gives Ŷ_i(S)²≤(1−t_S) E_j Ẑ_ij(S)² and gives Ŷ_i(S)=0 when t_S=1. Apply Cauchy in Parseval to X_i−b and Y_i on low and high supports separately, using the reciprocal weights shown on high supports and E Y_i²≤1 on low ones. Lastly Parseval for the first derivative of X_j gives E_i Σ_S (1−t_S) X̂_i(S)²=(1+r)/2. Removing the constant costs at least b².

The inherited marked-row Fourier theorem for a density-maximizing sequence gives L→0 for every d=o(n). Passing to convergent parameters, the signed derivative energy C, and hence Q, has liminf at least [2v−b(1+r)]²/[(1+r)/2−b²] whenever the denominator has positive limit. A vanishing denominator forces the numerator to vanish as well. This bound applies to the *average* Y_i, so positive vacancy at p*=1/2 forces substantial high-degree energy even after averaging the derivative over its second direction. At p*>1/2, write μ=2p*−1. In a square-free graph (1+r)/2, the equal-parallel-edge probability, is at least v+(2p−1): empty squares are distinct from both-present parallel pairs, whose frequency is at least 2p−1 by a union bound. Hence the limiting numerator in absolute value is at least 2[(1+μ)v+μ²].

The standalone executable checks every Q3 graph, verifies the exact prediction formula in all 4,096 cases, and tests the four cutoff inequalities on 16,384 cases including the singular support t_S=1.
