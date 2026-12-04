# An exact two-sided uniform Kummer-height comparison

For the coefficient-two Jacobian, the normalized canonical height attached to 2Θ satisfies −43<hhat(Q)−hκ(Q)<7 for every algebraic point Q. Together with the ten verified [128] samples, this gives a lower bound 1/20 for the Gram eigenvalues using exact arithmetic throughout. No numerical HeightConstant output is needed.

Write κ(Q)=(X₀:X₁:X₂:X₃), and let δ₀,...,δ₃ be the integer quartics for multiplication by two already certified by the rank-135 checker in ../ratio2-explicit-gaudron. In the chart X₀=1 set T=X₁,N=X₂,Y=X₃. If t₁,t₂ solve s²−Ts+N=0, D is the coefficient-two sextic and F₀=72+32T−100TN+32TN²+18N³, the fourth coordinate is (F₀−2z₁z₂)/(T²−4N). Squaring gives the quartic after one exact cancellation,
    
    (T²−4N)Y²−2F₀Y+(F₀²−4 Res(s²−Ts+N,D))/(T²−4N).

This identity holds on the dense set of ordinary pairs and hence on the entire Kummer surface. Homogenize to F. Form the coefficient matrix of the 280 homogeneous degree-nine products of the five quartics (F,δ₀,...,δ₃) with all 56 degree-five monomials. Its reduction modulo 65537 has rank 220, the number of degree-nine monomials in four variables. Select independent columns, then solve over Q against (X₀⁹,...,X₃⁹), verifying all four polynomial identities over Q by exact multiplication. Clearing the common positive denominator d, the four integer coefficient vectors have maximum sum of absolute values

    K=8241625554107631045351047737612884766642057688423333888 < 2^183.

At an archimedean place each identity bounds the ninth power of the coordinate sup norm by (K/d) times its fifth power times the duplication sup norm. The term containing F vanishes. At each finite place the analogous factor is |1/d|_v because all coefficient numerators are integral. Summing the local logarithmic bounds with the normalized local degrees cancels the contribution of d by the product formula. Thus hκ(2Q)≥4hκ(Q)−log K. The telescoping geometric series gives hhat(Q)−hκ(Q)≥−(log K)/3>−43, since log2<7/10. The opposite uniform inequality <7 follows from the four exact integral quartics. Both arguments permit arbitrary scalar representatives and arbitrary number fields.

Run macaulay.py --gp <path-to-gp> to verify the degree-nine identities and compare stdout to bound.json. Run PARI/GP on ../../general/ratio2/twist4-certificate/even.gp followed by height128.gp, comparing stdout to bits128.txt. Seven exact doublings in the even-degree divisor chart yield the ten primitive projective bit exponents. Run gram128.py and compare to gram128.json. It encloses log 2 by a rational atanh series and checks positive leading minors of the enclosed Gram matrix minus its error norm and (1/20) times the identity. See ../ratio2-height-constants/HEIGHT_CONSTANTS.md for the geometry and chart conventions.
