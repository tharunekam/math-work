# Sadowski’s two rational generators, group shells 3 through 6

For every positive integer t, let b=12t+7, c=12t²+19t+8. On E: y²=(x+1)(bx+1)(cx+1) take the points

    P=(0,1),     Q=(4t+1,4(2t+1)(3t+1)(4t+3)).

For 3≤|m|+|n|≤6, and every rational two-torsion point T including infinity, the only integral abscissa x(mP+nQ+T) is

    H(t)=(16t²+20t+5)(144t³+276t²+157t+24).

It occurs for (m,n)=(1,2) or its negative, and T=(−1/c,0). Every other abscissa in the specified shell is finite and nonintegral for every positive integer t. Consequently there is no new positive mark from these group words, including on every positive Pell fiber s²=33t²+46t+17, with either sign of s. H is the already known fifth mark on those fibers. The result says nothing about larger group words, specialized points outside the generated subgroup, or other coefficient triples.

## Arithmetic certificate

Simultaneous negation of m,n preserves abscissas after any two-torsion translation. Keeping m>0, or m=0 and n>0, gives 36 coefficient pairs and 144 coordinates after the translations T=O, (−1,0), (−1/b,0), (−1/c,0). The fourth-shell computation previously archived with the companion generator of nonzero coefficient is separate. Here the companion coefficient is zero throughout.

To construct the functions, use u=bc(x+1), v=bc y. The equation becomes v²=u(u²+Au+B), with roots 0,bc−c,bc−b. If u₁,u₂ are distinct, multiplication of the ordinary addition/subtraction formulas gives

    u(P₁+P₂)·u(P₁−P₂)=[(u₁u₂−B)/(u₁−u₂)]².

Doubling gives (u²−B)²/[4u(u²+Au+B)]. Translation by a two-torsion point with u=e gives e+(e−e₁)(e−e₂)/(u−e), where e₁,e₂ are the other roots. shell.py uses these identities over Q(t). After reduction and normalization to primitive integer numerator/denominator arrays with positive leading denominator, all 144 functions are distinct. The independent code verifies every one of these generic rational functions by the ordinary chord-and-tangent law in the original (x,y) variables.

For a nonpolynomial x=N/D, divide in Q[t]: x=A+R/D, deg R<deg D and R≠0. Let h be a common denominator for the coefficients of A. Find an integer t₀≥1 such that the following three polynomials, expanded at t₀ in ascending powers of t−t₀, have nonnegative coefficients and strictly positive constants:

    sign(leading coefficient of R)·R,     D+hR,     D−hR.

Then 0<|R/D|<1/h for all real t≥t₀. At integral t, A(t) belongs to (1/h)Z, so x(t) cannot be an integer there. This certificate also rules out poles on that ray. all_integers.py found such shifts for all 143 nonpolynomial functions, with maximum 318. verify.py independently recomputed the polynomial divisions with rational lists and rechecked all three shifted coefficient arrays from the binomial theorem. It evaluated every remaining integer 1≤t<t₀ with exact ordinary elliptic-curve addition: 1,838 chart-parameter pairs, no poles and no integral outputs. The only positive Pell parameters below these refined cutoffs are 4 and 47.

The supplementary direct Pell enumeration in shell.py used the coarser coefficient-norm cutoffs to check all 395 eligible chart-parameter pairs through the respective thresholds. With w=33t+23 the norm is w²−33s²=−32. For w,s>0 with s≥23, the inverse norm-one unit sends (w,s) to (23w−132s,23s−4w), both positive with smaller second coordinate. Positivity of the first follows from 33s²>32·529; positivity of the second follows from w/s<√33<23/4. The desired strict decrease follows from w/s>11/2 for s≥23. Enumerating s≤22 gives exactly (1,1),(10,2),(34,6),(109,19). Their forward orbits under (w,s)↦(23w+132s,4w+23s), filtered by w>23 and w≡23 mod 33, therefore contain every positive Pell parameter; the opposite sign of s gives the same abscissas. The uniform adjacent-integer argument above independently removes the need for any Pell assumption.

## Reproduction

Run shell.py, all_integers.py, then verify.py using Python and SymPy. functions.json.gz stores canonical numerator and denominator coefficient arrays in descending order. sharp-bounds.json records each cut point and grid denominator; integer-exceptions.json records the ordinary-addition replay and all results. The uncompressed canonical-function data SHA-256 is a176d5bc3f33c0c6382f93894a754817b554a3a55a6d2626c257116af75b026f.
