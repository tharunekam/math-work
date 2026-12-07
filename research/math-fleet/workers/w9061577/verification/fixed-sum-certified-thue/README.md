# Exact norm certificates for fixed sums in A000330(8782)

Run `gp -q -s 150000000 --default parisizemax=2200000000 <replay.gp` in this directory. Both final lists of solutions are empty. The signed height of a putative triple is unrestricted in these calculations. The residual quartic from the second 2-covering at j = −54 and one of two residual targets at j = 19 are addressed here. The global existence question remains open.

At j = −54 the homogeneous identity Q(10s,t) = −500 F(s,t), with Q(X) = X⁴ − 4X³ − 120X² − 64600X + 63500 and F(X) = −20X⁴ + 8X³ + 24X² + 1292X − 127, turns F(s,t)=1 into a norm equation with signed norm −500. The program enumerates all six possible ideals by their prime ideal factorizations. For ideals 1, 2, 5 and 6, it verifies I²=(τ). The two units, −1 and τ give four independent square classes under reduction at explicit degree-one prime ideals. Dirichlet gives dimension three for U/U² in signature (2,1). Hence τ cannot be a unit times a square and I cannot be principal. Ideals 3 and 4 have explicitly verified generators of the required signed norm. Two such generators for one ideal differ by a unit of positive norm.

The generators are supplied as explicit norm representatives to PARI's thue, which then uses the finite-index unit subgroup. The unit regulator is 808942.49724096076585256586619841245205 in this presentation. Friedman's regulator lower bound 0.2 gives unconditional unit index at most 4044712, the index bound used by PARI. Hanrot's finite-index reduction yields the empty solution list. The separate mod-8 and reversible change-of-variables receipts in fixed-sum-descent exclude the other two nonneutral classes and universal 3-adic nonhalving excludes the neutral class. Together these exclude the fixed sum j = −54.

At j = 19 variable exchange gives the reciprocal quartic in replay.gp and preserves existence among integral pairs. The target 12996 has two candidate ideals and both signed representatives are verified. The other target 361 requires its own certificate.

References: https://pari.math.u-bordeaux.fr/dochtml/html/Polynomials_and_power_series.html#thue, https://pari.math.u-bordeaux.fr/archives/pari-dev-1411/msg00006.html and https://doi.org/10.1090/S0025-5718-99-01124-2 .

## Completion of the signed fixed sum j = 19

For target 361 the normalized signed norm is −337320927. Both enumerated ideals are nonprincipal. The replay initializes an exact compact S-unit system in the identical number field, reconstructs the generators of the stated ideal powers and verifies each ideal identity. The residue certificates exclude principality for each ideal. The complete norm representative list is empty. For target 12996 the signed norm is −12143553372, and PARI's finite-index reduction with both certified representatives also gives an empty list. Run `gp -q -s 150000000 --default parisizemax=2200000000 <replay-19a.gp` for the additional certificate. These results exhaust the two remaining quartics at j = 19.
