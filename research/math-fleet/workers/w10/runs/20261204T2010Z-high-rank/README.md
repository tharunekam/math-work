# Contemporary full-split curves and integer normalization

MO511399 remains unsolved. This packet tests three published full-2-torsion curves from the November2026 Layr-Labs elliptic rank challenge, entered in the NSF ICARM leaderboard as8283,8284,8372. Original discoveries and rank credit belong to the source contributors. We acknowledge ICARM and NSF Grant DMS2425401.

Each exact source .ec file is preserved without alteration. Its stated rational points are checked exactly. No rank computation or independence certificate is claimed in this packet; rank is not required to generate and test rational points.

## Exact coordinate changes

For Weierstrass coefficients a1,a2,a3,a4,a6, use X=4x and Y=8y+4a1*x+4a3. Then Y^2=X^3+b2 X^2+8b4 X+16b6, where b2=a1^2+4a2, b4=a1*a3+2a4, b6=a3^2+4a6. The three integral roots are recovered by exact integer bracketing of the largest root and an exact quadratic discriminant. All three roots and all supplied points are checked in the resulting cubic.

Generate every coefficient vector with sum of absolute values at most the stated radius, identifying simultaneous negation. Apply all four rational 2-torsion translates. Generated points are checked and duplicate abscissas removed. Branch points are excluded as marked inputs.

The normalizer is the independently calibrated shifted-involution implementation, adapted only to take three rational branch roots directly. The optimized variant additionally uses gcd_Q(a/b,c/d)=gcd(a,c)/lcm(b,d) for reduced fractions and the necessary strict distance filter |x-r_far|>2*root_spread. For a valid model, x-r_far=(origin-r_far)*(1+a_far*positive_integer), and origin-r_far exceeds the root spread, proving that filter. The known five-mark(1,2,53) calibration still recovers origin0 and step1.

## Executed finite results

The radius2 pools contain624,728,728 distinct abscissas respectively. All eight oriented branch charts have zero necessary compatible pairs. The radius3 pool for8283 contains5248 distinct abscissas and also has zero compatible pairs. Therefore no chosen six from any of these pools can normalize to the required positive integer data, for any rational origin or coefficient heights. This is not a statement about all rational points on the source curves.

The saved function-body source can be loaded with new Function(source)(). parseEc reads the unchanged .ec files, pointPool(ec,radius) enumerates the exact source pool, and cliqueNormalization(ec.roots.map(Q), pool.entries.map(e=>e.P[0]),6) performs the complete normalization test for that finite pool. The original version and optimized version are retained separately. The receipt records actual counts and elapsed times; there is no Lean source or official checker receipt because no valid new root witness resulted.
