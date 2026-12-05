# Reproduction receipts

## Four positive marks and scalar Pell recurrence

Source commit d319dd3fb39d9b7957ffebc488c36efe950c12b7, ChebyshevMarks.lean, SHA-256 50fa1c983f82e9aa8edb7c42e7c92fc889e7f74dce3dde7f4eb3be2e2b2d8d7c.

    verification/toolchain/bin/lean verification/mo-511399/ChebyshevMarks.lean
    Lean (version 4.33.1, x86_64-unknown-linux-gnu, commit 819816b2e0a3bf405af45ae5c7af2491d8f5bee6, Release)
    'W122.ChebyshevMarks.four_positive_inputs' depends on axioms: [propext, Classical.choice, Quot.sound]
    'W122.ChebyshevMarks.orbit_valid' depends on axioms: [propext, Classical.choice, Quot.sound]
    'W122.ChebyshevMarks.orbit_increases' depends on axioms: [propext, Quot.sound]
    exit 0

## Finite specialized rank searches

GP/PARI 2.17.2 ellrank on the 26 primitive four-mark fibers with second coefficient below 10¹² among the source range n≤2048, 0<b≤10¹⁵⁰. The JSON lines store the rank intervals, Sha entry and all returned rational points. Every returned point was checked on the cubic with exact rational arithmetic. Rank bounds agree at both ends for 23 curves. Two concrete sets of five independent rational points arise on (4,21,1398037) and (8,517,79712049029). Other rows may report a rank without returning that many points. Reproduce from this directory with python chebyshev_rank.py cheby-small-input.json, with GP available at pari-local/gp-2.17.

On (4,21,1398037), adding the new Q from IndependentPoint.md to P0,P2,P3,P6, the signed word ball of radius ten and all torsion translates gave 72,731 nonzero finite-coordinate tests and only the known four positive integral inputs. At radius twelve, every admissible rational origin among all 85,304 outer-component finite abscissae was tested for integral normalization. If the origin is p/q² in lowest terms, the smallest positive step for integral slopes is L/q² with L=lcm_i(p−e_i q²). An integral input forces the candidate denominator to divide q²; all larger steps give subcollections of the minimal-step inputs. Twenty origins even permitted two positives under the largest observed abscissa bound. Only the original normalization gave at least two marks, exactly 2,3,6,16643. The torsion-translated word ball includes all four choices of branch pole.
