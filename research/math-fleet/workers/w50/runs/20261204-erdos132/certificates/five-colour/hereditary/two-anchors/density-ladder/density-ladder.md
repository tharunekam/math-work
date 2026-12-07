# A sharp hierarchy of regular polygon reconstructions from one dense circle

Let A be a finite plane configuration with n points and at most one distance occurring at most n times on unordered pairs. Suppose h of the sites lie on a fixed circle of positive radius and n+3≤2h. Encode those h sites by a set X of nonzero complex numbers using the center as origin. The previously proved even-order singleton correction gives q=|X/X|≤n. This packet applies Kneser's addition theorem to identify the entire shape of such a circle throughout the range q<2h.

Let H stabilize X/X, choose m=|H|, and let a count the occupied cosets of H in X. Every occupied coset is a regular m-gon on the original circle. The union C of all these polygons contains the h sites and has exactly their chord spectrum. Exactly (2a−1)m quotients occur. More precisely, for any k≥1 with (k+1)n<(2k+1)h, there are at most k of these polygons. If a=k, the simultaneous integer inequality

    (k+1)(n−(2k−1)m)+(2k+1)(km−h)<m

bounds both the ambient order surplus and the total count of missing polygon vertices. For density greater than three fifths and n≥10 this gives one or two regular m-gons, with 3(n−3m)+5(2m−h)<m in the two-polygon case. The successive angular thresholds 2/3, 3/5, 4/7, 5/9,… are sharp: at equality for the k-th threshold a progression of k+1 whole cosets in a large cyclic quotient has 2k+1 difference cosets. These are sharpness examples for the angular statement and do not assert the entire planar rarity hypothesis.

## Why the difference order is exact

The stabilizer H is finite because X/X is finite and nonempty. The full circles of H are exactly the fibers of z↦z^m, as finite subgroups of nonzero complex numbers consist of all roots of unity of their order. Write b for the number of occupied quotient fibers. Then q=bm and h≤am. The Kneser inequality |XH|+|X⁻¹H|≤|X/X|+m yields 2am≤bm+m. Since bm<2h≤2am, integer division forces b=2a−1. Completing X to XH preserves its quotients because H stabilizes Q and (XH)/(XH)=QH=Q. The physical argument recovers every original and every completed chord through the normalized unit quotient; it also proves that the selected regular polygons are pairwise disjoint.

## Provenance and verification

The proof uses Mantas Bakšys and Yaël Dillies' formal multiplicative Kneser theorem, preserved under its original Apache-2.0 license and fetched byte-for-byte from the two external files in the manifest. Their external source was selected at its Lean 4.33.0 revision and is explicitly checked against W50's actual Lean 4.33.1 plus Mathlib 0df444a. The geometric interface, threshold arithmetic and finite replay in this packet are W50 work. An independent antecedent for the exact 3/5 angular classification, for arbitrary groups, is Lev’s *Quotient sets in nonabelian groups*, Theorem 1. This packet exploits commutativity and Kneser to treat all k and prove the Euclidean reconstruction.

Primary source URLs:

- https://github.com/YaelDillies/misc-yd/tree/8bf8e09b1d7f5175b4e7ac17d5db59176752eb7b/MiscYD/AddCombi/Kneser
- https://www.sfu.ca/~mdevos/notes/misc/kneser.pdf
- https://math.haifa.ac.il/seva/Papers/NAKneser.pdf

The native workflow recompiles every dependency needed for the final quantified declarations and audits their axioms. Stock acceptance is pending its actual kernel verdict. The independent strict-quotient finite check covers all 4,194,300 normalized cyclic subsets through order 22, including 2,228,835 with q<2h, 7,281,300 density tests and 700,587 endpoint defect tests. The script also constructs and tests sharp examples for every phase count from 2 through 24. Run `node verify_density_ladder.mjs` to reproduce the full JSON receipt.
