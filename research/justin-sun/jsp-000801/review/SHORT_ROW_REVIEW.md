# The two-short-relation condition

Let D be five dissociated odd integers contained in an odd set O with at least
18 elements and no dissociated six-subset. Every element of O is an odd-support
ternary combination of D. There are at least 13 exterior elements.

Let R be the rational span of all coefficient rows in [-3,3]^5 annihilating D.
If R is zero, exterior representatives with the same support cannot coexist.
For two different sign patterns, omit one common basis coordinate and test the
four remaining basis elements together with the two exterior values. A formal
relation cancelling the omitted coordinate leaves an inconsistent common sign
with coefficient two elsewhere, which cannot be cancelled by one basis column.
Every resulting coefficient is at most three. There are only ten triple
supports and one full support, giving at most 11 exterior values.

If R has dimension one, normalize its primitive generator by signed coordinate
permutations to a sorted vector in {0,1,2,3}^5. Its sum is even because the
original basis is odd. A ternary generator would contradict dissociation.
There are 18 remaining patterns whose quotient unit vectors are dissociated.

Projecting v to (r_5 v_i - r_i v_5) for i=1..4 represents the rational quotient
exactly. Each of the supplied color certificates covers every exterior odd
ternary class in this quotient. A pair with the same color has an explicitly
tested dissociated six-set consisting of the pair and four unit vectors.
Every coefficient of a relation on such a six-set lies in [-3,3], so no
specialization to the actual D can add a relation outside R. At most one member
of O can lie in each color class. The certificates use at most 12 colors, less
than the required 13 exterior elements. Therefore dim R >= 2.

The supplied strategy engine also computed sharper maximum-clique values.
This independent review needs only the proper-coloring upper certificates.
`verify_colors.py` reconstructs every quotient class and directly enumerates
all subset sums for each same-color pair until it finds an incompatible
four-unit complement. It does not trust graph edges or maximum-clique output.
`color-check.json` records the actual check and hashes.

This is a supporting necessary condition for a finite counterexample, not a
proof of the original logarithmic bound. It has not been formalized in Lean.
