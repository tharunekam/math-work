# Half-order profiles for A292570.R1.H1

## What a template certifies

Let b(a) be the partner digit chosen for input digit a, and let i(a) be its required incoming carry. Ordinary addition determines the outgoing carry o(a) and written digit z(a) by a + b(a) + i(a) = 10o(a) + z(a). To validate a packed template, check that b takes the ten distinct values 0 through 9. Compute f = sum o − sum i as a signed integer and require f to be 0 or 1. Check that the set of z values, together with a leading 1 if f is 1, contains every decimal digit. The leading input digit and its b value must be nonzero. When f is zero, the output digit in the highest input column must also be nonzero. When f is one, the final carry supplies the leading digit and this last restriction can be dropped.

A permutation is admitted if the carry starts at zero and the output of each digit is the required input of the next one. Induction on place value proves that its number and substituted partner add to the specified columns with the final carry. Checking actual template digits suffices. The decoder for packed Lehmer ranks does not have to be proved surjective, because soundness uses only templates actually supplied. The enumeration of input permutations must, by contrast, be complete.

## The five-digit reduction

Fix the set A of five low input digits, and sort each of A and its complement to give the two halves local labels 0 through 4. For a given template, every compatible low order has the same middle carry

    c = number of outgoing ones on A − number of incoming ones on A.

This follows by telescoping adjacent carries, independently of order. Reject a difference outside 0 or 1; a truncated natural subtraction is insufficient. Define a profile by the two five-bit masks of incoming and outgoing carries on the local labels. The 120-bit value H(profile) marks the orders that form a valid path when starting at zero. No final-carry index is needed: on every admitted order its value follows from the difference of the two counts. To start at one, complement both five-bit masks and use the same zero-start table. Complementing changes all carry labels from 0 to 1 and conversely and therefore preserves path compatibility.

Write P = H(low profile). Compute Q by intersecting the high order mask for start c with the mask of orders whose last local digit meets the template's leading conditions. The latter table has only 32 entries, one for each allowed subset of the five local labels. The template certifies the product of P and Q: prepend an admitted low order to an admitted high order. They agree on the middle carry and on the template identity. This identity must be preserved when a Q bit is used, even if Q values from multiple matching templates have been ORed together.

## The smaller coverage check

For this split, form U[p] by OR-ing the Q masks of all accepted templates with low profile p. A set bit in U[p] provides a template with profile p accepting the corresponding high order. The proof requires this witness implication, so an implementation may drop templates but cannot introduce unsupported bits. For each low order, OR the U[p] values for its compatible profiles. All legal high orders must occur in that union. The high domain itself only excludes zero as the leading input digit. The template's separate high filter enforces nonzero leading partner and, when necessary, nonzero leading result digit.

Exactly 32 profiles admit any fixed low order. Assign an arbitrary bit to each of the five outgoing edges, then determine each incoming bit from the previous outgoing bit starting at zero. Conversely, each admitting profile has a unique five-bit outgoing word. Thus the row check takes at most 120 × 32 fixed-width ORs per split, or 967680 ORs across all 252 splits, after populating the buckets. It has no wide bit-spreading or rectangle-multiplication proof obligation. One can derive the 3840 profile indices algorithmically from the order and outgoing mask.

Direct enumeration of the fixed 1024 profiles, without enumerating any ten-digit input, found 431 nonempty low masks, all distinct. The total popcount is 3840. The zero-start table in comma-separated decimal literals takes about 14 kB (13967 bytes counting separators). The complement observation also eliminates a separate one-start table. A list with one expanded 15000-bit decimal literal per nonzero profile, on the other hand, takes 1549742 bytes and exceeds the source cap.

## Optional packed rectangles

With 128 bits per row, write spread(P) = sum of 2^(128j) over set bits j of P. Since Q is less than 2^120, multiplying spread(P) by Q places a copy of Q in each selected 128-bit row with no cross-row carries. The product has test bit (128j+k) precisely when P has bit j and Q has bit k, for 0 ≤ j,k < 120. Equivalently, its j-th base-2^128 digit is either Q or 0. Induction on the base expansion proves this without invoking a general multiplication-bit formula.

Seven stages compute spread. For g = 64, 32, 16, 8, 4, 2, 1 in that order set

    mask_g = (2^g - 1) × sum of 2^(128gk) for 0 ≤ k < 128/g
    x := (x OR (x shifted left by 127g)) AND mask_g.

Before the g stage, input bit j is at 128 × (j − (j mod 2g)) + (j mod 2g). In each old 2g-bit group, keep the first g bits fixed and move the second g bits by 127g. The destination mask retains exactly the two wanted ranges and removes the unshifted second half and shifted first half. They cannot spill into the next old group, whose base is 256g bits away. After the stage, bit j is at 128 × (j − (j mod g)) + (j mod g). At g = 1 this is 128j. This proves the spread identity for every input below 2^120 (in fact for inputs below 2^128). The seven masks can be computed by the displayed formula; binary bit patterns need not be written as decimal literals.

The direct rectangle OR may be grouped by low profile, giving at most 431 wide products each split and 108612 across all splits; the spread depends only on H(p), not on the individual template. Grouped spreading and the 32-profile row check gave byte-equivalent bit rows for every one of twelve sampled splits from the earlier pilot. For those splits, 1846 nonempty template rectangles collapsed to 1085 profile buckets; both implementations covered exactly 100400 of the 155520 represented inputs. No full-cover search was run.

## Implementation and remaining costs

The packed template is 1024 times the rank of the partner permutation plus the ten-bit input-carry mask. It fits in 32 bits. Even if all codes use ten decimal digits, 3750 to 10000 templates cost at most 41251 to 110001 ASCII bytes in a comma-separated list including brackets. The 524288-byte bound admits this witness representation, a half-mask table and generic proof code. It does not guarantee that those template counts cover every input. Tables of all per-template per-split half masks or expanded spread literals should be recomputed or avoided.

For 3750 to 10000 templates, filling U[p] requires 945000 to 2520000 template/split visits before pruning. The kernel of pinned Lean 4.33.1 implements numeral reduction for Nat multiplication, bitwise AND and OR and both shifts (src/kernel/type_checker.cpp, reduce_nat). Accordingly, arithmetic on closed literal masks can be checked by the kernel without native_decide. This does not ensure the complexity of a list or array lookup under kernel reduction; use a ten-level balanced dictionary or group-by-profile passes and benchmark the concrete implementation. Avoid a linear 1024-element scan on each lookup. The final 252-way check should be staged so one small certificate is kernel-replayed at a time. The longest pole could be template projection and bucket updates rather than matrix arithmetic.

The minimal proof interfaces are decimal add-with-carry and reconstruction; enumeration of every ordered pair of five-digit permutations; the subset carry identity; bit-mask soundness for validated half profiles; bucket union recovers an actual compatible template; and the 32 profiles per order give the complete set of carry annotations. Nat.testBit_or, Nat.testBit_and and Nat.eq_of_testBit_eq support the row-only version. The optional packed version additionally uses Nat.testBit_shiftLeft, Nat.testBit_div_two_pow and Nat.testBit_mod_two_pow or elementary base-2^128 digit arithmetic.

The structure is correct and its witness encoding appears feasible. Complete coverage, the actual number of templates, and a kernel-timed closed split remain unverified. No Lean process or full input search was used in this analysis.
