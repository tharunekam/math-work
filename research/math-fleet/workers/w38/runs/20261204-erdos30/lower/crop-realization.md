# Exact realization of a consecutive crop by nonadjacent punctures

**Status:** ordinary finite theorem, not Lean verified. The accompanying exact program checks the stated q=16 examples and all unit dilations. This does not prove an affine-uniform asymptotic obstruction or settle Erdos 30.

## 1. Conventions

Let

    a_0 < a_1 < ... < a_(n-1)

be an integer Sidon set D. Let r>=0 with 2*r<=n-1, and set k=n-r. A source deletion removes exactly r pairwise nonadjacent indices from {1,...,n-2}. Thus both endpoints are retained, and successive retained old indices differ by one or two.

Write the retained indices as i_0<...<i_(k-1). A puncture compression produces increasing new marks b_0,...,b_(k-1) with these rules:

* If i_(j+1)=i_j+1, the gap is unchanged: b_(j+1)-b_j=a_(i_(j+1))-a_(i_j).
* If i_(j+1)=i_j+2, one deleted mark is between the endpoints, and its merged gap may shrink to any positive integer at most its old length.

Translation of all output marks is immaterial. Fix a consecutive target crop

    C_p = {a_p,a_(p+1),...,a_(p+k-1)},  0<=p<=r.

Put t=r-p and c=n-1-2*t. The question is whether some admissible source deletion and compression produces an integer translate of C_p.

For a cyclic Singer parent, first choose an untouched outer gap and rotate it to the boundary. The a_i are the representatives after that rotation. A target cyclic crop of k consecutive marks can be represented this way by exactly r+1 possible outer-gap positions in its complementary arc. These correspond to p=0,...,r.

## 2. Forced deletion theorem

**Theorem.** If a puncture compression realizes a translate of C_p, its deleted original indices are exactly

    {1,3,...,2*p-1} union {n-2,n-4,...,n-2*t}.

The lists are empty when the corresponding parameter is zero. In particular there are no additional deletions in the central interval. The retained source indices are

    0,2,...,2*p-2;
    2*p,2*p+1,...,c;
    c+2,c+4,...,n-1.

The central interval is nonempty because c-2*p+1=n-2*r>=1.

### Proof

Translate the output so b_j=a_(p+j). Put d_j=p+j-i_j, an integer index displacement. Since i_0=0 and i_(k-1)=n-1,

    d_0=p,   d_(k-1)=p-r=-t.

Every source index step is one or two, so every displacement step d_(j+1)-d_j is zero or minus one.

If the source step is one, its gap is unchanged. Consequently

    a_(p+j+1)-a_(p+j) = a_(i_j+1)-a_(i_j).

These are equal positive ordered differences in the integer Sidon set D. Their ordered index pairs must coincide, so i_j=p+j and d_j=0. Therefore a zero displacement step is possible only at displacement zero.

Starting from p, the displacement must decrease by one at every step until it reaches zero; it then may stay zero; once it becomes negative, it again must decrease by one at every step. It ends at -t. Thus its positive part has exactly p entries and its negative part exactly t entries. Substituting i_j=p+j-d_j gives precisely the retained-index pattern displayed above. Its complementary deletion pattern is forced. This argument includes p=0, t=0, and the one-mark central interval.

## 3. Necessary and sufficient gap inequalities

Write g_j=a_(j+1)-a_j for j=0,...,n-2. The forced pattern realizes C_p if and only if both lists of inequalities hold:

    g_(p+j) < g_(2*j)+g_(2*j+1)           for j=0,...,p-1,

    g_(c+j-1) < g_(c+2*j-2)+g_(c+2*j-1) for j=1,...,t.

Empty index ranges impose no condition. The last left inequality and first right inequality are automatic when present, because their right side is their left side plus another positive gap.

### Proof

The fixed central source indices and target indices coincide, so all its gaps are unchanged. On the left, the source pair (2*j,2*j+2) maps to the target pair (p+j,p+j+1). On the right, the source pair (c+2*j-2,c+2*j) maps to the target pair (c+j-1,c+j). These are exactly the merged-gap replacements in the displayed inequalities. Positivity is automatic for the target differences.

The replacement rule initially asks for a non-strict inequality. Equality is impossible here: a source pair spanning two original index steps and a target pair spanning one step are different ordered pairs in a Sidon set, so they cannot determine the same positive difference. Hence the inequalities are strict. Conversely, when they hold, perform the forced deletions and use these target gaps as replacements. Every unchanged gap and every allowed merged gap has the required length, and the output is a translate of C_p. It is Sidon because C_p is a subset of D.

This provides an exact decision procedure with r inequalities for a fixed outer cut; it is not a heuristic sufficient condition.

## 4. A genuine Singer crop obstruction at q=16

Take v=273 and the normalized cyclic perfect difference set

    D = {0,12,19,20,43,54,57,59,72,105,127,133,137,154,163,204,229}.

Its cyclic gaps are

    (12,7,1,23,11,3,2,13,33,22,6,4,17,9,41,25,44).

This is the unit-29 dilation, followed by normalization, of the trace-zero Singer set generated in GF(2^12) by the primitive binary polynomial encoded by 4179. The exact program independently checks that all 272 nonzero ordered differences occur once modulo 273.

Set r=7 and k=10. The best cyclic ten-mark crop of this parent has span 105. None of its outer-cut positions satisfies the necessary and sufficient inequalities. The best cyclic ten-mark crop that can be realized by these nonadjacent punctures has span 109.

The program verifies this in two ways. First it evaluates the closed-form inequalities for all 17 target crop starts and all eight complementary outer cuts. Second, for every one of the 17 normalized outer cuts, it enumerates all 36 nonadjacent seven-deletion subsets of the 15 interior positions, and all eight target crop positions. These 4,896 independent source/target checks recover exactly the same permitted cases and the same minimum 109. The detailed rejected minimum-crop splits and the successful 109 witness are recorded in the JSON output.

Thus the nonadjacent realization constraints can be strictly stronger than unrestricted cropping for a fixed Singer parent, even after allowing every outer cut.

## 5. Full affine comparison and its limitation

For q=16 there are 144 units modulo 273. All their cyclic crop starts and all complementary outer cuts were evaluated. The global minimum spans are:

| r | k | Unrestricted crop | Realizable consecutive crop | Minimum realizable circumference |
|---:|---:|---:|---:|---:|
| 1 | 16 | 181 | 181 | 201 |
| 2 | 15 | 163 | 163 | 181 |
| 3 | 14 | 143 | 143 | 148 |
| 4 | 13 | 128 | 128 | 133 |
| 5 | 12 | 121 | 121 | 125 |
| 6 | 11 | 98 | 98 | 104 |
| 7 | 10 | 89 | 89 | 97 |
| 8 | 9 | 71 | 71 | 80 |

Translations rotate the cyclic list, so the enumerated crop starts and cut positions cover them without a separate loop over all residues. Distinct unit multipliers can give the same parent; all 144 units are nevertheless checked.

For r=7, 24 of those 144 multiplier choices have a strict fixed-parent crop obstruction. For r=8 there are also 24. Across all units, however, an alternative parent attains the unrestricted minimum in every row. This experiment therefore does not show a gap after optimizing over all affine Singer copies.

These minima concern outputs that are consecutive crops of the parent. They do not bound every possible legal compression, every nonconsecutive parent subset, or the original uniform repair functional.

## 6. Reproduction and next mathematical requirement

Run `python erdos30-lower/verify_crop_realization.py`. It uses exact integer arithmetic and the previously archived exact field construction. Its captured stdout and command/source-hash receipt are `crop-realization-output.json` and `crop-realization-receipt.json`.

The reviewed sparse-puncture rigidity theorem reduces outputs to subsets of an affine Singer copy. The theorem here adds an exact constraint when that subset is a consecutive crop. To exclude the proposed uniform repair bound, one still needs a uniform argument for growing r and all affine copies, including possible nonconsecutive target subsets. Fixed-window asymptotics and this finite counterexample do not provide that argument.
