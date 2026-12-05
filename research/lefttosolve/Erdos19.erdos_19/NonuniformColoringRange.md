# A coloring range for linear families of bounded, variable rank

Let `K` be a finite family of distinct subsets of an `n`-element ground set. Distinct members meet in at most one point. A proper coloring gives intersecting members different colors. Write `m = |K|` and assume `3 ≤ r ≤ |A| ≤ R` for every member `A`.

**Claim.** The family has a proper coloring with `n` colors whenever

    m + 2 floor((n−1)/(r−1)) + 3R² + 1 ≤ 3n.

An exact, less restrictive sufficient condition, when `n>R²`, is

    m + max_{r≤t≤R} [2 floor((n−1)/(t−1)) + 3t² + 1] ≤ 3n.

The first assertion needs no separate `n>R²` hypothesis. If `m≤n`, color the members injectively. Otherwise its displayed inequality implies `3R²+1<2n`, hence `n>R²`. With that ambient inequality fixed, the second assertion implies the first: each term in the maximum is bounded by the first assertion's budget. Here and below sufficient conditions are inequalities in ordinary integers.

## Extension at a smallest member

Take a minimal subfamily with no proper `n`-coloring. The cardinal upper bound persists on restriction. Delete a smallest member `x` of cardinality `t`, and fix a proper coloring of the remainder. All remaining members have size at least `t`; no upper size bound on them is used in this extension step. An unused color could receive `x`, so every color has at least one member. For a member `B≠x`, call it a *blocker* if it meets `x`. Let `T` be the blocker family. In each color there must be a blocker, or that color could receive `x`; hence `|T|≥n`.

Let `S` be the members that are the unique blocker in their color. Each singly blocked color contributes one member to `T`, and each other color contributes at least two. Thus `|S|≥2n−|T|`. For each `y∈S`, all colors must meet `y` in the original deletion coloring. Indeed `y` itself blocks its own color. If a different color were disjoint from `y`, move `y` there and put `x` in its former color.

**At least two small mobile blockers are disjoint.** For a point `v∈x`, every blocker through `v` has its other points outside `x`. These sets of other points are disjoint for blockers through the same `v`. Every blocker meets `x` at exactly one point. Summing the pencil capacities over the `t` points therefore gives

    sum_{B∈T} (|B|−1) ≤ t(n−t).

Let `S₀ = {B∈S : |B|≤t+1}`. Each excluded member of `S` consumes at least two units beyond the baseline of `t−1` outside points per blocker. Consequently

    2(|S|−|S₀|) ≤ t(n−t) − (t−1)|T|,
    2|S₀| ≥ 4n − t(n−t) + (t−3)|T| ≥ n+t².

For the last inequality use `|T|≥n` and `t≥3`.

Put `d=floor((n−1)/(t−1))`. Any pencil in the whole family has at most `d` members. Suppose all members of `S₀` meet each other. They all meet `x` as well. If `S₀∪{x}` shares a point, then `|S₀|≤d−1`. Otherwise, for each `v∈x` there is a member `D∈S₀` missing `v`. All lines of `S₀∪{x}` through `v` meet `D` in distinct points: two lines with the same intersection on `D` would share that point and `v`. At most `t+1` lines of the pencil belong to this family, including `x`. Summing over `v∈x` gives `|S₀|≤t²`. Both cases contradict `2|S₀|≥n+t²`, since `n>t²` and `d≤(n−1)/2`. Choose disjoint `y,z∈S₀`. They have different colors because each is the unique blocker of its own color.

## Counting singleton and pair colors together

Under the counterexample assumption every color meets each of `x,y,z`. A singleton color therefore contributes its sole member to each of the three families of lines meeting a fixed pair of `x,y,z`. In a two-member color, at least one member meets at least two of the three designated lines. Members of different color classes are distinct. If there are `p₁` singleton colors and `p₂` pair colors, they consume at least `3p₁+p₂` entries of the three pair counts *with multiplicity*.

For `x,y`, members through their intersection point number at most `d`. Any remaining line meeting both determines a point of `x` and a point of `y`, each outside the intersection. The two points are distinct, so by linearity they specify at most one line. There are at most `(t−1)t` such lines since `|y|≤t+1`. The same bound holds for `x,z`. For disjoint `y,z`, the ordered pair of hit points bounds the number of lines meeting both by `(t+1)²`. Thus

    3p₁+p₂ ≤ 2[d+t(t−1)] + (t+1)² = 2d+3t²+1.

If the deletion subfamily came from a family of size `m′≤m`, it contains `m′−1` colored members. Counting every color of size at least three with weight three gives

    m′−1 ≥ p₁+2p₂+3(n−p₁−p₂) = 3n−2p₁−p₂.

Combining the last two inequalities yields `3n+1 ≤ m′+2d+3t²+1`, contrary to the upper bound. This proves the coloring assertion. The proof also gives a necessary inequality for a minimal noncolorable family of actual minimum rank `t≥3` and `n>t²`, without any global maximum rank, namely `m+2d+3t²+1>3n`.

## Numerical check

For `n=1000, r=5, R=8`, `d_r=249` and the simpler budget is `2·249+3·64+1=691`. It gives `m≤2309`. The four rank-specific budgets for `t=5,6,7,8` are respectively `574,507,480,477`. The exact maximum therefore gives `m≤2426`; in particular `m=2400` passes since `2400+574=2974≤3000`. Here `n>R²` holds. These values test the sufficient inequalities and do not assert existence of a family at their endpoint.

This is an ordinary mathematical proof. A formalization needs the weighted outside-point sum, the small-blocker pencil argument, and the singleton/pair charge with multiplicity. The conditions give a bounded nonuniform subcase of the registered H2 reduction. Its hypotheses alone place no such upper bound on the rank.
