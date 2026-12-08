# Rank four: root-selective stars break the zero balanced gain

Independent W67 lower strand, generation seven. This extends cyclic-heavy-root-star-edit.md to rank four and is a constructive bound, not a literature-best claim, Lean verdict, or exact root value.

Let q=k-1>=4 and use q cyclic fibres. The old missing 4-sets are precisely those with a start j whose first one, two and three colours contain at least two, three and four vertices respectively. Select ANY set J of roots. At each j in J insert the pattern (3 in j, 1 in j+1) and delete the pattern (3 in j, 1 in j+3). These are disjoint patterns, with unique heavy root. The former is old missing and the latter old present.

## Clique obstruction, valid simultaneously at arbitrary roots

For any (q+1)-set T take the last minimum cut of the walk with increments c_i-1 (sum +1). Every nonempty prefix from the cut j has strictly positive sum. Take the first four vertices E in cyclic colour order. They lie in the first three colours and E is old missing. If E is not inserted, it survives missing. Otherwise its unique heavy root is j in J and E=S union {x}, with three vertices S of colour j and x of j+1. If there is any extra vertex y in the first three colours, then when y has colour j use the four monochromatic vertices; otherwise replace one vertex in S by y. This new 4-set has two vertices in j, at least three in the first two colours, and four in the first three. It is old missing, has no multiplicity three, and therefore survives. If there is no extra vertex in the first three colours, the prefix of four colours contains at least five vertices, so a vertex y in j+3 exists. S union {y} is the explicitly deleted edge. Hence the edited graph is K_k^4-free even with simultaneous selected roots and zero-size fibres.

## Exact weighted formula

For nonnegative masses x of sum q the unedited missing ordered-word polynomial is

P(x) = sum_j [x_j^4 + 4 x_j^3(x_(j+1)+x_(j+2)) + 6 x_j^2 x_(j+1)^2 + 12 x_j^2 x_(j+1)x_(j+2)].

The five summands are precisely the admissible canonical occupancy patterns (4,0,0), (3,1,0), (3,0,1), (2,2,0), (2,1,1), with multinomial factors. The positive start is unique (the earlier prefix of a second start would exhaust too many vertices for the first start), so there is no overcounting. Each selected root reduces the missing polynomial by 4 x_j^3(x_(j+1)-x_(j+3)). Choose roots with positive difference; this never worsens the original weighted family. The normalized limiting missing density is the edited polynomial divided by q^4, by ordinary binomial asymptotics for physical fibres of sizes proportional to x.

## Strict explicit improvement for every k>4

Take x_1=1+e, x_3=1-e, other x_i=1, and J={0}. The total is q and the selected-root gain is 8e. Expanding the displayed polynomial gives

P(x)-27q = 36e^2-6e^4 for q=4,
P(x)-27q = 72e^2-24e^3-2e^4 for q>=5.

For a direct expansion note that the only affected windows start at either changed coordinate or one of its two predecessors. For q>=5 just one window includes both changed coordinates (start 1); for q=4 there are two (starts 1 and 3). Individual one-coordinate changes sum to 72e^2+2e^4, and the cross correction for a window with endpoint masses (1+e,1-e) and middle mass 1 is -36e^2-24e^3-4e^4 for that window? More directly, for the displayed polynomial the cross correction is -24e^3-4e^4 with no quadratic term after accounting for the mixed term; see exact expansion below.

To avoid relying on any informal expansion, the single-coordinate contributions for +e and -e sum to 108e^2+2e^4 (the x^4 terms contribute 12e^2+2e^4, 4x^3-neighbour terms 48e^2, 6x^2-neighbour terms 24e^2, and 12x^2-product terms 24e^2). For a window with changed endpoints a=1+e and c=1-e, the cross correction from 4a^3 c and 12a^2 b c is -36e^2-24e^3-4e^4. For q=4 the reversed window contributes -36e^2+24e^3-4e^4. This gives both formulas.

At e=1/16 this yields

d(k,4) >= 1 - 27/q^3 + C_q/q^4,
C_4=11779/32768 and C_q=7361/32768 for q>=5.

Both are strictly positive. Together with the previous balanced heavy-root construction for r>=5, this supplies a strict constructive improvement over the classical cyclic bound at every k>r>=4 (not at rank three).

## Stronger period-three family

If 3 divides q (q>=6), use masses (9/8,15/8,0) repeated. Every three-window sums to 3; the period-three identity of cyclic-mass-hessian.md gives P=27q exactly (also by direct substitution into the five terms). Select the roots with mass 9/8. Each gain equals 4(9/8)^3(6/8); there are q/3 roots. Thus

d(k,4) >= 1 - (27-729/512)/q^3 = 1 - 13095/(512 q^3).

Zero masses mean empty fibres; the proof works without any positivity hypothesis on individual fibre sizes. The rational profile is explicit, not an optimality claim.

The independent replay exhausts all k-occupancies for q=4..9 with four masks, and counts all ordered rank-four words with integer masses for q=4..16, three perturbation denominators, and four period-three examples. It is computational corroboration of the general proof, not a kernel audit. Root IN_PROGRESS.
