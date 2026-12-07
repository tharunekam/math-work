# Exact signed-score cloning

The source `FleetHelpers/WordCloning.lean` proves six identities and inequalities
for the position-subword score defined in `WordSampling.lean`. The score function
takes values in the integers. The word may contain repeated letters.

For a word `[a,b] ++ w`, write its triple score as `S`, the two vertex degrees as
`r_a` and `r_b`, the pair degree as `q_ab`, and the repeated-pair score on `w` as
`q_bb`. Assuming the triple score is invariant when its first two letters are
swapped, replacing the first position by a copy of the second gives

\[
S' = S-r_a+r_b-q_{ab}+q_{bb}.
\]

If the original score is maximal under this replacement, then

\[
q_{bb}\le q_{ab}+r_a-r_b.
\]

The addition identity for `[a] ++ w` gives

\[
S([a,a]\mathbin{++}w)=S([a]\mathbin{++}w)+r_a+q_{aa}.
\]

For the signed-score-161 order-thirteen case, the degree representation
`r_a = 37+s_a` and the order-fourteen upper bound `204` imply
`q_aa ≤ 6-s_a`. Replacement maximality gives
`q_bb ≤ q_ab+s_a-s_b`.

The final arithmetic lemma converts the replacement inequality into the
directed-degree constraint used by the exact native row-domain search. For an
ordered pair `i,j`, let `d_j` and `e_j` denote outgoing and incoming degrees,
`f_ij` the fork count, `h_ij` the hole count, and `a_ij,a_ji` the two directed arc
indicators. The supplied count identities are

\[
g_j=2d_j+e_j-(n-1),\qquad
\gamma_{ji}=a_{ij}+2a_{ji}-1,\qquad
q_{ij}=n-2-f_{ij}-2h_{ij}.
\]

The conclusion is

\[
2d_j+e_j+f_{ij}-a_{ij}-2a_{ji}
\le 2n-4-2h_{ij}+s_i-s_j.
\]

The formal statements explicitly carry the score, symmetry, maximality and
count premises used by each implication. The native template census and its
finite upper bounds still require complete integration with the Lean template
definitions. The original `Erdos712.erdos_712` theorem remains open.
