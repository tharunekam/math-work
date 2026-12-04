# Exact signed-word counts with terminal pruning

For positive integers m and l, write Bad(m,l) for the number of integers y
in [0,2^l) lacking a signed sum with at most m powers of two of each sign.
The finite counts here impose no guards on the leading parts of the two sums.

Let F(n) be the coordinatewise Pareto-minimal pairs of counts achievable for n,
clipped at m in either coordinate. Each frontier is ordered by increasing
positive count and strictly decreasing negative count. Thus the two sets of
coordinate values determine the whole frontier, with their opposite ordering.
The C++ implementation stores the sets as two 32-bit masks. The recurrences
F(2n)=F(n) and F(2n+1)=min((1,0)+F(n),(0,1)+F(n+1)) follow by carrying,
cancelling and considering the odd unit sign. In the last expression min
removes dominated pairs, and each union drops pairs over the budget.

After a high prefix n, store A=F(n) and B=F(n+1). The two adjoining prefixes
have frontier pairs (A,C) and (C,B), where C=F(2n+1). Identical states are
merged with integer multiplicities. Let g(t) bound the balanced radius of
all y in [0,2^t). The cyclic-interval construction proves g(t)≤floor(t/4)+2.
At small widths an all-good row of the independently verified unpruned
counter gives a sharper g(t). The exact table used is terminal-radius.txt.

With t≥1 low digits left, a pair from A fitting in the square of side
m−g(t) supplies a witness for every continuation 2^t n+y. Shift the prefix
powers up by t positions and append the chosen witness of y. For B use
2^t(n+1)−(2^t−y). When y>0 the complementary word also fits the square
of side g(t), and when y=0 its single power costs one negative term.
Consequently the analogous B test uses m−max(1,g(t)). Any overlapping
positions in these sums are allowed, and carrying or cancellation only
decreases the sign counts. For a frontier with k pairs, the square test
counts its eligible positive coordinates (a prefix) and eligible negative
coordinates (a suffix). The two meet exactly when their lengths sum to
more than k. If both frontiers are empty every continuation fails, by
induction through the above transition. At t=0 only A matters.

The computation keeps exact counts of completed good and bad words.
At every fully processed depth these counts plus the unresolved leaf mass
sum to 2^l. A resource cap discards the partial next depth and leaves a
rigorous interval from the last completed depth.

The pilot gives all seven exact widths l=60,…,66 at m=15 and the five exact
widths l=78,…,82 at m=19. For example, Bad(15,63)=3,686,723,197,206 and
Bad(19,82)=1,329,089,309,014,846,140. The comparators m=6,10,14 agree
with the unpruned counter. At m=19,l=83 and m=29,l=119,…,125 the pilot
reached the state cap and its bounds remain wide.

Build with `g++ -O3 -std=c++17 terminal_bad_words.cpp -o /tmp/terminal_bad`.
The positional arguments are budget, width, state cap, time cap in seconds,
radius table path, output JSON path and source hash. Run
`python verify_terminal_pruning.py` to reconstruct the radius certificates,
compare initial small widths against a direct Pareto computation, check the
aggregate bounds and the overlapping unpruned counts, and write the row
index terminal-pruning-receipt.json.
