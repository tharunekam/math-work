# Exact sharp examples with up to six dyadic levels

For any fixed L between 1 and 6, the leading coefficient (L+3)/2 in the lower bound for an essential L-level class is attained. The K₂,₂ argument in essential-terminal-four-cross-edges.md makes the lower bound apply to every configuration. This example extends the smaller four-level family in essential-terminal-four-level-sharpness.md.

Take P=(0,√2967488). For t=1,4,16,64,256,1024 take Q_t=(3q_t,t√1847), with q_t=73,1004,2232,4504,8488,11304 in that order. The six exact integer identities are

    9q_t²+2967488+1847t²=3017296t.

Consequently every |P−Q_t|² is t times the same positive number x=3017296−2√5480950336. The radicand lies strictly between 74033² and 74034², so x is irrational. All other squared lengths are integers when the axis sites are (3j,0) for −s≤j≤s. In fact squared centre–axis lengths are 2967488+9j² and all other frozen lengths are of the form 9(j−k)²+1847(t−u)² for integers. The differing vertical coordinates and the irrational centre-to-leaf lengths ensure all the designated sites are distinct.

Choose exactly L of the six leaves. The m=2s+1 axis sites contribute m−1 positive axis labels. Each of the L+1 off-axis sites has integer horizontal coordinate in units of three, so its distances to the axis depend only on |j−q| for one fixed integer q. Hence each contributes at most s+|q|+1=m/2+O(1) labels. The fixed number of pairs among the off-axis sites contributes O_L(1). With n=m+L+1 this gives R≤D≤((L+3)/2)n+O_L(1). Together with the lower estimate, the ratio R/n tends to (L+3)/2 for each fixed L in the indicated range.

The integer search used the recurrence for evaluations of an arbitrary quadratic polynomial at t=4^j. If b_j=q_j² then b_(j+3)=21 b_(j+2)−84 b_(j+1)+64 b_j. Testing the three initial squares, requiring each further value to be a square, and retaining negative leading and constant coefficients with nonsquare product gives the displayed witness. Its mathematical verification needs only the six displayed finite identities, independently replayed in checks/six-level-star-values.json. The physical Lean source is incidence/SixLevelStar.lean and its kernel status is tracked separately.

The open_frontier worker independently found a particularly small five-level instance. With centre (0,√199), leaves (q_t,t√5), q_t=44,91,181,341,469, and integer axis sites, the equality q_t²+199+5t²=2140t holds for t=1,4,16,64,256. This yields the five-level construction with marked unit 2140−2√995.
