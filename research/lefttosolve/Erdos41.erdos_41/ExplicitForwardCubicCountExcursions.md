# Explicit future excursions in the normalized counting function of every true B₃ row

For a finite or infinite ordinary B₃ set A of positive integers put R_A(x)=A(x)/x^{1/3}. For every integer T≥1 and every real K>0, all but at most 192000/K³ of the scales P=4,16,64,... have the following property:

    At least P/16 distinct integers n∈[P,3P] satisfy |R_A(nT)−K|> K/(100P).

The tested level can even vary with P: for fixed c>0, at most 192000/c³ scales can have *some* K_P≥c for which the stated positive fraction of excursions fails. This uses ordinary integer site counts at the listed future cutoffs only.

Consequently if R_A(T)≥c, set J=1+floor(192000/c³). Some integer n between 4 and 3·4^J satisfies

    |R_A(nT)−R_A(T)| > c/(100·4^J).

This is a uniform forward window, at every dense cutoff including finite rows, with explicit constants independent of the row. If L=limsup_{x→∞}R_A(x)>0 and l=liminf_{x→∞}R_A(x), then

    L−l ≥ L/(100·4^{1+floor(192000/L³)}).

Martin Helm already proved the qualitative impossibility of A(x)∼K x^{1/3} with K>0 in *On the Distribution of B₃-Sequences*, J. Number Theory 58 (1996), 124–129, DOI 10.1006/jnth.1996.0069. The argument here supplies the finite forward statement, a fraction of individual checkpoints, and an explicit gap. The constants are not optimized.

## Cell comparisons and limited packing

Use the disjoint integer cells (iT,(i+1)T], i≥1, and let n_i be their sizes. At scale P choose i∈[P,5P/4), j∈[3P/2,7P/4), and k=i+j−1. Every site triple (a,b,e) in those three respective cells has e larger than both positive inputs and 0<a+b−e<3T+1. In fact the integer output lies in [2,3T−1]. Distinct combinations of (P,i,j) have disjoint triples, since the i-ranges of different P do not meet. There are at most two ordered proper signed representations per output by ordinary B₃, so their common total budget is ≤6T.

Call a cell with index in one of the three ranges heavy at scale P if

    n_i ≥ (K_P/10) T^{1/3}P^{−2/3}.

Here K_P is any positive comparison level. If at least half of the P²/16 possible (i,j) products use three heavy cells, their contribution is at least K_P³ T/32000. The common budget therefore permits at most 192000/c³ such scales where K_P≥c. Since the budget is disjoint across scales, this applies to any independent choices K_P and hence excludes the existence of a successful choice on more scales.

At every other scale more than P²/32 products include a light cell. Each cell occurs in at most P/4 products: the three role ranges are disjoint and prescribing k leaves at most P/4 possibilities for i. Thus more than P/8 distinct cells are light. If both endpoints t=iT,(i+1)T of one such cell obeyed |R_A(t)−K_P|≤K_P/(100P), its size would satisfy

    n_i ≥ K_P T^{1/3}[(i+1)^{1/3}−i^{1/3}]
            − (K_P/(100P)) T^{1/3}[(i+1)^{1/3}+i^{1/3}]
        ≥ K_P T^{1/3}P^{−2/3}[1/(3·3^{2/3})−2·3^{1/3}/100]
        > (K_P/10) T^{1/3}P^{−2/3}.

Indeed i≥P and i+1≤3P. This contradicts the light-cell bound. Every light cell has an excursion at an endpoint; each endpoint belongs to at most two such cells. This produces the asserted checkpoint count. It also proves the forward statement by taking K_P=R_A(T) and using the first J scales.

For the two-sided infinite gap, take the fixed comparison K=L and J=1+floor(192000/L³). Every T admits an excursion of at least L/(100·4^J) among the indicated finitely many multiples. If L−l were strictly smaller, all sufficiently late values would lie strictly inside this tolerance of L by the definitions of limsup and liminf. This proves the bound. Scales or individual sites used by each test may depend on the row; there is no deduction that l=0.
