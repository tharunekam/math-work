# Sharp finite thresholds for disjoint prime representations

Take the odd primes from 100,000 through 150,000, ordinary Fibonacci indices 2 through 8, and squared indices 9 through 12. Enforcing Sun’s parity condition gives 24 allowed index pairs and 102,144 triples. At a fixed output n any two different pairs have different residual primes. The largest ordinary Fibonacci number is 21, and consecutive available Fibonacci squares are separated by more than 21. Ordinary and squared index sets are disjoint.

Consider an adversary who can delete any triples. **Keeping at least 75,338 triples forces at least one n with two surviving representations that share no prime or Fibonacci index.** The exact threshold for 1,000 such n is 78,571. For three disjoint representations at one n the threshold is 97,789; for four at one n it is 101,604. Every displayed threshold is sharp, including the threshold for 1,000 different outputs. The accompanying JSON gives separate even- and odd-output budgets.

For each n, let its bipartite graph have vertices the ordinary and squared indices and edge st for each available representation. Let eₙ be its edge count. Write bₙ(k) for the maximum number of edges retainable with matching number less than k. By the bipartite matching theorem bₙ(k) is the maximum number covered by k−1 vertices; independently, it can be computed by enumerating every subgraph and finding its maximum matching directly. Put gₙ=eₙ−bₙ(k). The largest total number retainable with fewer than h outputs attaining k disjoint witnesses is

    Σₙ bₙ(k) + (sum of the h−1 largest positive gₙ).

This holds when at least h outputs are eligible. To attain it, keep everything at the h−1 output integers with greatest gain and choose a maximizing subgraph with matching number below k everywhere else. Conversely each good output can add at most its own gain. Adding one to this extremum gives the reported exact threshold.

The standalone JavaScript first sieves primes and constructs the graph of every output. It computes each bₙ(k) by vertex covers and again by enumerating every subgraph and using a dynamic program on the four squared indices. The results agree on 1,904 observed labelled graphs, with 50,897 subgraph visits and 2,479 distinct subgraphs. The computation uses exact integers throughout. Run `node dense-retention-audit.js` to reproduce the JSON.
