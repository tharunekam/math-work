# Finite induced universality in Ramsey graphs

For a finite graph on N vertices, suppose that every clique in either color has at most k vertices. If k ≥ 16,384 and N ≥ 2^floor((k−2)/2), the graph contains at least ceil(N/34) vertex-disjoint induced graphs on 17 vertices. Each target graph can be prescribed separately. Taking all the targets equal to the Paley graph of order 17 gives the corresponding packing of Paley graphs. The theorem fixes every edge and every nonedge inside a target.

The quantitative statement applies more generally to h-vertex templates. For positive h, C ≥ max(h,k+1), and k² < 2^d, order at least (h C^h)^d suffices for one induced copy. Each further disjoint copy requires h more host vertices. For h=17 and b=floor(log₂ k), the residual threshold is at most 2^((5+17(b+1))·2(b+1)).

The proof greedily embeds a template into disjoint buckets. Failure gives two buckets with a narrow neighborhood in the required color. After pinning a monochromatic list of at most k vertices in the first bucket, the second still contains a large set joined to the list in the other color. A recursive argument then doubles a lower bound on the product of red and blue clique sizes, contradicting the host bounds. Removing the image of each successful copy loses 17 vertices.

This formalizes a quantitative finite instance of classical induced Ramsey universality. Prömel and Rödl proved the stronger asymptotic result that a graph with logarithmic homogeneous-set size is universal for graphs of logarithmic order. These lemmas supply an explicit threshold, an injective embedding for each prescribed graph, and the simultaneous disjoint packing. They concern induced subgraphs of finite Ramsey colorings. The classical Erdős first-moment lower bound supplies the displayed host-order condition for maximum-order diagonal Ramsey avoiders. The existence and value of the unrestricted normalized Ramsey limit remain open.

Prömel and Rödl, *Non-Ramsey graphs are c log n-universal*, Journal of Combinatorial Theory, Series A (1999). https://www.sciencedirect.com/science/article/pii/S0097316599929722

The thirteen Lean modules use only the Lean 4.33.1 standard library. Their original stock Linux compiler logs, source hashes, object hashes and exit-zero receipts accompany the sources. The complete 13-module fresh compiler replay covers 32 named audits and includes the original source bytes and stdout in the receipts directory. The Windows workflow rebuilds each object from source with warnings treated as errors, audits each named theorem, and archives the results.

## Induced neighborhoods

For k ≥ 65,536, choose any graph on five vertices and any graph on 32 vertices. In a host of at least 2^floor((k−2)/2) vertices subject to the same homogeneous-set bound k, both prescribed graphs occur on disjoint vertex sets, and the 32 outside vertices realize all 32 binary adjacency patterns on the *same* five-vertex core. This includes any chosen Paley five-vertex core. Its 12 old outsider profiles form a restricted witness alphabet.

The core size can grow. For b=floor(log₂ k), k ≥ 4,096, set a=b−2floor(log₂(b+1))−6 using natural subtraction. Every prescribed a-vertex core occurs with every one of its 2^a adjacency profiles realized by distinct external vertices. Their internal graph can also be prescribed. A simpler bound a=floor(b/2) holds for k ≥ 2^28. These estimates give explicit finite lower bounds on the neighborhood VC dimension in the Erdős first-moment size range.
