# Prescribing dense positive differences on an arbitrarily sparse genuine B₃ row

Write D⁺(A)={a−b:a,b∈A,a>b}. Upper and lower growth of this global difference set alone do not control growth of the original vertices.

1. For every nondecreasing f(X)→∞ and every nondecreasing h(X)→∞, there is an infinite ordinary B₃ set A of positive integers with |A∩[1,X]|≤h(X) and |D⁺(A)∩[1,X]|≥X/f(X) for every sufficiently large X. Every infinite B₃ row has |D⁺(A)∩[1,X]|/X→0, by padding old gaps with the increasing number of original sites in [1,X] and the multiplicity-two signed triple bound. Thus the uniform rate toward zero can be arbitrarily slow.
2. Given 0<α<1, λ>0, and such an h, one can instead prescribe the exact asymptotic
$$
 |D^+(A)\cap[1,X]|\sim\lambda X^\alpha,\qquad |A\cap[1,X]|\le h(X).
$$
In particular the critical exponent 2/3 and every positive leading coefficient occur. Almost all the counted differences can be required to lie in any fixed nonzero residue class modulo an integer q≥2. More strongly, their normalized empirical measures modulo every fixed modulus can converge to a prescribed nonzero element of the profinite integers, as specified below. These examples distinguish a global old gap from one whose two endpoints lie in a prescribed physical interval. The latter localization is essential in SeparatedAnnulusGapCorrelations.md.

Both constructions can extend any prescribed finite ordinary B₃ row, translating it into the positive integers if needed. The finite starting sites only change constants below.

## Extending by a remote pair

For a finite nonempty B₃ row F and s>0, a pair b,b+s with b sufficiently large extends F as a B₃ row exactly when
$$
 s\notin(F+F)-(F+F),\qquad 2s\notin F-F.
$$
Indeed equal triple sums must have the same number of new entries when b>10(max F+s+1). With one new entry on each side, an unmatched high endpoint would say s is a difference of two pair sums. With two new entries, the total number of high entries changes by one or two, requiring s or 2s to be an old difference. For nonempty F its old differences already lie in (F+F)−(F+F). Three new entries are pinned by their number of upper endpoints. Conversely each forbidden equation gives two different equal triple sums after adding the pair. For empty F any positive gap may start the construction.

Select successive target gaps s_i from one fixed residue class r modulo q with r≠0. This class is sum-free, and 2s_i never belongs to the same class. In particular, the odd positive integers can be used. Every selected gap is realized by b_i,b_i+s_i. Require b_i≥16b_{i−1}, b_i≥16s_i, b_i≥2^(2^i), b_i>10(max F+s_i+1), and h(b_i)≥2i plus the size of any fixed initial prefix. The bases may be taken arbitrarily larger than these lower bounds. This gives the asserted vertex sparsity. The maximum of the fixed prefix is also bounded by b₁/16, by choice.

Here is a uniform estimate on forbidden candidates of size ≤X while all previously selected s_i are ≤X. Let l be the number of selected gaps and K the number of bases b_i≤8X. There are at most 2K small sites from these bases; include the finitely many prefix vertices in the small sites when present. Without a prefix the number of forbidden, previously unselected candidates in the residue class is at most
$$
 16K^4+4K^2(2+2l).
$$
To check this, expand any candidate obstruction s=(a+b)−(c+d) or 2s=a−b into terms from the bases and their upper-endpoint offsets. Every base above 8X must have equal positive and negative multiplicities. If the largest unbalanced base were B>8X, all smaller base contributions have absolute sum ≤B/4 and the four offsets have absolute sum ≤4X. The resulting absolute value would exceed 2X. Fixed prefix vertices may harmlessly be incorporated into this smaller-base bound by the choice of b₁.

If all four entries in the pair-sum difference use small sites there are at most (2K)^4 values. If exactly two use large bases they must match one base, giving 0 or ±s_i, plus a difference of two small sites. This costs at most (1+2l)(2K)^2. If all four are on large bases they split into two balanced pairs, each contributing 0 or ±s_i. Their nonzero positive total cannot be a new candidate: a single contribution would repeat a selected gap, two with the same sign would yield a forbidden sum inside the target class, and opposite signs would yield a forbidden difference inside that class. For the separate obstruction 2s=a−b, the two small sites cost at most (2K)^2; a matched large pair gives only 0 or ±s_i and cannot equal 2s. With a fixed prefix of p vertices the same proof uses 2K+p in place of 2K. The balance of all larger bases is used before classifying the cases.

## An arbitrarily slow density loss

Scan all odd s in increasing order, accepting whenever the extension conditions pass. At each accepted gap add its remote pair as above. There are infinitely many acceptances, since any fixed finite row alone can exclude only finitely many candidates. At height X, each rejected odd remains excluded by the eventual row of pairs chosen through X. Hence for the empty initial prefix
$$
 (1+8K^2)l\ge \lfloor X/2\rfloor-16K^4-8K^2 .
$$
Superexponential bases give K=O(log log(X+3)), so the right side is ≥X/4 for all sufficiently large X. For K≥1 this implies l≥X/(36K²). In choosing b_i one may require f(⌊b_i/8⌋)≥36i², which ensures f(X)≥36K². The claimed bound follows. With p fixed starting sites, increase these requirements to f(⌊b_i/8⌋)≥100(2i+p+1)² to absorb the same fixed constants. Every accepted gap is a distinct element of D⁺(A).

## An exact regularly varying target count

To prescribe (α,λ), choose 0<ε<1−α. Subdivide each sufficiently large dyadic interval (H,2H] into comparable consecutive cells of length asymptotic to H^(1−ε), using ⌊H^ε⌋ cells and rounded integer endpoints. In each cell (u,v] select exactly floor(λv^α)−floor(λu^α) fresh target gaps. Scan the cell in increasing order, accepting admissible candidates until the quota is met.

At every point up to the end of the shell the total number previously selected is O(H^α), from the prescribed quotas. Also K=O(log log H), using X=2H. The entire previous unselected obstruction list in [1,2H] has size O((log log H)^4+H^α(log log H)^2)=o(H^(1−ε)). In the fixed residue class each cell contains at least a constant times H^(1−ε) candidates. Even after accounting for previously selected entries, of which there are only O(H^α), there must be enough passing candidates for the quota. Formally, if the cell scan exhausted itself early, every rejected candidate would still be excluded at the end of that scan and the same estimate would contradict the size of the cell. Choose the starting shell large enough for these estimates to apply.

The cumulative quota is exact at each cell endpoint up to the fixed starting offset. Within a cell the multiplicative separation of its endpoints tends to one, so the number of selected gaps through X is asymptotic to λX^α. Any positive difference ≤X between two *different* remote bases uses bases ≤2X: the larger base B is at least 16 times the smaller, whose top vertex is at most 17/16 times that smaller base. The same argument applies to differences involving the fixed prefix. Thus there are at most O((K(2X)+p)^2) additional positive differences through X, negligible relative to X^α. This establishes the prescribed asymptotic for the actual whole difference set.

For a nonzero profinite point ξ, first fix a modulus q on which ξ has nonzero residue. In the j-th shell scan a residue of ξ modulo a multiple Q_j of q, where Q_j divides Q_{j+1}, all positive integers eventually divide some Q_j, and Q_j grows arbitrarily slowly. For example, choose these moduli from slowly increasing factorial multiples of q and hold each one for sufficiently many shells. The target class remains inside the same fixed sum-free class modulo q, so the same obstruction estimate applies globally. Choose Q_j=H^{o(1)} for the shell starting at H. Then each cell still has H^(1−ε−o(1)) candidates, dominating the obstruction count. For each fixed modulus, all sufficiently late selected gaps reduce to ξ, and the additional unselected differences are negligible. This proves the stated phase concentration without weakening exact B₃ uniqueness.
