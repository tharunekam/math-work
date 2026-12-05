# Moving gap estimates for finite rows

The moving gap argument uses an infinite sequence as a convenient interface. Its finite counterpart needs only the values of a finite row f(0),…,f(L), in strictly increasing order, and uniqueness of the sums of its unordered triples with repetition. The values assigned to f outside this interval can be arbitrary.

Extend the row past L by the values (f(L)+1)4^(i−L). Each new term exceeds three times the largest old value. The singleton instance of the prefix-grafting argument applies one new term at a time. Every pair of lists in a proposed three-sum collision involves only finitely many assigned ranks. It therefore lies in one of the uniquely representable finite extensions, which proves uniqueness of the whole extension. These steps are implemented in FiniteRowCompletion.lean.

Reflection y↦f(L)−y on the original finite value range preserves equality of sums of equal length. Indeed, the original sum and its complementary sum add up to the common list length times f(L). Reflecting twice recovers each entry. Thus the reversed row g(j)=f(L)−f(L−j) is again increasing and has unique unordered three-sums. This is the content of FiniteRowReflection.lean.

FiniteMovingGapRate.lean transfers the positive first moment back from the extension through the prescribed rank, then applies it independently to the forward and reversed rows. For m≥1, m2^q≤N≤L, and q≥131072³, both oriented rank windows have weighted normalized gap mass at least q/(486·6612480) above the normalized threshold floor(q^(1/3))/131072, with integer division in the formal statement. The two rounding denominators can differ. For the reversed row, its j-th gap is the original gap from L−j−1 to L−j, and its normalized rank denominator is (j+1)³.

The three finite bridge modules are staged for kernel replay. The underlying infinite-row first-moment theorem has a separate passing kernel receipt in moving-growing-threshold-and-signed-budget-check.json. MovingGapUpstream.lean expresses the quantitative tail and square bounds using the upstream NtupleCondition and finite sets of ranks. Its own full FormalConjectures check is pending.
