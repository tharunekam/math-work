# A complement polynomial for an arbitrary finite selection of native gaps

Let A be an ordinary integer B₃ set. Write Δ for its positive differences and Δ± for its nonzero signed differences. For every nonempty finite T⊂Δ, put D=T−T and m=|T|. There is an even trigonometric polynomial K with rational nonnegative Fourier coefficients such that

* K(θ)≥0 everywhere, and its mean is strictly positive.
* Its Fourier support is in D+D. Every coefficient at a point of Δ± is zero, including points outside T and gaps with remote endpoints.
* K(0)/mean(K)≥m/192.

Translation of the selected gap labels has no effect on the support bound. In particular, if the labels fit in an interval of width W, then the polynomial has degree at most 2W, independently of the location of that interval or of its representing endpoints.

## Packing oriented stars in the endpoint graph

Give each d∈T its unique directed edge x→y on A with y−x=d. Uniqueness follows from B₂, which follows from B₃ by adding a fixed element. The graph is finite and simple. In the remaining graph, pick a vertex of maximum degree b, and take the larger of its sets of incoming and outgoing neighbors. Call its size k, so k≥1 and b≤2k. Keep the star with this center and these k leaves. Remove its k+1 vertices, together with all edges incident to them. At most (k+1)b≤4k² remaining edges disappear. Continue to exhaustion. The retained stars are vertex disjoint, each has all its edges in a single orientation, and

    m ≤ 4 ∑ k².

Write p for the number of one-leaf stars and S=∑_{k≥2}k(k−1). Since k²≤2k(k−1) for k≥2, m≤4p+8S. Thus either p≥m/8 or S≥m/16.

If p≥m/8, take L to be the labels of the p single edges. The edges are vertex disjoint. No proper difference between two labels can be a native signed gap. Indeed, such an equality would express a proper old displacement as the sum of two oriented old displacements whose four sites are distinct. The B₃ equality obtained on cross-multiplying the displacement equation forces cancellation at a shared endpoint. Equivalently this is FullGapTuranKernel.cross_zero applied after reversing the second edge. Therefore the squared modulus of ∑_{d∈L} exp(2πidθ) has the desired coefficient zeros and spectrum in D. Its peak-to-mean ratio is p.

If S≥m/16, take F_i to be the leaf sets of all stars with at least two leaves. They are disjoint subsets of A. For any two leaves in the same star, their difference is the difference of their edge labels, up to sign. Thus the support of every centered difference polynomial X_i=|∑_{a∈F_i} exp(2πiaθ)|²−|F_i| lies in D. The rational phase construction of FullGapTuranCertificate.md applies to arbitrary disjoint site sets. With n_i=|F_i|, M=max n_i and u_i=(M(n_i−2)+iM²)/(M²+(n_i−2)²), its polynomial

    K = |∑ u_i X_i − M|²

has mean ≤3S, peak ≥S²/4, and zero Fourier coefficients at every native signed difference. All coefficients outside the old differences are nonnegative. Since D is symmetric and contains zero, the whole support lies in D+D. The ratio is at least S/12≥m/192. This proves the claim, including for singleton masks through the first construction.

The second sumset is necessary in this generality. Fix the least site in any finite B₃ set and take as T its differences to all other sites. Then every nonzero member of T−T is itself native, so any admissible complement polynomial supported in T−T is constant even as |T| grows. For example one can take increasing finite prefixes of the powers of four.

## An estimate using the size of a sumset, without any diameter restriction

For a finite symmetric B⊂{0}∪Δ± containing 0, let T(B) denote the usual signed-coefficient Turán extremum, normalized to have constant Fourier coefficient 1. Then

    T(B) |T| ≤ 192 |B + (T−T) + (T−T)|.

Indeed if P is admissible on B, P and K are nonnegative on the circle and their coefficient supports intersect only at zero. Consequently the mean of PK equals mean(K). Every Fourier coefficient of the nonnegative polynomial PK has absolute value at most its mean, by the triangle inequality for the Fourier integral. Summing these bounds over its support gives P(0)K(0)≤|B+D+D|mean(K). Take the supremum over P. The same argument on a grid of q angles instead gives T(B)|T|≤192q whenever no nonzero element of B+D+D is divisible by q. This last condition prevents aliasing into the constant term of PK.

In particular write B_H={0}∪(Δ±∩[−H,H]). If T is in a translated interval of width W, any q>H+2W with q>2W suffices. For integer q=H+2W+1,

    T(B_H) |T| ≤ 192(H+2W+1).

Here the grid proof uses nonnegativity of PK at every grid point and keeps only the value at zero. If B_H contains a nonzero gap, sampling K itself has trivial-character mass λ=K(0)/(q mean(K))≥|T|/(192q), with 0<λ<1. After deleting this atom, the resulting probability measure has coefficient −λ/(1−λ) at every nonzero member of B_H. The sampling statement also works for the preceding arbitrary mask B if the displayed no-alias condition holds. The cardinality estimate uses no sampling period at all.

Taking the supremum over floored translated intervals gives an upper bound on the maximum number of old gaps in *any* window, in terms of the signed Turán extremum of the old gaps around the origin. In a putative cubic-density counterexample T(B_H)≥|A∩[0,H]|≳H^{1/3} by the prefix autocorrelation, hence every interval of width H has at most O(H^{2/3}) old gaps. The support-sensitive result also applies to widely separated and arithmetically structured selections. These necessary conditions leave the unrestricted Erdős statement open.
