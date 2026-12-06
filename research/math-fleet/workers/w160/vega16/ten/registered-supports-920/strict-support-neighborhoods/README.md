# Paired halves around all strict support faces of Vega16

Let \(G\) be the historical labelled Vega16 graph, with ordered energy \(Q(h)=2\sum_{uv\in E(G)}h_uh_v\), using each unordered edge once in the sum. For a nonnegative normalized weight \(w\), write \(D(w,v)=\frac12\sum_i|w_i-v_i|\). A feasible half \(h\) satisfies \(0\le h\le w\) and \(\sum h_i=1/2\).

Every one of the 5,794 supports admitting the strict linear W160 heavy-core conditions has an explicit center \(w\) with the following property. For every normalized nonnegative \(v\) with \(D(w,v)\le 1/146\), some extreme half \(h\) has \(Q(h)+Q(v-h)<2/25\). If every independent set has \(v\)-mass at most \(2/5\), the radius increases to \(1/117\). For each of the 76 Grötzsch-only supports, the radii increase respectively to \(1/61\) and \(1/49\). The weight \(v\) may introduce vertices outside the center's support. The cheaper of the two complementary halves has \(Q<1/25\).

These open sets of asymmetric source weights are full-dimensional relative to the probability simplex, including at centers on coordinate faces. They need no reflection symmetry. For any registered input in these neighborhoods, the strict universal paired-energy premise fails. The neighborhoods give partial coverage of the remaining supports.

## Center construction and finite proof

Use the original W160 enumeration of the normalized outer polytope. Its inequalities impose nonnegativity and normalization, independent mass at most \(2/5\), core mass at least \(1/2\), and the weak crown orientation. For a support mask \(M\), the coordinate face \(w_i=0\) off \(M\) is the convex hull of precisely those original vertices supported in \(M\). Sum their original primitive integer coordinate vectors and normalize. This center is a convex combination having strictly positive coefficients at every vertex of the face. Consequently every linear inequality which is strict anywhere on the face is strict at this center. Its positive support is the union of the supports of the vertices.

The verifier reads all 19,688 original primitive vectors, reconstructs the centers, derives the 30 maximal independent sets directly from the graph, and checks all masks against the four crown positivity conditions, the strict heavy-core mass and strict independent bounds. The resulting 5,794 centers also have strict crown orientation and \(25Q(w)>4\). By support size 8 through 16 the counts are 88, 581, 1,451, 1,809, 1,243, 490, 115, 16 and 1.

Each record in the certificate gives a saturated mask and one pivot for that center. The verifier reconstructs both halves exactly, checks capacities and mass, then evaluates all 41 graph edges with integers. Over all centers the smallest verified slack \(2/25-Q(h)-Q(w-h)\) is \(26713/3892050\). On the 76 Grötzsch-only centers the smallest is \(33762439/2058890625\). The Grötzsch-only condition is verified against the adjacent two-obstruction support classification. The 1,496,288 distances from those 76 centers to the 19,688 original vertices have minimum \(1137/8612>13/100\).

For the full support the primitive center has denominator 719,390 and numerators
\[
(31728,46690,43957,43957,46690,31728,59672,59672,41304,51343,43432,51343,41304,53560,32941,40069).
\]
Its certified cut saturates mask 7,105 with pivot 14 and leaves slack \(256297066/18482927575\).

## Transport to the neighborhoods

For the pair \(h,k=w-h\) trim mass on the coordinates where \(w_i>v_i\) until their sum there equals \(v_i\). This removes amounts \(r,s\) from the two halves with \(r+s=D\). Allocate the vacant capacity on deficit coordinates proportionally in fractions \(r/D,s/D\). Both new halves have mass \(1/2\) and sum to \(v\). When \(D=0\), keep the original halves.

After trimming, the first half has mass \(1/2-r\). Since the adjacency entries are at most one, adding mass \(r\) raises its energy by at most \(2r(1/2-r)+r^2=r-r^2\). Trimming only decreased the old energy. The paired increase is at most \(D-r^2-s^2\le D-D^2/2\le D\). When every destination neighborhood has mass at most \(2/5\), the increase instead is at most \((4/5)(r+s)\): for a nonnegative addition \(a\) to a retained half \(f\), the energy increment is \(B(a,2f+a)\le2B(a,v)\), where \(B\) denotes the ordered bilinear edge form. Each neighborhood is independent because Vega16 is triangle-free. These bounds together with the exact center slacks imply the four radii above, with strict slack even at the stated closed radii.

Finally, the paired objective on the line redistributing mass between two unfilled coordinates has quadratic coefficient \(-4A_{ij}\le0\). Moving to a minimizing endpoint preserves both half masses and decreases the number of partial coordinates. The resulting extreme half is one of the registered mask-and-pivot choices, as is its complement.

## Reproduction and provenance

Run **node verify.mjs** from a checkout of this repository. The checker reads the eleven earlier graph/polytope inputs and the two-obstruction certificate by exact SHA-256. Its scatter-by-supersets center calculation is independent of the generator's subset sums. Run **node generate.mjs > rebuilt.json** to reproduce the compact 91,284-byte certificate. Its SHA-256 is **d6262a05031a8e8c4ad36b8b6e0775b07d56f81d9bcdb34af886f5a3b1d27002**.

The original graph, enumerated polytope, and complementary-cut rounding/transport machinery are prior W160 work. The numbered vertex tables and the existing vertex-neighborhood statements are in the historical capacity-polytope directory. The \(2MD\) transport proof for destination neighborhood bound \(M\) is also recorded in the separate research candidate PairTransportTV.lean, Git object 52d0db6166e3bb2172da70b9c8a8de6885f2e714. This packet supplies the face-center cuts, uniform margins and exact distance calculations. Its experimental synthesis and exact arithmetic were run in ECMAScript. Native Lean acceptance of these face-center tables is pending.
