# Lower forests with seven fixed bridge slots

For each phase `t=30,...,37`, `certificates.json` gives 16 distinct verified lower wirings for the packet
`P=((5,9),(10,4),(17,-3),(22,-8),(8,2),(-1,11),(-4,14),(-13,23))`.
The frozen lower edges are `(t+8j+a,t+8j+b)` for `(a,b) in P` and `j>=0`.
The forest lacks incoming edges exactly at 8,10,12,14 and outgoing edges exactly at 2,4,6.

The ordered nine lower inputs are 8,10,12,14,down0.0,down0.1,down0.2,down1.0,down1.1. The nine outputs are 2,4,6,up3.0,up3.1,up3.2,up3.3,up3.4,up3.5. Each entry in the zero-indexed wiring names the destination of one input. Each lower edge list has rational sum zero under the original square-difference objective. On each frozen packet the sum at each common midpoint vanishes, so every translated packet also contributes zero.

## Exact gluing threshold

Let the high cap use inward coordinates `u=n-v`, a packet phase `C>=24`, and the packets with high offsets `(C+8j-a,C+8j-b)` for `j>=0`. Fixed long bridge ends at the seven designated low labels belong to the high edge list. The finite middle consists precisely of translates `t+8j+P` for `0<=j<=m`, where `n=t+C+8m`. Its high coordinate is `y=C-u=v-t-8m`, while its low coordinate is `z=v-t`. The last possible ordinary lower cap vertex is `t+15`. The first possible ordinary high cap vertex is `n-(C+5)=t+8m-5`. Thus `m>=3` makes these two cap regions disjoint, and every middle edge lies on the interval `1,...,n`. The seven low bridge labels are strictly below the least frozen vertex `t-13`.

To see why the strands glue without changing connectivity, follow any doubly infinite directed strand in increasing edge order. At a representative `z=8q+r`, the following table gives the middle packet indices used during one complete residue tour.

| Representative r | Packet indices in directed order | Next representative q |
| --- | --- | --- |
| 0 | q−1, q−2, q−1, q−2 | q−3 |
| 1 | q−2, q−3 | q−2 |
| 3 | q+2, q+5 | q+6 |

On each downward strand a later packet index exceeds an earlier one by at most 1. On each upward strand the index increases by exactly 3. Along a downward strand all deleted high indices `j>m` therefore precede all deleted low indices `j<0`. For upward strands the order reverses. When `m>=3`, each strand retains at least one edge between the last deleted edge at one end and the first deleted edge at the other. This follows directly from the table, where the largest one-step change in magnitude is 3. The only other remaining pieces are finite portions internal to the respective one-sided interfaces. There are 3+2 downward and 6 upward through-strands. A cut on the through-portion of each strand thus reproduces exactly the two one-sided cap wirings. Joining these pieces can be checked on those wirings.

The lower up label `j` maps to the high up label `j-m modulo 6`. The high down0 label `j` maps to the lower down0 label `j+m modulo 3`, and high down1 similarly uses modulus 2. The seven named low bridge slots keep their own labels. For fixed `C` and any `n>=C+54`, the unique phase in `30,...,37` congruent to `n-C modulo 8` has `m>=3`. Accordingly, after a high certificate is supplied, only six orientations `m modulo 6` per phase need checking. A high cap also has a global start and finish. Its composition with a compatible low cap must traverse all strand pieces in a single path.

## Replay

Run `python verify.py` and `python alignment.py` in this directory. The former independently checks the exact rational edge sums, missing slots, acyclicity, completeness of cut paths and claimed wirings. It also independently checks the previous 194 six-port menus and all 720 upper maps for each of their eight phases. The latter leaves every upper slot exposed and compares the predicted transfer with direct finite graph traversal for each of the 128 lower forests, each `m=3,...,8`, and four choices of `C`. There are 3,072 exact comparisons, including a visit check on every finite edge. The proven general alignment bound above applies beyond these finite tests.

Certificate SHA-256 is `7e7737340c98882f0cac4da145d6a8927d75d41f78415fddc1f7adf09a0a3333`. Raw first-search outputs per phase are in `run-*.txt`. To repeat the DFS, compile `search.cpp` with a C++20 compiler and run `./search T 1 80000 16 65` for each phase T. The first restriction in the search is that every edge denominator divides the selected common denominator. Acyclicity is enforced while completing the matching. The independent replay reads just the JSON data when invoked without `--build`.
