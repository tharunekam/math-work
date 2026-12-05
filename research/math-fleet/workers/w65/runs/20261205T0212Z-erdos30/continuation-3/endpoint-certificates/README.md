# Endpoint losses in four zero-phase trace-one windows

Take the four adjacent windows of $V=q^2-1$ sites, with two copies each of the residue pools $D$ and $E=5D$. Here $D$ consists of the logarithms of elements of relative trace one in the binary quadratic extension of the field of order $q$. The field polynomial fixes the primitive element and the ordinary ordering of residues. All phases are zero. Labels are distinguished by their pool even when they share a residue.

The following are lower bounds on the number of the $2q$ labels that must be omitted. Columns specify the pools of the first and last windows. The last column allows labels to be repeated and maximizes the resulting upper bound over all six window orders.

| $q$ | Binary field polynomial (hex) | Saturated classes up to sign | DD | DE | ED | EE | Maximum physical marks, any order |
|---:|---|---:|---:|---:|---:|---:|---:|
| 32 | 0x409 | 10 | 3 | 2 | 2 | 3 | 63 |
| 128 | 0x402b | 224 | 12 | 9 | 9 | 12 | 248 |
| 512 | 0x40027 | 3,978 | 52 | 46 | 45 | 52 | 980 |
| 2048 | 0x400003 | 57,904 | 229 | 203 | 207 | 229 | 3,894 |

## Counting the forced omissions

Put $C(r)=|D\cap(r+E)|$. Keep the sign classes $1\le r\le(V-1)/2$ with $r$ outside the subgroup of multiples of $q+1$ and $C(r)=C(-r)=3$. Each such class has exactly eight unordered pairs of distinct typed labels at distance $\pm r$ modulo $V$. Two are internal, one in each modular Bose ruler. Six go across the pools. Equivalently there are eight oriented pairs of modular difference $r$. The two counts agree since $r\ne-r$.

In a Sidon packing with each label used once, the physical differences of these eight oriented pairs must be distinct. The complete list of allowed lifts is $r+jV$ with $-4\le j\le3$. In particular, the positive distances $3V+r$ and $4V-r$ are required. Only the two outer windows can supply them. If the outside pools are $A$ on the left and $B$ on the right, their ordinary residue differences $b-a$, with $a\in A,b\in B$, must include $r$ and $V-r$ respectively. Let $t_r$ count how many of those two differences are absent. At least $t_r$ of the original eight unordered pairs must disappear. When the two endpoint pools coincide, cyclic Sidonicity and the unique difference outside the base-field subgroup imply that exactly one of $r,V-r$ is present, hence $t_r=1$.

For a typed label $v$, let $n_r(v)$ count the eight pairs at class $r$ incident with $v$. Assign it score $s(v)=\sum_r\min(t_r,n_r(v))$. For any omitted set $M$ satisfying all the endpoint deficits, $\sum_{v\in M}s(v)\ge\sum_r t_r$. Indeed at each class the deleted labels must touch at least $t_r$ edges, counting repetitions only makes the sum of endpoint degrees larger, and capping individual contributions at $t_r$ preserves this inequality. Sum the scores in descending order until they meet the total deficit. This is a certified lower bound on $|M|$. Every saturated class and every one of its eight pairs were enumerated. The residue-by-residue counts use full modular periods.

For $q=32$ each deficit is zero or one. A subset dynamic program over at most $2^{10}$ masks gives the exact minimum hitting number for the endpoint constraints. Independent enumeration of all subsets of at most three omitted labels confirms the four entries. These numbers minimize the endpoint requirements only. The true packing can have other difference collisions.

For a packing that uses the same typed label in both of its pool's windows, choose one representative per retained label, apply the above bound, then put back the duplicate occurrences. Each repeated label realizes the distance $V$ times its pool's window separation. The distances must be distinct. At most two extra marks can occur for DEED or EDDE, which have separations 3 and 1, and at most one for every other order. The bounds for each individual window order are in `independent.json`.

## Reproduction

```sh
g++ -std=c++20 -O3 -Wall -Wextra endpoint.cpp -o endpoint
./endpoint > endpoints.json
python small.py > small.json
python replay.py > independent.json
```

The C++ computation recovers trace-one marks by indexing the full exponent table, enumerates unordered typed pairs, and calculates disjoint-row and score bounds. The independent Python/NumPy computation evaluates the relative trace on a binary basis, computes ordinary endpoint masks from end marks, and reconstructs each label's modular neighbors. It checks all histograms, score thresholds, and the disjoint-row certificates. These are finite computational bounds for the displayed orders and fields.
