# Coherent rank-one packing in both large charts excludes another 1,200 B2 assignments

Conditional extension of B2-LOCAL-PACKING.md at 2f984b2922043c490f7f005257f5d4324566ad13, for A=0, B=2, W_J=6 in the residual elementary-nine normal form. No root verdict.

## Coherence and exact local cap

In a large chart the free rank-one host meets H at a short outside J. Normalize its fixed short to (D,1,0,0). At fixed r=d, its normalized exterior representatives have u coordinate u0+j z for j in F3 and their c labels form A+Bj+Cj²+dD, with C=z²/t. The three labels are distinct (a repetition would cause two translated hosts to share two points including the fixed H short). Therefore, after shearing c by -dD, the same triangle R of missing projective direction C occurs in all three cells. This shear preserves same-cell differences, the three-cell c-sum when r values sum to zero, all line and triangle types, and cell weights. It also turns the fixed short into (0,1,0,0).

For each of the two square missing directions C, every eligible triangle is a translate or negative translate of one representative. This follows by enumerating the 84 triples of the nine-point plane: 18 triangles miss each direction, and the nine translations and their negatives of a representative give 18 distinct triangles. Global translation and sign preserve the local packing test and the c-sum cap restriction. Thus we may fix R.

The four selected short labels of the large chart must have distinct c coordinates after the shear: otherwise two with different r values and the same c would be collinear with the fixed short (choose equal u). Exactly three labels belong to R in their cells, because the rank-one host has three exterior shorts. Hence each of the three vertices of R is used exactly once, and the fourth selected label has c outside R. Within each cell no pair difference lies in the square class. If three distinct cells contain a selected triple, its c sum cannot lie in the square class including zero, namely {0, ±1, ±i}. Indeed choose three exterior u coordinates summing to zero. Their squared sum ranges over 2 times all squares; the three selected projective orbits would give a collinear triple exactly when the c sum lies in that class, since t is square and 2=-1 is square. These are necessary cap restrictions.

The independent enumeration of all four-subsets of the 27 labels and the direct assignment of each triangle vertex to one of three cells (followed by the choice of the fourth label) agree: for each C there are exactly 48 surviving patterns with R fixed. Impose these exact patterns and the same nonshort packing and weight checks as before, independently in both large charts. Leave the small charts unchanged. The two local shears need not agree globally; we do not claim global consistency.

## Results

| large chart cell weights | j=1 survivors of 576 | j=2 survivors of 2304 |
|---|---:|---:|
| (0,2,2)/(0,2,2) | 324 | 1296 |
| (1,0,3)/(2,1,1) | 218 | 976 |
| (1,3,0)/(2,1,1) | 218 | 976 |
| (2,1,1)/(1,0,3) | 218 | 976 |
| (2,1,1)/(1,3,0) | 218 | 976 |

The total is 6,396 necessary-condition survivors of 14,400 inputs, an additional 1,200 exclusions and 8,004 cumulative exclusions. This is not an exclusion of any entire weight profile. Cross-chart cap consistency and the exact rank-two graph compatibility remain untested in this refinement.

## Reproduction

Run node verify-b2-coherent-packing.mjs alongside verify-b2-local-packing.mjs. The wrapper checks the pinned base source SHA256 and the generated source SHA256, and propagates the verifier exit code. Both the wrapper and the direct generated source exited zero with Node v22.16.0. The independently implemented Python bitmask search (Python 3.13.5, exit 0) gave the same ten counts and pattern counts [48,48].

Wrapper commit e768a014f4810469c9f5011bef759414a58f1c43, Git blob 206f73e17cce1b0ffa99181919019042ebe15e00, SHA256 4f64b25af6c6f6a899f1de51e6f2c607b61c813097dd8933ba74937d92b25b94, read back equal to executed bytes. Generated source SHA256 9c6f8e130db90c4039dbad9cb7221305a6b22184607ab9aa8bde02eb1c3c4e7f. Independent local Python source SHA256 4e5a4b6c1df575f606eb368ada245e220bd2d27788ee59ba5a7b889e87d53706.

No Lean checker, upstream submission, or change to a construction reservation.
