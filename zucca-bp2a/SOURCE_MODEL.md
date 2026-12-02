# Exact source geometry and mapping

Sources: https://www.geocities.ws/liviozuc/polymultiforms3.html and https://www.iread.it/lz/polymultiforms3.html . Four source GIFs (bp2gen, bpdominoes, bpddraft, bpdimp) were inspected. bp2gen.gif is authoritative for row labels and the 16 endpoint-aligned composites. The colored overview displays the same family in other orientations; colors are not a matching constraint. The author's unsuccessful near-arrangement is not a solution.

Coordinates x right, y up. C runs from (0,1) to (1,0) in the unit square. B is upper/right component with N=(0,1)--(1,1), E=(1,1)--(1,0). A is full [0,1]^2 plus complementary lower/left cut region in neighboring [1,2]x[0,1]. A edges N=(0,1)--(1,1), W=(0,0)--(0,1), S0=(0,0)--(1,0), S1=(1,0)--(2,0). S0/S1 are two unit subsegments of the long bottom edge. Pictures fix the finite endpoint-aligned construction; prose alone would permit continuous slides. Each piece P_i=A union T_i(B); T_i is exact affine integer map, not an outer placement. Orientation convention R(x,y)=(1-y,x), F(x,y)=(1-x,y), R^q F means F first; cell translation last. Eight maps have determinant +1, eight -1.

| Label | A segment | B leg | T(x,y) | B reflected |
|---|---|---|---|---|
| R1C1 | N | E | (y,2-x) | no |
| R1C2 | N | N | (1-x,2-y) | no |
| R1C3 | N | E | (1-y,2-x) | yes |
| R1C4 | N | N | (x,2-y) | yes |
| R1C5 | S0 | E | (1-y,x-1) | no |
| R1C6 | S0 | N | (x,y-1) | no |
| R1C7 | W | N | (y-1,1-x) | no |
| R1C8 | W | E | (x-1,y) | no |
| R2C1 | S1 | E | (2-y,x-1) | no |
| R2C2 | S1 | N | (x+1,y-1) | no |
| R2C3 | S1 | E | (y+1,x-1) | yes |
| R2C4 | S1 | N | (2-x,y-1) | yes |
| R2C5 | S0 | E | (y,x-1) | yes |
| R2C6 | S0 | N | (1-x,y-1) | yes |
| R2C7 | W | N | (y-1,x) | yes |
| R2C8 | W | E | (x-1,1-y) | yes |

Complete inventory: 4 x 2 x 2. Both handedness choices are part of construction; this does not establish that completed tile flips are allowed. Source prose does not explicitly settle outer flips or a lattice constraint. Separate fragment areas 3/2 and 1/2 arise only in straight-diagonal abstraction; their sum 2 is source-exact. The jagged schematic and smooth manufacturing template do not specify one analytic curve. Full directed fracture frames with opposite complementary sides are sufficient for matching identical complementary profiles, while uniqueness of all possible matches requires proof. For example R1C1/R1C4 share triangular outline but distinct profiles; likewise R1C2/R1C3, R1C5/R2C6, R1C6/R2C5, R1C7/R2C8, R1C8/R2C7, R2C1/R2C4, R2C2/R2C3. Do not collapse them.

source_data.json is a lossless compact encoding of all original 16 affine rows and the exact audit-relevant pixel masks. RGB source image 591x784, scale 23 pixels/unit. Each B mask has 24 rows, 24 bits per row, six lowercase hex digits per row, concatenated top to bottom, leftmost pixel most-significant. Eight distinct masks, reference mask index 0. The base yellow mask is crop x=54:78, y=26:50. A interior rows encode black=0, yellow=1, white=2, 22x22 strict right-cell crop. All 16 full-square interiors are uniformly yellow; all 16 A cut interiors are identical RGB. Source origins and B crop origins appear in each row. verify_source.py recreates every original mapping field, including transformed glue endpoints, handedness, integer orthogonality, and exact unique D4 scores. Raster match 0 differences, all next-best 72. This verifies source reconstruction only, not geometric alignment or fracture uniqueness.

Original bp2gen PNG hash b0c265b47b10e0ea92948ed7fefe7b05ba545394ccc9df4b619b442a9b571169; decoded RGB SHA256 11515405576bb1f2b570518d9f7247965dac18bbb513462fde0e99cadf6f2fee. Original source script hash ee03dea63720ffa15f1fa437bdad52b7115ae581a8e800555531736f732daa55. New compact data SHA256 3a11da01b0c4007da615b8ff047bd3b45292eb03e83df2c0f83302a029cc6d4b; local new verifier SHA256 d50e0082ec8ed6d4a322eeb10004b6a19f6d037721251e2330c9b426f2bbb90e. A interior RGB bytes SHA256 0971111043711bf7726a35971c8c3975ab19b91beacc72411dd06fcc5e6436e5.
