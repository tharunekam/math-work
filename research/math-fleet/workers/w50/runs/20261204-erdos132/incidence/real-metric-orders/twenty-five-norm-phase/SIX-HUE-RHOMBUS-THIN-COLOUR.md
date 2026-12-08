# One thin colour in a six-hue bank containing two marked rhombi

Suppose that two distinct residue digits in a stable F25 chart are marked by short-edge rhombi with five short squared lengths r² and one diameter square 3r². If their entire norm bank has at most six true distances then it has exactly six. Some fixed colour c in this bank satisfies all of the following inequalities for *every* pair of digits at that norm. Write T for a marked short equilateral triangle and R for a marked rhombus.

|Endpoint shapes|Maximum c-edges|
|---|---:|
|T,T or T,R|1|
|R,R|2|
|T against w arbitrary sites|min(w,3)|
|R against w arbitrary sites|min(w,2)|

Run `node ordinary-six-rhombus-frequency.mjs`. The exact six-hue equality-partition elimination in `six-hue-rhombus-calibration.mjs` gives 48 physically admissible nonparallel pose charts. Thirty-two are calibrated and the stronger bound of one per marked digit pair follows from CALIBRATED-LARGEST-COLOUR-FREQUENCY.md. Each remaining chart has the line 3X±Y=0 for the two rhombus centers. Using the axial quadratic form x²+xy+y², take the left four sites to be (0,0),(24,0),(0,24),(24,24). The rotated/translated right four are affine in the one free parameter t=X. Between the two rhombi the full palette consists of six integral quadratic polynomials in t, all with the same quadratic coefficient. The parameter has negative valuation because the two residues are distinct on a larger scale than the short edge.

With a different marked triangle pinned to the same three standard axial vertices, enumerate all 6³ ordered distance assignments (A,B,C). The prospective pin is (2U−V,2V−U)/72 for U=A+24²−B, V=A+24²−C. Substitution into its first radius determines a quadratic equation in t. A primitive nonzero polynomial with unit leading coefficient cannot vanish at negative valuation. The only other nonidentities have primitive form 1±30t. Thus the ordinary charts supply 30 generic triangle pins and 33 at either of t=±1/30. To pin a complete rhombus as well, its fourth squared distance must equal B+C−A+24² by polarization; insist that this belongs to the same palette. This leaves 22 potential pins at generic and exceptional t alike.

Collect candidate pins in the same residue digit, using leading coefficients of their affine coordinates for generic t and exact rational coordinates for the two exceptional values. The leading coefficient vector is constant in characteristic zero within each generic residue class, verified in the replay; all interpoint square differences then simplify to constants. Enumerate all subsets of each digit. Detect marked triangles by three short equal squares and marked rhombi by five short squares and one triple square. Across the sixteen ordinary pose charts and both exceptional parameters in each, a single palette choice in each case passes the four displayed bounds. For the global bank, choose one realized rhombus pair to choose its (generic or exceptional) palette; testing arbitrary other T or R as the frame preserves the same squared palette and bounds. This gives one actual c valid throughout that bank.

This is a conventional finite certificate with exact integer arithmetic. It strengthens the calibrated case and the existing five-colour triangle/rhombus result in different directions.