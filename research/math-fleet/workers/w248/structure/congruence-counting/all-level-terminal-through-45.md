# Terminal descent through 45 signed elements at every level

Let D be the diameter for the original marked signed group SL₂(ℤ/nℤ), and let gⱼ be the number of matrices at word length j. For every n≥4,
    
    g_D ≤ 45  implies  g_(D−1) ≥ g_D.

More generally this holds if g_D≤66 and at least one terminal matrix has its negative outside the terminal sphere. In particular every odd g_D≤65 is covered. The new even case is g_D=44 with all 22 projective classes fully paired. Negation is fixed-point-free when n≥4: a determinant-one matrix equal to its negative would, after multiplication by its inverse, give I=−I. Thus odd terminal size always supplies an unpaired matrix.

For g_D≤42 use all-level-terminal-through-38.md (whose final theorem is through 42). For any unpaired matrix use mixed-terminal-sixty-six.md. At n≤1024 the complete original signed sphere archive already gives the comparison. It remains to treat the 22 projective points of a fully paired terminal at n≥1025.

The short-word systole and folding argument in separated-paired-22.md allows each relevant connected component and its right neighborhood to be lifted to the integral projective chart. A fold already has enough right neighbors. If the 22 points have two or more components under right distance ≤2, the same paper proves the requisite bound, including the seven potentially deficient two-component size and slack cases. For a single component let A denote its lift and N its closed right neighborhood. If |N|≥44, the two signed lifts over each neighbor lie in the last two signed spheres and the inequality follows. For |N|<44 the rooted outer-edge grammar and three-step inward geodesic necessity are those given in paired-22-component-screen.md. The full grammar count in the remaining range is 121,670,698 rooted inputs.

| Closed right size | Root state | Rooted inputs | Translation/reflection classes tested | Exposed classes | Classes allowing both left marks |
|---|---:|---:|---:|---:|---:|
| ≤41 | combined | 19,216 | 1,250 | 52 | 0 |
| 42 | 4 | 501,982 | 154,697 | 16,663 | 0 |
| 42 | 8 | 501,982 | 154,697 | 16,663 | 0 |
| 42 | 12 | 1,352,046 | 156,652 | 16,915 | 0 |

Translation/reflection representatives in the last three rows can overlap across root states. The lower search compares the full extra-target sets from a putative left rotation and translation with the signed target budget. Its sign and coordinate-gcd tests include modular coincidences at every n≥1025. The combined first row required 10,906 such sign comparisons on candidates too tall for the simple entry-bound test.

For |N|=43, even a single new projective target suffices. For a fixed anchor x∈A and any left mark that keeps A inside N, its conjugate must be of the form yx⁻¹ with y∈N. The rotation has projective trace 0, the translation absolute trace 2 modulo n. Allow every trace that could reduce to one of these values. For each candidate test inclusion hA⊂N with entry bounds and, where needed, coordinate-gcd divisibility. The hereditary three-step screen is necessary on every partial branch and retains every feasible completion. We used the 24 disjoint root-option bins computed by pieces(22,43); every bin has a separate checked-in receipt containing its grammar count, screened count, survivors and arithmetic bounds.

| Root state | Unpruned rooted inputs | Retained before final exposure | Fully exposed rooted inputs | Allow left rotation | Allow both marks |
|---:|---:|---:|---:|---:|---:|
| 4 | 29,775,097 | 5,894,889 | 3,946,239 | 31,191 | 0 |
| 8 | 29,775,097 | 5,894,889 | 3,946,239 | 31,191 | 0 |
| 12 | 59,745,278 | 14,199,014 | 7,215,130 | 49,978 | 0 |
| Total | 119,295,472 | 25,988,792 | 15,107,608 | 112,360 | 0 |

The largest absolute candidate trace is 164 and the largest entry magnitude of a tested product is 383. Every actual rejected product at size 43 separated by the integral entry-height test, so that branch required zero large-entry gcd fallbacks. No exposed shape allowed both required marks for any modulus in this range. The closed bilateral neighborhood therefore contains at least 44 projective sites, yielding at least 88 distinct signed elements in the last two spheres. Subtracting the 44 terminal elements gives the theorem.

Run node verify-complete-paired-22.cjs to inspect all 24 receipts with independent grammar bounds, or pass --lower to regenerate the four lower searches. To regenerate a size-43 receipt run node verify-paired-22.cjs i with an integer i from 0 through 23. For the disconnected cases use node verify-separated-paired-22.cjs. The results concern the last comparison at the stated sizes; the general unimodality problem remains open.
