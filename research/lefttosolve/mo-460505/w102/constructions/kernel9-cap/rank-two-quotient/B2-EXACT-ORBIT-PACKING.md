# Exact signed E-key and orbit-footprint packing in the A=0, B=2 case

Conditional on the regular ternary translation model (2187,3,27), residual elementary-nine normal form (beta,gamma)=(0,0). Inputs: B2-INVARIANT-HYPERPLANE-PROFILES.md, INVARIANT-PENCIL-INVERSION.md, REPEATED-ORBIT-CLASSIFICATION.md, and RANK-ONE-PROJECTION-PACKING.md. No assertion about the unrestricted MO 460505 root.

**Result.** The five invariant-pencil weight profiles now admit only 29,024 of 69,120 labelled signed-key/host-type/repetition-chart configurations under the simultaneous local orbit-footprint and global short-count tests below. All five weight profiles still have necessary-condition survivors. This excludes 40,096 configurations in this precise relaxation, not entire bare Bose candidates.

## The four occupied hyperplanes and their signed E keys

Use F9=F3[i], i^2=-1. In this case W(H)=18, W_J=6, there are two free rank-one host orbits meeting H outside J (one in each large chart), exactly two free rank-two host orbits meeting H in J, and exactly two free rank-two disjoint-H host orbits with r-zero E key. The latter four occupy the four distinct hyperplanes of the invariant pencil with nine hosts each. Indeed each J-host orbit contributes three to W_J, and the remaining two r-zero keys are exactly those unused by the two rank-one orbits. The other six free orbits do not lie in the invariant pencil. Each rank-one host uses an entire three-key fiber over a projective u direction; the two r-zero disjoint-H orbits use the r=0 key over the remaining two u directions. Thus the four indicated u directions are distinct and exhaust PG(1,3). Their squares as actual field elements (not merely projective directions) are the four distinct values {1,-1,i,-i}. Enumerate their 24 assignments to the two disjoint-H hosts and the two rank-one hosts in their respective orders. It is important not to identify C with -C independently for each orbit: a quadratic triangle has signed sum -C, not merely its projective direction.

Use the small chart basis t0=1+i, t1=1-i and large chart representatives t2=t0+t1=-1, t3=t0-t1=-i. The normalized pencil evaluation vectors are (x,y,x+y,x-y). Normalize both small chart positive cells to r=0 by shifting r by a linear functional of t. Thus the cell weight arrays are (1,0,0),(1,0,0),f,g, where (f,g) is one of the five earlier profiles. The four occupied functionals are those with total exterior weight five. Choose any two for the J hosts, color each by one of the chosen fixed J shorts (the nonempty possibilities {1}, {i}, {1,i}), and assign the remaining two to the r-zero disjoint-H hosts. Each of those last hosts has exactly one repeated chart, chosen among all four. This gives 5*6*24*16*(1+1+4)=69120 labelled cases. No relabeling quotient of these cases is taken.

## Local footprint equations

In a chart t, the exterior orbit label is (c,d)=(h+u^2/t,r); it contains nine physical directions. Let S be its selected short labels: two in a small chart, four in a large chart. Impose the actual same-chart cap (and the prescribed J shorts); dropping other chart constraints is a safe relaxation.

* For a rank-one host in a large chart, choose a normalized u direction z giving its entire E fiber. Its exterior footprint, after a common c translation and shifting the affine u origin, has labels c=Bj+Cj^2+Dd, with j,d in F3, C=z^2/t, B not in F3*C, and D the slope of its fixed outside-J short. There are nine distinct labels; exactly three are in S. Require S to be compatible with that fixed short too: for distinct selected labels c-c' != D(d-d'). Enumerate every B,D and choice of the three selected footprint labels and one outside label. The omitted constant is a translation of the chart label coordinates, preserving every local condition below.
* A free rank-two host through the J short q has three distinct labels on an affine c-line of direction q, in the single r cell prescribed by its occupied hyperplane. It has at most one selected label in that chart because the four physical directions on its projective line include the fixed short q.
* For a free rank-two host disjoint from H with r-zero E key z, its three normalized exterior points in the cell have labels A+Bj+Cj^2, C=z^2/t. In each nonrepeating chart B is outside F3*C. The three labels are distinct with signed sum -C. Conversely every unordered triple of distinct c values with sum -C is an allowed quadratic footprint: choose the constant from one label and solve for B using the remaining two, since 2 is invertible. No such triple is collinear. At most two of its labels are selected because the physical directions are collinear. In the repeating chart, after translating j the two equal labels are at j=+/-1. If the repeated label is a, the remaining label is exactly a-C (not either sign). The two repeated points are short; the remaining point is nonshort since the three points are collinear. Thus the selected label a must exist and a-C must not be selected.
 
Distinct free host orbits cannot overlap on a nonshort orbit label: translating their corresponding nonshort directions would give distinct hosts sharing a nonshort direction. At a selected label let e be the total incidence multiplicity from the currently modeled hosts, counting the repeated label twice. The full incidence multiplicity is 1+3w for the short's integral nonnegative weight w (each free host orbit contributes the multiplicity of its representative label). Hence w >= max(0,ceil((e-1)/3)) = floor((e+1)/3). In each cell, sum these lower bounds over S and compare with its known weight. Positive cell weight also requires a selected label there.

Enumerate local cell placements with these constraints, keeping each of the four pencil-host short counts. Retain simultaneous cap patterns across all three cells in a chart before combining these placements. Independent cell translations used for caching preserve all cell tests; they are applied only *after* the full chart cap/graph pattern is constructed. No cross-chart consistency of the c offsets, remaining six host orbits, or all short-pair orbits is required. Finally sum the four chart short-count vectors: each J host needs exactly three exterior shorts and each r-zero disjoint-H host needs four, because all its E directions are nonshort.

## Exact independent replay

Python enumerated the quadratic formulas and checked same-chart cap with the character criterion; JavaScript independently expanded the 243 normalized physical chart points, recorded the actual collinear triple label masks, and enumerated nonrepeat quadratic footprint triples by their signed sum. Both used the four signed E-key squares, not a projective approximation. Both yielded:

| Fixed J cap | Profile | Raw | All four charts locally feasible | Exact four-host short counts feasible |
|---|---:|---:|---:|---:|
| {1} or {i}, each | 0 | 2304 | 1296 | 1296 |
| {1} or {i}, each | 1,2,3,4 each | 2304 | 904 | 804 |
| {1,i} | 0 | 9216 | 5184 | 5184 |
| {1,i} | 1,2,3,4 each | 9216 | 3904 | 3704 |
| Total | | 69120 | 30624 | 29024 |

Profile numbering is zero-based in the earlier theorem's displayed order. The 40,096 excluded configurations are the complement of the last column in the exact raw domain. These counts agree in both independent implementations.

Run `node verify-b2-exact-orbit-packing.mjs` (no dependencies). The independent JS replay executed successfully and asserted the totals; its source was committed at b68719f3d9d175d431b0904f20032615bfd2de92, Git blob d4fcbbc7347b741992b1df53f4263a7594de4782, read back exactly. No Lean kernel or root verdict is claimed.

## Next strengthening

In each chart the two unmodeled outside-J free rank-two hosts have one point in each r cell, their c(d) affine-linear. Each of the four r-nonzero disjoint-H free rank-two hosts also has one point in each r cell and its c(d) is quadratic with signed leading coefficient z^2/t, because its normalized E-key r value is nonzero and its square is 1. There are exactly two of these latter orbits over each of the two remaining u directions. These six graphs must fill the residual cell multisets exactly, with full selected-label multiplicities 1+3w. The present computation does not impose these graph or cross-chart conditions. It leaves every weight profile open. No construction reservation was changed.
