# Q=428 (8,4,20,5): all-hyperplane integer duals exclude the first pair-host representative

Conditional regular ternary translation model only, not the registered MO 460505 theorem. The frozen 29 representatives are in `../next-tight-pencil/four-classes.json` at ec7891380c538fa3fcffee8bdfa25b270c2860b8 (SHA256 bd69c4c03b71bd22e81bac4fac0a4e942737d45d8e76d32f5341f6276e382fbc). The preceding general tight-hyperplane result (4c0631e7eab4678eef3321b491f0b8cf5c42c9e9) only uses hyperplanes through the anchor whose unknown positive pool contains at most thirty points. Here all 1093 projective hyperplanes are used simultaneously, including all 729 not through the anchor. No previous tight-hyperplane survivor masks or numerical clique bounds enter these certificates.

## Model and candidate domain

Use the assumptions in ../general-tight-hyperplanes/PROOF.md. A,L,Y,T denote the nonanchor positive points of weights 4,1,2,3 respectively; their counts are 5,8,4,20. The anchor p has weight 12. The known set K fixes A,L,Y and three T; ten complete pair-A residual host rosters are prescribed. Exactly seventeen new T must be chosen. There are 109 vector three-space hosts, 37 through p, 10 pair-A, 40 single-A (eight through each A), and 22 no-A. Every residual host has four positive shorts; shorts are a cap, and every nonshort has a unique owner. Every nonanchor short belongs to one anchor host.

Let H0 be the union of the ten fixed hosts, F the union of their nonshorts and all A-K secant endpoints, C the union of all K-pair secant endpoints, and e(x,y) the two projective nonshorts [x+y],[x-y]. A possible p avoids K,H0,C, and the union P0 of e(p,x) for x in K must avoid F,H0. An additional T t avoids K,H0,C,p,P0; its E(t)=union of e(a,t) over a in A avoids F,H0,P0; e(p,t) avoids F,H0,K. These necessary conditions give the exact finite candidate pool in the relaxation. For each actual t its footprint R(t)={t} union E(t) union e(p,t) has thirteen points. Two actual new T have disjoint footprints: coincident secants with a common short violate cap, anchor/residual ownership cannot coincide, and collision of distinct A-secants forces the already fixed pair-A host to contain a new T. Thus for each physical projective point x, the number of selected t for which x belongs to R(t) is at most one.

## Every hyperplane gives both an upper and a lower count

For any projective hyperplane D, put alpha=|A intersect D|, n=|new T intersect D|, and h the number of contained hosts. Counting host incidences gives h=(W_D-24)/3, with W_D the complete weight sum in D. In fact 109*4+9h=364+3W_D. In each calculation W_D is the known weight in D, including p if present, plus 3n. All contained fixed pair-A hosts are already known; let their count be f_D.

For each a in A put s_a equal to the number of known non-A positives in D not already assigned to its fixed pair hosts, plus n. If a is in D, its eight single-A hosts partition these s_a incidences; a contained host contributes three and a crossing host at most one (its line intersection contains a). Thus its contained count lies in [max(0,ceil((s_a-8)/2)),min(8,floor(s_a/3))]. If a is outside D, all eight cross and each contributes at most two inside non-A shorts; s_a<=16 and its contained count is zero. A no-A host has no L, each Y has one such residual incidence, and a known T has 4+q where q is its fixed pair-host multiplicity. Put s0 equal to the known no-A incidence sum in D plus 4n. The 22 no-A hosts give a contained interval [max(0,ceil((s0-44)/2)),min(22,floor(s0/4))], because crossing hosts contribute at most two and contained ones four.

If p is outside D, no anchor host is contained. Otherwise in V/<p> the 37 anchor hosts are disjoint projective lines, each contributing one point to D/<p> or four if contained. D/<p> has 121 points. Every residual nonshort projects outside these lines; each quotient point has just three projective lifts off p. Let b0 be the size of the projection of F intersect D. Each new T inside D contributes exactly 2*alpha compulsory A-secants inside D, each exterior new T exactly 5-alpha. These endpoints are all distinct and avoid F by the cap and fixed-pair ownership argument. Hence at least

    b_min = max(b0, ceil((|F intersect D| + 2*alpha*n + (5-alpha)*(17-n))/3))

quotient points in D/<p> must avoid anchor lines. Consequently b_min<=84 and the anchor contained count is at most floor((84-b_min)/3). This bound does not depend on the choice of new T inside D, only n. Combining all kind intervals with the exact h and f_D yields necessary allowed integers n in 0..17, further restricted by candidate counts inside and outside D. Retain their minimum l_D and maximum u_D. For each actual selection of seventeen T,

    sum_{t in D} X_t <= u_D,
    sum_{t outside D} X_t <= 17-l_D,
    sum_{t: x in R(t)} X_t <= 1.

Here X_t is the selection indicator. All coefficients are nonnegative and every RHS is an integer. The second inequality uses the exact total seventeen, not an assumption that the relaxation itself selects seventeen.

## Exact finite contradiction certificates

Let M and b stack these 3279 resource/inside/outside inequalities in that order. The rows in each block follow increasing normalized projective labels. A certificate is a positive integer den and nonnegative integer weights y for rows such that each candidate column has weighted coverage at least den and sum_i y_i b_i < 17*den. Any actual selection X of seventeen points would satisfy

    17*den <= y^T M X <= y^T b < 17*den,

an immediate contradiction over the integers. The numerical LP is only a *discovery method* for the weights: round nonnegative dual weights upward at scale one million, then test coverage and cost exactly. No numerical solver decision, infeasibility tolerance, clique heuristic, or unchecked floating point assertion is used in the proof. The independently implemented verifier reconstructs candidate labels, full projective spans, secants, hyperplane memberships, every needed count bound and every weighted column using literal ternary arithmetic, Python sets and exact integers. It also enumerates all possible anchors independently. It needs neither NumPy nor SciPy.

## Executed checkpoint

All 50 possible anchors of zero-based representative 0 have integer certificates, so representative 0 is entirely excluded. Ten further anchors in representative 1 also have certificates. None of these sixty is among the six earlier excluded anchors. The worst cost in the sixty records is 16971636 at denominator 1000000, strictly below 17000000. The minimum weighted candidate coverage across the entire receipt is at least 1000000. The independent run has exit status zero. Thus at most 28 of the original 29 pair-host representatives remain, and at most 888 of the earlier 954 anchor cases remain after the six older and sixty new exclusions. These counts are conditional on the pinned histogram/model, not on the unrestricted registered geometry problem.

The initial exploratory solver run hit its wall-clock limit after 63 records; the 60 exclusions were individually archived and verified. One additional tested row-1 anchor (1207) survived the relaxation, which is not an existence witness. Two previously excluded cases were encountered. Four initially generated certificates used previous masks; these four were regenerated *without* masks and independently replayed. The final 60 exact certificates have no mask dependency. Untested or LP-surviving cases remain open. No new signed Bose range was reserved; W124 is untouched. No new Lean check or upstream submission.

## Reproduction

Use Python 3.13.5, NumPy 2.3.5, SciPy 1.17.0. Copy the exact frozen four-classes.json above and `general_tight.py` from e7971f4782124bdc021e35519dba9f665e67c5bd (SHA256 3c889afad27588f547b5b0bf3884f4e0ee826b1c0950f200fff8bceb72a114b0). In an empty scratch directory, run `OPENBLAS_NUM_THREADS=1 python all_hyperplane_lp.py 0 2` to regenerate row 0 and continue row 1. Run `python verify_all_hyperplane_duals.py` on generated `cert-*.json` files. The certificate generator resumes from existing certificate files; the verifier checks every such file. It prints row anchor/certificate totals, then row, anchor, domain size, minimum weighted coverage and exact dual cost for each certificate. The 60-certificate archive is independently replayed as verified-60.log. It is possible that a different numerical solver version finds different valid integer certificates; check those integers, not the printed optimum. The exact initial archive contains the actual generated certificates, which have individually listed SHA256 digests. The generator and verifier source bytes are pinned by their Git blob SHA values and hashes.
