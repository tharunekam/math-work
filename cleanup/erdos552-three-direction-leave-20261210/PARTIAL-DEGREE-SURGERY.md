# Partial-degree odd polarity surgery: optimal label matching and deletion bounds

Generation 34, disjoint W9061569/W103 forbidden-order support. Extends the previous odd-field polarity surgery; classical affine polarity graph attribution retained. All bounds are for this specific surgery, not general C4-free graph obstructions.

Let F have odd order Q and let w satisfy w²-w+1=0. For a symmetric deletion set D=-D write r=|D|, S=(D-D) minus {0}, and B=|S ∩ (-F*²)|. A nonzero label a is bad exactly when -a² lies in S. There are precisely 2B bad labels. The generation-33 repair theorem applies to any even number k of good labels matched along multiplication by w.

## Exact capacity of the label-pair construction

In characteristic other than 3, w has order 6 and w³=-1. Partition F* into six-cycles (a,wa,...,w⁵a). Goodness is invariant under a→-a, so each cycle has 0, 2, 4 or 6 good vertices. Six good vertices give three pairs. Four good vertices form two disjoint adjacent pairs (remove the opposite bad vertices). Two good vertices are opposite and cannot be matched along the cycle. Zero give no pairs. These are exact maximum matchings on each induced cycle. Thus if n_j counts cycles with j bad *antipodal pairs*, j=0,1,2,3, the exact number of usable labels is

    K = 6 n_0 + 4 n_1 = Q-1 - 2 n_1 - 6 n_2 - 6 n_3.

Here B=n_1+2n_2+3n_3, since every square value -a² corresponds to one antipodal pair. Hence K≥Q-1-3B. Every even k≤K is obtainable by taking k/2 of the matched pairs. In characteristic 3, w=-1 and the exact usable count is Q-1-2B instead. No assertion is made about repairs using other types of edges.

## Uniform extension by an arithmetic progression

Let p be the characteristic. For any 1≤r≤p choose the symmetric progression D={ (i-(r-1)/2) : 0≤i<r } in the prime subfield (division by 2 in F). Its elements are distinct, and S has at most 2(r-1) elements. If alpha is any nonsquare, multiplication by alpha interchanges the two nonzero square classes, so one of D and alpha D has B≤r-1. Both sets are symmetric. Therefore for odd fields possessing w, and even 2≤k≤Q-1, every order

    (k+1)Q - min(p, 1+floor((Q-1-k)/3)) ≤ N ≤ (k+1)Q

is attainable by the previous repair construction (r=0 uses the unmodified full fibers). In characteristic 3 one may replace 3 by 2. For k≥4 and k≤Q-3 concatenate with the earlier unrestricted odd-field interval through Q². This is a guaranteed extension in nonsquare fields as well, unlike the square-subfield construction. It improves the crude bound 4(r-1) for deleted labels to 3(r-1) (or 2(r-1) in characteristic 3). It does not supersede the square-field bound wherever that is stronger.

## Upper bound on deletion size at partial base degree

For Q≡1 mod 4, let χ be the quadratic character extended by χ(0)=0 and A the real matrix indexed by F with A_xy=χ(x-y). It is symmetric, has row sums zero and A²=QI-J. Indeed for distinct x,y the sum over z of χ(x-z)χ(y-z) is -1: for z≠y the ratio (x-z)/(y-z) bijects onto F minus {1}, and the character product equals the character of that ratio. On the diagonal the sum is Q-1.

Let v be the indicator of D and v0=v-(r/Q)1. Then A v=A v0, ||A v0||²=Q||v0||², and Cauchy-Schwarz gives |v^T A v|≤sqrt(Q)(r-r²/Q). Since -1 is square, the B bad difference values are the square differences. Each value is realized by at most r ordered pairs, so v^T A v≤2Br-r(r-1). For r>0, combine and divide by r:

    r-1-2B ≤ sqrt(Q)(1-r/Q).
    r ≤ sqrt(Q) + 2B sqrt(Q)/(sqrt(Q)+1).

Any feasible k-label repair must omit all 2B bad labels, so 2B≤Q-1-k. Consequently every deletion set for this surgery satisfies

    r ≤ sqrt(Q) + (Q-1-k) sqrt(Q)/(sqrt(Q)+1).

At full degree this recovers the sharp square-root bound of generation 33. For Q≡3 mod 4 and prime Q=p, symmetry of S pairs the two square classes, so 2B=|S|. Cauchy-Davenport on D-D gives 2B≥min(2r-2,p-1). For k≥2, 2B≤p-1-k<p-1, hence r≤B+1≤1+(p-1-k)/2. These are necessary conditions for the stated surgery only; they do not imply missing orders in arbitrary graphs.

## Exact regression

The committed standalone JS verifier enumerates every symmetric subset in prime fields 7,13,19,31, brute-forces all subsets of the six cyclic edges for each label orbit, verifies the exact matching and the 3B bound, checks character correlations and the squared spectral inequality (where symmetric), tests every progression size and constructs the corrected graph for all available even degrees ≥4. It checks actual adjacency, degrees, and uniqueness of all unordered neighbor pairs across vertices. All assertions passed: 66,704 symmetric sets, 331,024 orbit checks, 70 progression checks, 1,540 character correlations, 127 spectral checks, 147 graphs, 47,845 vertices and 6,491,348 wedges. General finite-field claims follow from the written proof, not the finite regression. Independent owner review and full graph-level Lean assembly are outstanding.
