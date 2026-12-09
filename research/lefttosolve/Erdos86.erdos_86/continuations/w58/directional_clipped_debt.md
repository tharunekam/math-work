# Directional triangular debt and Dirichlet energy for adaptive parity replacements

Status: written finite theorem with exact rational replay. This is a scale-relative necessary condition, not a proof of the unrestricted density conjecture. It strengthens the L1 row alignment and the scalar transcript likelihood debt.

## 1. Local clipped optimizer

In a leaf of an admissible adaptive tree as in adaptive_transcript_debt.md, let a_i be the free-axis ambient-scaled signed edge surplus and Q_ij=lambda q_ij be the symmetric nonnegative ordered vacancy price matrix, with zero diagonal. Write b_i=sum_j Q_ij and let B be the common cap on the price of every deterministic repeated-leaf embedding. For any independent retention probabilities t_i in [0,1],

    Phi(t)=sum_i a_i t_i - sum_ij Q_ij t_i t_j <= B.

Put A=Phi(1/2), d=B-A>=0. The exact identity, for h_i=t_i-1/2, is

    Phi(t)-A = sum_i [(a_i-b_i)h_i-b_i h_i^2]
                      + (1/2) sum_ij Q_ij (h_i-h_j)^2.

Select t_i=clip(a_i/(2b_i),0,1) when b_i>0; for b_i=0 choose 1 if a_i>=0 and 0 otherwise. This is the exact maximizer of the separable part. Write H_i for its contribution and E_dir for the nonnegative last term (the weighted Dirichlet energy of the clipped optimizer). Hence d>=sum_i H_i+E_dir.

The following pointwise strengthening holds, with x_+=max(x,0), x_-=max(-x,0), and T(x,y)=(x-y)^2/(x+y) for nonnegative x,y with T(0,0)=0:

    4 H_i >= T((a_i)_+,b_i)+2(a_i)_-.                  (1)

Indeed, if a<=0 then H=b/4-a/2 and equality holds. If 0<=a<=2b and b>0 then H=(a-b)^2/(4b), which is at least T(a,b)/4. If a>=2b and a+b>0 then H=a/2-3b/4; multiplying (1) by a+b leaves a^2+ab-4b^2>=0, since a>=2b. The case a=b=0 is zero. These cases also cover b=0. It follows that

    sum_i T((a_i)_+,b_i) + 2 sum_i (a_i)_- + 4 E_dir <=4d.     (2)

Unlike a single global sign test, this charges the vacancy marginal at each poorly aligned axis at its own scale, and charges differences of its clipped optimum across vacant direction pairs. In particular the vacancy price mass on axes with nonpositive conditional surplus is at most 4d, since T(0,b)=b there. For any 0<tau<=1, the mass on axes with a_+ <= (1-tau)b is at most 8d/tau^2 (T>=tau^2 b/2); the mass with a_+ >= (1+tau)b is at most 12d/tau^2 (T>=tau^2 b/3, using monotonicity in a/b above one). Thus a fixed fractional mismatch on a set of positive vacancy-biased mass incurs a fixed relative debt, even when individual row masses are highly nonuniform.

## 2. Full adaptive joint law, including queried directions

Use delta>0, v>0, lambda=delta/v, B, theta=4B/delta-1, leaf weights w_L and free-axis vacancy removal fraction r from adaptive_transcript_debt.md. Let a_i^all be the conditional ambient-scaled signed surplus on every axis, including queried axes; let b_i^all=lambda sum_j q_ij^all be the full rooted vacancy price marginal. For free i, a_i=a_i^all and b_i<=b_i^all. Extend a_i,b_i by zero on queried axes. Define A_R^+ and A_R^- as the leaf-weighted sums of (a_i^all)_+ and (a_i^all)_- over queried axes; thus signed removed surplus is A_R^+-A_R^- and A_R^+ + A_R^- <= k/(2n) for mean query count k. The total increase of the b-mass when restoring the full pair law is lambda v r=delta r.

For x,y,s>=0, T(x+s,y)<=T(x,y)+s, and symmetrically in y. This follows by writing T=x+y-4xy/(x+y), since xy/(x+y) increases in either argument (including at zero by continuity). Thus restoring a^all and b^all adds at most A_R^+ + delta r to the leaf-weighted T-sum, and adds 2 A_R^- to twice the negative surplus. The exact leaf debt budget is

    4 E d = delta theta + 2(A_R^+-A_R^-) - delta r.

Consequently the removal terms cancel with their signs intact:

    E sum_i T((a_i^all)_+, b_i^all)
      + 2 E sum_i (a_i^all)_- + 4 E E_dir
       <= delta theta + 3 A_R^+
       <= delta [theta+3k/(2n delta)].                       (3)

There is no cost proportional to k/(n v). If queried rows have no positive conditional surplus, restoring all axes in (3) costs nothing. The Dirichlet term refers only to the free vacancy pairs inside each leaf, as its optimizer was constructed on those axes.

Define measures on (transcript,axis): P_+(L,i)=w_L (a_i^all)_+/delta, Q(L,i)=w_L b_i^all/delta. Q is the law of the transcript and first axis of the hidden geometric vacancy; it is a probability measure. P_+ has total mass 1+N with N=E sum_i (a_i^all)_-/delta. By homogeneity of T, if e=theta+3k/(2n delta), (3) gives

    D(P_+,Q)+2N+4 E E_dir/delta <= e,

where D=sum T. In particular Q places at most e mass on (L,i) with nonpositive signed posterior surplus. For every subset of the joint space, Cauchy gives (P_+(S)-Q(S))^2 <= D(P_+,Q)(P_+(S)+Q(S)); this includes events with very small ordinary positive-surplus mass. The normalized positive-surplus law P=P_+/(1+N) satisfies TV(P,Q)<= (sqrt((2+N)D)+N)/2 by Cauchy and the triangle inequality, with N<=e/2. These conclusions extend to independent randomized trees by treating the seed as part of the transcript.

Thus a common adaptive transcript with o(n delta) expected coordinate queries cannot identify a fixed positive vacancy-biased mass of directions with nonpositive conditional surplus, or with persistent relative mismatch, in a ratio-optimal sequence. It also forces the weighted energy of the clipped directional predictor to vanish relative to delta. The proof does not give a low-query geometric predictor, nor exclude diffuse couplings. The rooted pair conditioned on its actual full vertex need not satisfy these constraints when the query cost is linear. CofinalSparseWitnesses remains open.

## 3. Exact replay

directional_clipped_debt_replay.js checks (1), the exact energy decomposition and the cap over every deterministic row subset for synthetic rational matrices and actual vacancy tables extracted from square-free Q3/Q4/Q5 graphs. It checks (3) on ordinary and variable-depth adaptive trees with a common cap over the root and repeated-leaf row-subset price expressions. The cap is computed from exact rational price tables; prior literal graph-embedding replays establish that these expressions are geometrically attainable. This replay does not independently reconstruct every embedded graph. The Q5 designated vacancy witness is included. No small-gap extremal graph, 683-edge Q8 witness, kernel-certified new theorem, or exact root proof is claimed.
