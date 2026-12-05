# Cubic Bose blocks are robustly maximal in their cyclic group

Let $A=\theta+\mathbb F_q\subset G=\mathbb F_{q^3}^\times$ in the notation of BoseFourVertexShiftSpectrum.md. Write $S=AA$ and let $q>9$. The exact four-vertex support is
$$S/S=G\setminus(\mathbb F_q^\times\setminus\{1\}).$$
Indeed nonidentity scalars cannot occur, old single ratios give $q$ records, and all other nonscalar multipliers have positive counts. In both characteristics the nongap count is at least $L=(q-2\sqrt q-3)/4>0$; the exceptional binary values $q/2,q/4$ satisfy the same lower bound.

Every $x\in G\setminus A$ is excluded from a $B_3$ extension of $A$. More strongly, take any $T\subseteq A$ of size $d$, put $B=A\setminus T$, and suppose
$$q-d>3,\qquad 2d<L.$$
Then every cyclic $B_3$ subset of $G$ that contains $B$ is a subset of $A$. In particular $A$ is the unique maximal completion of $B$ in this ambient group. The number of distinct witnesses for each external $x$, expressed as an unordered three-term product of surviving vertices equal to $x$ times an unordered pair of surviving vertices, is at least
$$\frac{(q-d-3)(L-2d)}{3}.$$
A witness is counted once for each pair of multisets, and the external entry makes equality of the two three-element multisets impossible.

To prove this, select a surviving $b$ and seek $p_+,p_-\in BB$ with $p_+/p_-=x/b$. At most one $b\in A$ has $x/b$ scalar, since two distinct Bose vertices never have scalar ratio by linear independence of $1,\theta$. At most two $b\in A$ have $x/b$ a single Bose ratio. Indeed that would give $x=bu/v$ with $b,u,v\in A$; $v\notin\{b,u\}$ because $x\notin A$. Proper signed triples giving the same $x$ are unique up to interchanging $b,u$: compare the two positive triple products after multiplying by the two negative entries, use $B_3$, recover the negative entry and cancel. There are thus at least $q-d-3$ usable surviving choices of $b$.

For every usable $b$, $\lambda=x/b$ is a nonscalar, nonidentity nongap, so there are at least $L$ comparisons before deleting $T$. Any vertex can occur in at most one positive pair and at most one negative pair across those comparisons. For example, if two positive pairs share a vertex, cancel it after comparing their common shift. The remaining old positive vertex cannot appear in its own negative pair (otherwise $\lambda$ would be a single ratio), so triple uniqueness identifies the two full rows. The negative side follows by inversion. Consequently at most $2d$ comparisons use any deleted vertex. Each surviving comparison gives $bp_+=xp_-$. Over all usable $b$, each pair of product multisets is counted at most three times, since its three-term old side has only three entries that could be distinguished as $b$. The bound follows. The threshold allows deletion of any fixed fraction strictly below $1/8$ once $q$ is sufficiently large. No asymptotic random-deletion hypothesis is used.

## Distinct external witnesses with disjoint old supports

The five old vertices in a witness can all be required to be distinct. In odd characteristic each orientation has at most two doubled-pair rows at a nongap. In characteristic two each orientation has at most one such row when the multiplier is outside the all-double cases. For any fixed external $x$, at most two additional choices of $b$ enter those exceptional families. For an all-source-double multiplier write $x=(\theta+b_0)(1+c(\theta+\tau))$, $c\ne0$, where $b=\theta+b_0$ and $\tau=\pi(\theta^3)$. The $\theta^2$ coefficient fixes $c$ and the $\theta$ coefficient then fixes $b_0$. For the inverse family the possible $b$ lie on the affine line $x+F x(\theta+\tau)$, whose intersection with $\theta+F$ has at most one point: equality of the lines would put $x$ itself in $A$.

After excluding these two choices when needed, at most four records at a fixed usable $b$ have an internal double on either side. The positive and negative pair of any one record are disjoint by the nongap property. At most two additional records use the distinguished vertex $b$ anywhere in either pair, by same-side disjointness. Thus at least
$\frac{(q-d-5)(L-2d-6)}3$
unordered witnesses have all five old entries pairwise distinct whenever the factors are positive. Every such witness gives two disjoint triples of distinct vertices in $B\cup\{x\}$. The deletion obstruction therefore applies even to extensions required only to avoid equality between sums of two disjoint triples of distinct elements.

Greedy deletion of the five old vertices of a witness and repetition gives at least $q/40-O(\sqrt q)$ pairwise disjoint sets of five old witnesses for *each* external $x$. More precisely the procedure can take a new step after $j$ previous witnesses provided $q-5j>5$ and $10j+6<L$. The external $x$ may also be chosen anew at each step: any list of external residues of the permitted length can be assigned witnesses with pairwise disjoint old supports. Only their old supports are required to be disjoint when the same external residue is repeated.

## Consequences for ordinary lifts

If an integer $B_3$ construction also requires its reductions modulo $q^3-1$ to be $B_3$, a layer containing all but $d$ of a translated Bose block (or its image under a cyclic group automorphism) can only add missing residues of that same block under the displayed threshold. This follows by translation and automorphism invariance of three-sum equality and the bound just proved.

Without a modular uniqueness hypothesis there is still an exact ordinary support conclusion. Pick one integer lift in an interval of length $K(q^3-1)$ for every surviving Bose residue, with $K\ge1$. For every residue external to the original block there is an actual integer in that residue class representable as three lifted vertices minus two lifted vertices. All representatives lie in one interval of length at most $5K(q^3-1)$. Hence some individual integer in each external residue is excluded with at least $(q-d-3)(L-2d)/(3(\lfloor5K\rfloor+1))$ unordered witness pairs. Lifts not selected by these witnesses can have different ordinary behavior. The unrestricted Erdős 41 question concerns ordinary sets and remains open.
