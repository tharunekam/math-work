# Source-local headers for the hard five-phase flat schedule

## Statement

In the finite synchronous model, suppose the three first-cut gap words have a common hard signature: maximum 3, first and last heights 1, a height 2 before the first 3 and another 2 after the last 3, and agreement on whether 3 occurs at least twice. Let every second-cut profile be flat at the same h, with h=1 or 2. No two lengths need be equal.

The three **entire nested reader plans** of the five-phase construction can be specified as follows. Every A header depends only on the Architect quotas of the current physical node, plus its role in the already-fixed parent header. B's first nonlocal selectors depend only on the AB-X word after the flat AB-Y quota becomes visible. C's nonlocal selectors depend only on AC-X and BC-X after both of its flat right quotas become visible. Thus the full-profile finite scheduling argument has an explicit plan compatible with the information available at these header commitments. This does not identify a forced flat strategy, provide a checked three-level control-shape theorem, or finish an online game without proving the residual playback/finish invariant.

Use F,S,T for first-reader only, second-reader only, and both readers of one physical vertex. A reader switch at an internal node is **not** a game turn cut; only retained marked leaves generate cuts. Below a sole-reader child, every marked descendant bears that sole reader; the physical unmarked children remain part of the script. The formulas specify the reader tags of marked children, not the physical indices or total arities, which are supplied by the actual shared-header allocation lemma. For a shared node let n,m denote its projections' current positive quotas. Powers are repetitions; a zero exponent means no child.

## A: no lookahead at any header

A reads AB as F and AC as S. Call an endpoint glue FS if the last F mark is the first S mark; SF is the reverse. Its root tag and every shared descendant use respectively

- FS: F^(n−1) T S^(m−1), with the shared child again FS;
- SF: S^(m−1) T F^(n−1), with the shared child again SF.

For a leaf header the recursive label on T terminates. The entire root uses the following table. Child role names specify what to do only upon entering that child, after its own quotas are supplied.

| Current node and role | Reader word | Roles of shared children in order |
| --- | --- | --- |
| Root, one 3 in each X (n=m=2) | T T | Initial, SingleTail |
| Root, multiple 3s in each X (n,m≥3) | T F^(n−3) T S^(m−3) T | Initial, FS, SF |
| Initial shared superblock (n,m≥2 marked blocks) | T S^(m−2) T F^(n−2) | Double, SF |
| SingleTail shared superblock (n,m≥2 marked blocks) | F^(n−2) T S^(m−2) T | FS, SF |
| Double, the first shared block (n,m≥2 marked leaves) | T F^(n−2) T S^(m−2) | terminal leaf tags |
| Other shared superblock or block | FS or SF as specified above | same endpoint glue recursively |

**Proof.** Let a be the first 2 of AB-X, q the first 3 of AC-X, and s the last 3 of AB-X if there are multiple 3s, otherwise the last 2 after its unique 3. The shared leaf ranks of the five phases are (0,0), (a,1), (a+1,q), (s,q+1), and (s+1,N_AC), using zero-based left leaf ranks and N_AC X-gaps. The first two shared leaves are in the first marked block on both sides; the second is F's last leaf there and S's second leaf there, giving Double. The third is F's first leaf of its second marked block and S's last leaf of its first marked superblock. This gives the second shared block of Initial with role SF; all S blocks between its first and last are S-only, followed by the remaining F blocks.

With multiple 3s, the fourth shared leaf is the F-last leaf of its penultimate marked superblock and the S-first leaf of its second marked superblock, giving FS. The fifth is F-first in its last marked superblock and S-last in its last marked superblock, giving SF. Intermediate whole superblocks on their respective sides are sole-reader as in the root table. With a unique 3 each stream instead has exactly two marked superblocks. The last marked superblock contains the fourth shared leaf at F-last of its penultimate block and S-first of its first block (FS); the fifth is F-first of its last block and S-last of its last block (SF). This gives SingleTail. Positivity and the two strict 2 witnesses ensure all subtractions in the table are valid. No position a,q,s or future arity must be supplied to A's allocator.

## B: infer AB's full finite word only at the right quota

B reads AB-Y as F and BC-X as S. Write N_AB for the number of F cut leaves and L for the current BC-block leaf count; the numbers a,s refer to AB-X, not BC-X.

For h=1, all F cuts occupy one block. On the root and on its last shared superblock, use S^(m−1)T; all earlier marked S children are exclusive. The last shared block has m=L≥2 since BC-X ends at height 1. When its leaf header opens, both N_AB and L are known. Its full leaf order is

    S^(L−2) F^a T F^(s−a−1) T F^(N_AB−s−1).

The two T leaves are BC's last two cuts paired with AB cuts numbered a,s. Earlier BC leaves of this block are S-only. The larger height of BC's penultimate gap, if present, is realized when entering the block: it does not create an unannounced extra mark.

For h=2 all F leaves lie in one superblock, one per marked F block. The root again uses S^(m−1)T. When the final shared superblock's block header opens, its flat F quota N_AB is known together with the number m≥2 of S blocks. Its block order is

    F^a T S^(m−2) F^(s−a−1) T F^(N_AB−s−1).

Both shared blocks have leaf order T S^(L−1); each F-marked block has one F leaf, paired to the first S leaf in that block. The first shared block contains BC's first leaf after its last height 3. The last shared block contains BC's first leaf after its last height 2. The intermediate BC blocks are S-only; the remaining F blocks on each side contain their unique F leaf.

In both cases the AB-Y quota reveals the bound N_AB on AB-X's gap-word length before the first index of the header requiring a,s. Thinning the AB residual at that point can fix its full bounded X word (or only the pair of needed indices). The other game need only preserve its prior win; in h=2 the S quota m at the shared superblock is already known. No earlier B header used a,s, required knowledge of the unbounded N_AB, or specified the physical leaf at which the later T cuts occur.

## C: two known quotas before the first Y cut

C reads AC-Y as F and BC-Y as S. Set N_AC,N_BC to the two quota counts. Both right games are flat at h: above level h all marked children can be aligned with a sole T header, and below it every marked child has one reader-marked path per active view. Thus the level-h central header specifies the complete C retained-leaf order. Define q=first 3 in AC-X. For h=1 set p=N_BC−2 and t=N_BC−1. For h=2 set p=last 3 in BC-X and t=last 2 in BC-X (necessarily after p). Then

    S^p T F^(q−1) S^(t−p−1) T F^(N_AC−q−1) S^(N_BC−t−1).

The two shared leaves are AC_0=BC_p and AC_q=BC_t. Both left words have finite known lengths after the exact right quotas are revealed. Consequently the two independent local predictions for q and p,t can be made at that time; `W19PredictedHeader.predictBeforeSharedHeader` permits every later reader word with the specified counts. There is no dependence on a or s, which may only be known later in B's game.

## Visibility order and remaining actual-game work

The hard schedule starts with both first cuts at A's first leaf; A's allocation through that leaf uses only the first column of its table. B acquires both turns and can fill the physical plain prefixes up to its first BC leaf while AB reads no cut. The hard signature guarantees at least two BC marked superblocks: the first BC leaf is **before** B's final shared superblock, so B has not yet had to predict a,s. Its first BC cut gives C both right turns. C can now descend its common unary ancestors, reveal both right quotas and fix q,p,t. During the BC prefix, B eventually enters its last shared branch (superblock for h=2, block for h=1), can reveal N_AB and fix a,s before allocating the indicated header. At this point there are fixed full X words for all three pairs if desired, and all earlier commitment formulas hold for every completion with the promised signature. Later A headers can use the table directly.

This establishes **header availability and compatibility** at every marked level of this particular conditional construction. To obtain an actual triangle still requires an H3 three-residual invariant proving that every physical Builder operation has both active turn permissions, the appropriate plain prefixes can be consumed and mandatory leaf cuts handed off, predictions preserve the recorded-history payoffs, and terminal plain suffixes produce the same completed endpoint in both games. The accepted 591 source proves analogous primitives at height two, not this H3 theorem. In particular a projection whose marked leaves end is not necessarily a finished script. Nor has an arbitrary winning inside strategy been shown to have flat Y.

`hard_causal_headers.py` constructs A's words from public node roles and current local quotas and computes B/C's described formulas. It independently reconstructs the physical reader tree of each vertex from the exact common event levels and masks emitted by `coherent_flat_three.py`, then compares the nested lists exactly. Four designed asymmetric triples (both maximum multiplicities, heights 1 and 2, up to 48 gaps) give eight structural comparisons, not an exhaustive proof. The ordinal theorem does not depend on these finite checks.
