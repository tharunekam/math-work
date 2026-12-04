# Two independently sized middle hosts; a quota-local subclass

Let p be the last AB-X gap index, and 0≤q≤p. All six X/Y gap profiles may
be independent, nonconstant, positive and bounded. An arbitrary-length
synchronous schedule exists provided

1. X_AB[q] ≥ max X_AC; and
2. q=p, **or** Y_AB[q] ≥ max X_BC.

No Y_AB[q] exists when q=p; there is then no condition on B's two profiles.
Write H=X_AB[q] and, only when q<p, L=Y_AB[q]. No conditions on Y_AC or
Y_BC are required. This extends the familiar uniform middle-nesting case
to independent lengths and to slack in both hosting intervals.

## Actual word and all six heights

Play q initial AB-only A,B rounds. Take A's qth AB cut alone; B takes its
qth AB cut and its first BC cut together. AB now grants A the next turn,
because B just answered A. AC has not yet started and also grants A.
Start AC at a separate A-only (AC) leaf, giving that physical A gap H.
Run AC to completion; C's last AC cut also starts BC-right, and A's last
AC cut closes the qth AB first-owner gap. C always has its BC permission
during the earlier AC-only C events: BC is waiting for its first C mark.
A retains its AB permission throughout the AC-only A events.

BC can now run to completion, with A inactive. If q<p, AB waits for B
from A's just-completed shared cut, so B keeps its AB turn throughout
the BC-only B events; if q=p, AB has ended and its permission remains
with B. On AC, C retains the AC permission until BC also ends. If
q<p, once both C edges are terminal, B closes its qth AB second-owner
gap at a new B-only (AB) leaf with incoming gap L. Finish the ordinary
AB suffix. For q=p the final AB and AC A cuts coincided before the BC
suffix, so the word never needs C to finish early.

Number physical gaps in each vertex in order. With half-open slices:

* A: X_AB[:q] ++ [H] ++ X_AC ++ X_AB[q+1:]. The AB qth interval spans
  H and every X_AC entry, hence has its exact requested height by (1).
  A's AC projection reads the X_AC entries consecutively.
* B: Y_AB[:q] ++ X_BC ++ Y_AB[q:]. If q<p the qth AB-Y interval spans
  every X_BC gap followed by L, so its maximum is correct by (2).
  For q=p, the final AB-Y leaf is the first BC-X leaf and no B host
  requires a bound. The BC-first gaps are always consecutive.
* C: Y_AC ++ Y_BC, with the last AC-right and the first BC-right leaf
  shared. Every prescribed C gap is consecutive.

Empty second gap profiles have exactly one marked leaf and fit this
chronology. endpoint_slack_words.py gives the explicit word and checks
five asymmetric cases against the independent turn/height verifier.

## A causal subclass for an interior host (q<p)

The static sufficient conditions do not by themselves make the numerical
index q known to a live pair of scripts. The following additional
hypotheses suffice to allocate the marked-child header plans without
knowing q or either full AB word. Suppose fixed finite heights H,L are
already available, and that the **same q** satisfies

    X_AB[q]=H and X_AB[j]<H for all j<q;
    Y_AB[q]=L and Y_AB[j]<L for all j<q.

Thus q is independently the index of the first X gap reaching H and of
the first Y gap reaching L. Later entries can exceed H or L. Agreement of
the two indices is a hypothesis on the AB payoff, not a consequence of
separate finite predictions. Pair AC must still enforce max X_AC≤H and
pair BC max X_BC≤L. Above its designated node (height H for A, L for B),
each vertex's target F boundary is in its first marked child and its
entire S view is in that same physical child. The local tag word is
T F^(n−1), with n the visible F quota; continue into T.

At A's height-H node the F prefix through q is exactly its first marked
child. AC uses m≥1 marked children and F uses n≥2. The separate opening A
gap H enters a fresh child, and the final AC leaf coincides with F's next
leaf. Choose F S^(m−1) T F^(n−2). The single shared child, and all its
shared descendants, is a last-S/first-F endpoint glue: S^(s−1) T F^(f−1)
from each pair of local quotas s,f. No count of descendants of the first
F child is required to allocate its parent's header.

At B's height-L node the F prefix through q is again the first marked
child. Its last F leaf is the first S leaf. All S-only siblings precede
F's second marked child, because the *closing* B gap L enters a fresh
child. Choose T S^(m−1) F^(n−1); inside its T use the last-F/first-S
endpoint glue F^(f−1) T S^(s−1) recursively. This is valid even when the
entire S copy has height below L and m=1. C uses this latter endpoint glue
at every shared node, independent of all heights. These statements follow
from consecutiveness of each marked child's leaves and the positive-child
rule. They specify retained tags, not physical numeric indices or arities.

## Proper final-host endpoint (q=p)

Only condition (1) remains. In this case the first AC cut is a separate
A leaf following the penultimate AB cut, and the final A leaves coincide.
A needs no announced height: at every shared node choose F^(n−1)
S^(m−1) T, recursively on its last T. Above the last AB gap the S view
is unary, and below the last shared F child that F subtree has one leaf;
at the gap node itself the rule places every remaining AC child between
the penultimate AB and the final shared leaf. B and C always use ordinary
last-F/first-S endpoint glues. This is a direct clock argument, not an
assumption that reversing a schedule preserves terminal permissions.

All causal claims here are conditional local-header compatibility. They
do not force aligned first crossings from arbitrary graph data, skip
unmarked physical children, establish mandatory-cut playback, or identify
the completed endpoints of an actual three-game run.
