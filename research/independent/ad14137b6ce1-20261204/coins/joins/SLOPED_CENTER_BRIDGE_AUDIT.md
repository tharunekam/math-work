# Independent review of the slope bridge for aligned centers

Root reviewed the arbitrary-center deduction in BRIDGE_CENTER_DIFFERENCES.md.
The accompanying recurrence replay uses the independent spare-indexed arrays
from audit_first_bridge.py, with the new capacity computed directly from the
15/4 threshold. It does not call the original bit-mask transition program.
The recurrent profiles agree in both terminal policies, including the odd
last-digit test at every preperiod and periodic state.

For centers C0,C1>=B differing by dQ, take d=2^v u and U=2^L for the odd
part's bit length. Since l<s, U*2^v*Q<B; these are dyadic powers, so twice
the terminal smaller power is at most B. The first terminal augmentation
therefore uses the global rank-one argument. All subsequent guards use
dimension s-l+D_q, at least the actual normalized local requirement.
Both payments are distinct because each has its own sole term at least B;
every added binary term is below B. Only the designated longer or tied
payment must be optimal.

The mask bounds N<U/2 and P<3U/2 follow from the permitted top states:
ordinary leading +1 with no terminal, or a terminal +U and zero ordinary
leading digit. They bound every tested start by the larger center plus
3*2^l*Q/2. The finite stage separately charges W+2^h grid steps, so the
smaller-height reserve in the verifier has the required remaining room.
The strict inequality l<ceil(15h/4)-5 excludes a test of rank h; all guarded
tests are at lower heights. The cases q=1,2 use their global lemmas.

The profile clipping and dominance direction are the same conservative
witness rules already audited for the original one-sided bridge. The new
capacity increments repeat every fifteen depths after the stated prologue.
The replay supplies the missing independent check of this optional slope;
the full root and its Lean assembly remain open.
