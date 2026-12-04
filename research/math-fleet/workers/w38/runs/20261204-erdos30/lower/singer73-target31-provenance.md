# Algebraic destination of the q=8 compression witness

The earlier compression of the nine-mark q=8 parent modulo 73 produced

    B={0,4,6,9,16,17}.

This set is itself a perfect difference set modulo 31: its thirty ordered
nonzero differences represent all residues 1,...,30 exactly once. More
precisely, with the q=5 Singer-family representative

    D_5={0,1,3,8,12,18},

one has B=16D_5 modulo 31. In increasing order B has cyclic gaps
(4,2,3,7,1,14). Cutting its largest gap, of length 14, gives integer span 17.

Thus the finite q=8 compression escapes that parent's affine family into a
largest-gap cut of a different Singer order, q=5. The compressed circumference
18 in the q=8 construction retains an outer gap of length 1; it is distinct
from the target's independent cyclic perfect-difference modulus 31.

`verify_singer73_target31.py` checks both perfect-difference sets, the affine
identification, and every ordered target difference using exact integers. This
records finite provenance only. It supplies neither a new dense Sidon family
nor a general procedure for compressing one Singer order into another.
