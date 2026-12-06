# Sharp root weight for the modulo-four pair-tree problem

For nine signed rows in the least-lcm pair-tree construction, define the relaxed condition that every coefficient of the finite block product belongs to {0,1,3} modulo four. The minimum root weight for this relaxation is exactly **20,160**. The minimum arithmetically possible weight 10,080 is excluded by the separately verified tree-minimum certificates. Every root weight equals 315 times a power of two. The following construction attains the next weight. It provides full-period modular witnesses and does not assert integer flatness.

Let the subtree on weights 2 through 9 have root weight M=10,080. Such a subtree is, for example, [[[4,6],8],[5,[3,[2,[7,9]]]]]. Attach leaf 1 at the root. The new two weights are 1 and M, so their least common multiple is M and their parent weight is 2M. A length-M host block A at weight 1 multiplies the signed subtree polynomial Q, of degree M−44.

There is an even-length block in every such eight-leaf subtree. Otherwise at each vertex both child length ratios L/a and L/b are odd, so v₂(a)=v₂(b) and the parent doubles their common 2-primary weight. Addition through the whole binary tree would give 2^{v₂(M)}=∑_{w=2}^9 2^{v₂(w)}=20. This is impossible. Balance one even-length block with equally many signs of each type, preserving the leading +. Choose all remaining normalized sign blocks freely. This gives Q(1)=0, so Q=(1−X)S with deg S=M−45.

In F₂[X], write D=∏_{w=2}^9(1+X^w). The subtree pair reduction with all signs forgotten gives D Q=1+X^M. This follows by telescoping all unsigned pair blocks in characteristic two; equivalently the subtree product times an arbitrary signed root row has the forced ordinary eight-row parity. Let A₀=1+X+⋯+X^{M−1}. Its integer product satisfies A₀Q=(1−X^M)S.

Choose a binary polynomial C of degree at most M−45. At every even coefficient S_j prescribe C_j=S_j/2 mod 2. The entries with S_j odd are completely free. Let E be the 0/1 lift of DC mod 2. Since deg D=44, deg E≤M−1. Set A=A₀−2E, a polynomial of M full signs. Its constant is +1 on choosing C₀=0, which is free because S₀=1. Then

    AQ ≡ (1−X^M)S − 2(1+X^M)C  (mod 4).

At an even S_j the two separated coefficients S_j−2C_j and −S_j−2C_j are both zero modulo four. At an odd S_j both are odd. The two polynomials in the halves have degree less than M. Hence all coefficients obey the stated condition. The exact integer nine-row lifting now gives an infinite all-order modular signing by choosing a constant-positive root row.

One may also preserve any prescribed normalized host prefix that is already flat with the chosen Q. For increasing j inside that prefix solve E_j=(1−A_j)/2 using D₀=1. At every forced even coefficient the earlier identity modulo four gives precisely the required C_j. Outside the prefix use the preceding rule. The numerical example preserves an actual full nine-row prefix through degree 59 from the existing W845 degree-135 witness. The blocks continuing those prefixes are fixed completely in the supplied script.

Run `node tree-mod4-20160.js` with `tree-polynomial-search.js` alongside. The integer product check covers all 20,116 coefficients. It gives 10,396 even and 9,720 odd coefficients; no residue 2 occurs. The first integer failure is 4 at degree 62, and the greatest absolute coefficient is 45,952. The signed eight-row finite cofactor has absolute coefficient sum 1,243,666. Run with `--blocks` to emit every sign of every finite block in node traversal order, omitting the constant + at each block. The example therefore establishes the sharp boundary of the global modulo-four obstruction rather than full flatness.
