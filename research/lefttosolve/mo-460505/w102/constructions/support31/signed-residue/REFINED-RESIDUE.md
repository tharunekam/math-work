# Full weight-class residue enumerators and the anisotropic quotient

Conditional on the regular elementary-abelian F_3^7 translation model with (v,k,m)=(2187,3,27), and the established short-cap/host hypotheses. Use SIGNED-RESIDUE.md and its pinned replay. The unrestricted registered MO 460505 theorem is open. This independent coding-theoretic work does not change construction reservations.

## Refining the partition

Let R be the representative-column matrix on nonzero weight residues, with row code C of rank r and length t. D is the diagonal matrix of the residue signs, with b negative signs. As previously proved, C D is a subspace of the ordinary dual C^perp. Do not merge all weight classes of the same sign. Instead index the nonzero residue classes by their actual positive integer weight w_i, with multiplicities s_i. The ordinary dual's split enumerator B and the split enumerator A of C now refer to this finer partition. Multiplication by D preserves each of these individual class weights, so B_alpha >= A_alpha for every split type alpha.

For an ambient hyperplane count-vector x, put u_i=s_i-x_i on the residue classes. By the ordinary character-sum proof of the split MacWilliams transform,

    3^7 B_alpha = prod_i K_(alpha_i)(0;s_i) + 2 sum_x X_x prod_i K_(alpha_i)(u_i;s_i),
    3^7 A_alpha = 2*3^r sum_{x: u=alpha} X_x   (alpha != 0).

Here K is the ternary Krawtchouk polynomial defined in SIGNED-RESIDUE.md. Thus, for every |alpha|>=4, the following row is necessary:

    sum_x 2(3^r [u=alpha] - prod_i K_(alpha_i)(u_i;s_i)) X_x <= prod_i K_(alpha_i)(0;s_i).

This includes types where several actual weights share one sign; the earlier two-class rows are retained. Host columns in the new rows are zero.

## Signed quadratic quotient

Equip F_3^t with the nondegenerate symmetric form having matrix D. Let L=C D. Because C D C^T=0 and D^2=I, L is totally isotropic, and its orthogonal complement for the signed form is precisely the ordinary C^perp. The radical of the restriction to C^perp is L, so Q=C^perp/L is a nondegenerate signed quadratic space of dimension q=t-2r. Complete a basis of L by hyperbolic partners and take the orthogonal complement. The hyperbolic part has determinant (-1)^r up to a square, so Q has determinant delta=(-1)^(b+r), since the only nonzero square in F_3 is 1.

For a word of split weight alpha its signed norm is nu=sum_i (w_i mod 3)*alpha_i mod 3. Every element of L has norm zero. If q=0, C^perp=L. If q=1, every nonzero quotient vector has norm delta. If q=2 and delta=+1, diagonalization gives a form with two equal nonzero diagonal entries; it is anisotropic because 1+1!=0 in F_3. In these cases, respectively, all types, types nu!=delta, or types nu=0 have no words of C^perp outside L. Therefore the corresponding refined inequalities are equalities, including the zero counts in the forbidden nonzero-norm types. This is an exact restriction, not a numerical approximation.

## New finite exclusions

Input: the 62 remaining histogram/rank pairs from b9e5a9bed7c3d2d50e64474c856b358ecbc46ffe. The input file unresolved-ranks.json has SHA256 28781c4eb02ebe200d038b3b6b42890fc51df69db5b10d071f5d1c37f85e98f4. Discovery added the refined rows to the previous coupled host/hyperplane system. The three excluded rank-six histograms, listing multiplicities of weights 1 through 5 (all higher weights absent), are (1,1,13,14,2), (1,1,14,12,3), and (1,1,15,10,4). Each has a surviving rank-seven relaxation; no histogram is excluded in full. The quotient norm restriction is a general necessary identity, not needed to interpret relaxation feasibility as existence.

The independent standard-library verifier checks the integer coefficients on all 2,479 columns. Negative weighted right-hand sides are -851250, -672744992, and -2099274, respectively. Every multiplier of an inequality is nonnegative and every weighted column is nonnegative. No solver or floating-point arithmetic is used for certificate verification. Run:

    python verify-refined.py

Python 3.13.5, exit 0, empty stderr. Exact stdout:
    exact [1, 1, 13, 14, 2, 0, 0, 0, 0, 0, 0, 0] rank 6 columns 594 79 rhs -851250
    exact [1, 1, 14, 12, 3, 0, 0, 0, 0, 0, 0, 0] rank 6 columns 761 84 rhs -672744992
    exact [1, 1, 15, 10, 4, 0, 0, 0, 0, 0, 0, 0] rank 6 columns 876 85 rhs -2099274
    exact coverage: 62 input rank pairs, 3 excluded, 2479 columns; 59 unresolved rank pairs in 42 histograms

SHA256:
- refined-cert.json ee44db26af12c055c53356c4b82b22545f4f1afd00a96f776120c2fe3fb3500a
- verify-refined.py b32ab0de52a2acb52befbf54ba6096bc1af7cef82fb81da210fb2f92f4eb7a44
- refined-unresolved.json 8ff229d45d4acaa187b4c351aa565da402ddc24e2d40840d7e53a030665a532d

The exact input, certificates, verifier, and output were individually committed and read back. Their remote Git blob hashes matched locally executed bytes. The 59 remaining pairs are not proved feasible. The support lower bound remains 31. No root theorem, Lean acceptance, or upstream publication is asserted.
