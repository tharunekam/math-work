# Independent single-character obstruction at −278, right hand side 1

At the totally split prime $p=653$, the first, second, and fourth embeddings in the [Hensel export](../../../verification/minus278-hensel/small/full.log) have $\theta$ residues $(4,430,640)$. The corresponding global unit residues are $(85,575,449)$ and $(604,514,358)$, and the principal generator residues are $(375,87,508)$. In this quartic field of signature $(2,1)$ the unit quotient modulo 163rd powers has dimension two. At the first two embeddings the logarithms to primitive root 2, reduced modulo 163, are $(22,15)$ and $(107,62)$. Their determinant 85 is nonzero modulo 163, certifying full 163-saturation with these images alone.

Define $\chi(v)=v_1^4 v_2^3/v_4^{20}$ modulo 653. The images of the two supplied units have fourth powers 1, and the generator has $\chi(\alpha)=9$, $\chi(\alpha)^4=31$. A 163rd power also has fourth-power character 1. As in the [ideal norm argument](../pair263/plus-closure.md), any unit solution must therefore satisfy $\chi(Ls-\theta t)^4=31$. Here $L=83\bmod653$ and the decreasing coefficients of the binary quartic $F$ are $(570,240,273,580,498)$.

At a primitive normalized projective point $(s_0,t_0)$ with $F(s_0,t_0)\ne0$, rescaling by $\lambda$ to a possible affine unit point requires $\lambda^4 F(s_0,t_0)=1$. Since $\chi$ on these linear factors has total degree $-13$, the fourth-power condition is exactly
$$ F(s_0,t_0)^{13}(83s_0-4t_0)^{16}(83s_0-430t_0)^{12}
     =31(83s_0-640t_0)^{80}.$$
It fails on every finite chart argument $t_0=1$ and at $(1,0)$. The Lean file checks all 654 normalized projective pairs and the displayed generator relations. Thus the obstruction at 653 is independent of the native 521 and 577 obstructions.

The general script instead solves the two linear discrete-log equations for possible exponents and checks the remaining embeddings on every affine pair with the target norm. At $p=653,\ell=163$, none of the 552 eligible pairs works. For its positive control, it keeps the field and actual two units, replaces the norm by $F(2,1)$, and replaces the global generator by $(2L-\theta)/(\epsilon_1^2\epsilon_2^3)$. The recovered exponents must include $(2,3)$ at $(2,1)$; the program checks this and finds eight compatible points out of 656. At the independent prime 719 and exponent 359, two of 680 target points survive, and the positive control succeeds. This second prime therefore remains a control rather than supplying the obstruction.

Run `node single-prime-character.mjs ../../../verification/minus278-hensel/small/full.log 653 163` from this directory, using the worker's native PARI log. Both searches run when the command is invoked.
