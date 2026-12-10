# Five-leading-coefficient trade separation (G23)

Let B be symmetric binary of order n=d^2-d+1 and row sum d. Define E=B^2-(d-1)I-J and p=sum of positive E_ij (ordered). Put t=ceil sqrt(d), h=ceil(d^(2/3)). For d>=4096t, if E is nonzero and p<=5d-100h, B is a reversible single two-loop trade of an exact symmetric plane incidence matrix, and p=4d-8. Thus on non-plane orders p>5d-100h. This improves the previous 33d/8 threshold asymptotically.

## Proof

Use the support S,m,r_i,p_i and identities of support_gap.md and trade_rigidity.md. E is hollow symmetric, has zero row sums, commutes with B. The exterior singleton prohibition gives Delta=m(m-d)>=0, d<=m<=p and Delta<=20d^2 for p<=5d. For E_ij!=0 the opposite-sign capacity gives d-r_i<=|{k:E_kj E_ij<0}|+p_i<=p_j+p_i.

Call a supported row clean if r_i,p_i<=5t. The number a with r_i>5t satisfies 25a t^2<=Delta, hence 5a<=4d; the number b with p_i>5t satisfies b(5t+1)<=5d<=5t^2, hence b<=t. Thus a+b<d-10t. Pick a clean row and a positive and negative error column j,k in it. Each column has at least d-10t opposite-sign indices, including a clean row, so both signs have at least d-10t indices. Consequently m>=2d-20t and p_j,p_k>=d-10t.

Let H={j,k}. Let X be the supported rows outside H with a nonzero entry outside H. For i in X choose an error neighbor v outside H, distinct from i. Counting the four rows and remaining supported rows gives p_i+p_v<=d-100h+40t+4. Hence r_i-1>=100h-40t-5>=50h. By the support identity |X|*2500h^2<=Delta<=20d^2<=20h^3, so 125|X|<=h. Put x=|X|, L=S outside (H union X), l=|L|>=2d-20t-2-x>0 (h<=d). For i in L, E_ij=a_i=-E_ik, a_i!=0. Counting absolute mass gives p>=2l+|E_jk|. Set e=E_jk, u=e_j-e_k, w=Bu. Exterior commutation gives w_z=0 outside S by using any light column. For i,i' in L commutation gives a_i' w_i=a_i w_i'. Since w_i is a binary difference, either all w_i vanish in L or all have absolute value one.

If all vanish, ||w||^2<=x+2. Since ||w||^2=2(d-1-e), we get 2e>=2d-4-x. Thus 2p>=4l+2e>=10d-80t-12-5x, contradicting 2p<=10d-200h, t<=h, x<=h.

Otherwise l<=2(d-1-e). Let c count common exterior B-neighbors of j,k; c<=1+e, so 2c<=2d-l<=20t+2+x.

If i is anomalous, every B-neighbor in L lies in the union of the B-neighborhoods of j,k (since |w|=1 there). The common-neighbor counts give r_i<=x+4+E_ij+E_ik. For an exterior B-neighbor z of i, fix an error column v outside H with E_iv nonzero. This column is supported in H union X. The equality (BE)_zv=0 forces z to meet H or another member of X. Exterior H-neighbors come in pairs (w_z=0), so there are at most c such z. All others are counted by the sum of codegrees of i with X outside i, at most x-1+P_i, with P_i=sum_{v in X} max(E_iv,0). Therefore d-r_i<=x-1+c+P_i. Write M_i=sum_{v in X} max(-E_iv,0); zero row sum gives E_ij+E_ik+P_i=M_i<=p_i. Adding yields d<=2x+3+c+p_i. But counting three rows and the rest gives p_i<=d-100h+40t+3. Combining with 2c<=20t+2+x requires 200h<=100t+5x+14, impossible for h>=t>=1, x<=h. Hence X is empty.

Now E has only the two heavy rows and their spokes; zero row sums give e=0 and sum a_i=0. Extend a by zero off L; E=u a^T+a u^T. As in trade_rigidity.md, range(E)=span(u,a) is B-invariant. Write Bu=alpha u+beta a. Commutation gives Ba=alpha a+(beta||a||^2/2)u. Comparing B^2u with (d-1)u+2a yields alpha beta=1 and alpha^2+beta^2||a||^2/2=d-1. Since alpha=B_jj-B_jk is a binary difference, alpha=beta=+1 or -1. All |a_i|=1, |L|=2d-4, p=4d-8. The j,k block has either two loops and no edge or the reverse. B0=B-alpha uu^T toggles that block, is binary symmetric regular and by expansion B0^2=(d-1)I+J.

No projective plane of order d-1 implies E cannot vanish and neither can this trade occur. Thus p>5d-100h. For the earlier exact completion geometry with p<=20 C4(F), 20 C4(F)>5(q+1)-100 ceil((q+1)^(2/3)). The leading necessary cycle count improves from 33q/160 to q/4. This is conditional on that geometry, not the H2 root or growing-excess extraction. External novelty not established. The matrix proof remains mathematical.
