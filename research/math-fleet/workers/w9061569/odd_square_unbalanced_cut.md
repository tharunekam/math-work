# Unbalanced signed cut obstruction and colour-resolved leave ledger

W9061569 G23, continuing the established saturated high-mean odd-square data and the latest odd-cut ledger at 3f448cce93d04b8dd127a99796295723afb3f404. W103's rounded-cut attribution is retained. No root proof or external novelty claim.

Let D=2a+1>=5 be odd, and suppose an actual simple C4-free graph of order D^2, mean at least D, and exactly h=aD vertices of degree at least D+1. Use the inherited notation A,L,H,M,C,R,X,Y,T,U. In particular g_H=2a+2, g_M=2a+1, g_C=2a, |M|=2a+2, |C|=h-1, A1_H=a1+1_T, A1_M=2 1_U, A1_T=a(1-1_M)+1_H, |T|=h, L[H,*]=0, L[M,M]=0, R=L[M,C], R column sum 2 and row sum 2a-1, Y+XR^T=J. Write t=1_T, with restrictions t_M,t_C. In scalar cut formulas below tau=|T intersect M| and tau_B=|T intersect B|.

## 1. Exact colour split and additional defect kernel vector

Apply A to A1_T=a(1-1_M)+1_H, and compare with A^2=J+diag(g-1)-L:
    L t = (h-a)1 - a g + 2a 1_U + (g-2) t.
Thus L t is zero on H, a-t on M, and 2a-2t on C. In particular
    R t_C = a1_M - t_M,
    L_CC t_C = 2a1_C - 2t_C - R^T t_M.
The two colour subgraphs of the leave-label multigraph Rg, with edges indexed by T intersect C and U intersect C, have exact degrees a-t_b and a-1+t_b at middle label b.

For E=R^T R-2I-L_CC, the column sum of R gives
    E t_C = R^T(a1_M-t_M)-2t_C-L_CC t_C=0.
Together with E1_C=0, this gives E(1_C-t_C)=0. Every defect row therefore balances its signed mass separately in each of the two low-vertex colours. These are independent kernel vectors: counting X entries gives |T intersect C|=|T intersect H|+a and 2|T intersect H|+tau=2a^2. Since tau<=2a+2 and a>=2, both colours are nonempty (|U intersect C|=a^2-1+tau/2). This does not imply a block diagonal defect.

## 2. Exact reverse matching bound

For any label cut B of size b, let e count crossing Rg edges (multiplicity), e_T count crossing edges indexed by T intersect C, and y count crossing Yg edges. Each high vertex h has a matching of R edges omitting exactly the labels of its Y row. If c_h is its number of crossing R edges, exactly o=y (b even) or o=h-y (b odd) high rows have c_h odd. Counting the incidence sum gives
    sum c_h = a e+e_T.
Unique original codegrees give sum binom(c_h,2)<=binom(e,2). Since 0<=c_h-(c_h mod 2)<=c_h(c_h-1),
    0 <= a e+e_T-o <= e(e-1).
In addition e_T congruent ab-tau_B modulo 2 by the degree sum in the T-colour subgraph. For e=2 there is at most one high row selecting both crossing edges. Thus for an even two-edge cut
    y=2a+e_T-2epsilon, epsilon in {0,1}.
This is a two-sided bound rather than the earlier one-sided matching capacity.

## 3. Unbalanced signed cut ledger

Take any nonempty proper B, b<=a+1, and put ell=a+1-b. Let f be +1 on B, -1 on M minus B, zero off M. Thus sum f=-2ell. Define
    z=(Af)_H/2, v=(Af)_{M union C}/2, w=R^T f_M/2 on C,
extended by zero. Define V=||v||^2, VC=||v_C||^2, Z=||z||^2, W=||w||^2, S0=sum v. Every coordinate of z,v,w belongs to {-1,0,1}. From the exact Gram identity and sum(Af)=D sum f,
    A(z+v)=a f-w-ell 1,
    Aw=-z+v_C+Lv-ell(g-D1).
Taking the inner product of the first equation with w, transferring A by symmetry, and using the second gives
    W-Z+VC+v^T L v = ell(sum z -sum v_C -sum w)=2(a-1)ell^2.
Here sum z=(a sum f + sum_{T intersect M} f)/2,
sum v_C=((a-1)sum f + sum_{T intersect M} f)/2, and sum w=(2a-1)sum f/2. The exact norms are
    Z+V=a(a+1)+ell^2, W=|C|-e,
    V=y-tau/2+ell^2, S0=-(a+1)ell-tau_B+tau/2.
The new ledger and signed capacity are therefore
    a^2-1-e+V+VC-(2a-1)ell^2 = -v^T L v,
    2[a^2-1-e+V+VC-(2a-1)ell^2] <= V^2-S0^2.              (U)
For the second, if p,n count positive and negative coordinates of v, then -v^T L v<=2pn, V=p+n, S0=p-n. This retains the exact sign imbalance discarded by the balanced-cut bound. It applies to every label cut, with no rank or nonsquare assumption.

## 4. Exclude the extremal off-balanced side for small even cuts

Suppose an even cut has size e>=2 (necessarily even), smaller label side b, and a>e^2+2e. Since Yg is simple of minimum degree a, y>=b(a+1-b); the matching bound gives y<=(a+1)e. If e+1<=b<=a-e then the concave quadratic b(a+1-b) is at least (e+1)(a-e)>(a+1)e, a contradiction. Thus b<=e or b>=a+1-e.

Suppose b=a+1-e, i.e. ell=e. Then -S0=(a+1)e+tau_B-tau/2>=0 (tau<=2a+2). The exact V equation gives
    V <= (a+1)e+e^2-tau/2,
    V-|S0| <= e^2-tau_B <= e^2.
Since V>=|S0|, the signed capacity in (U) gives -v^T L v <= e^2 V. Dropping VC>=0 and substituting the upper bound on V (e^2-1>=0) yields
    a^2 <= (e^3+2e^2-e)a + e^4+e^3-2e^2+1.              (P)
In particular if a>=e^3+2e^2, then a^2-(e^3+2e^2-e)a>=ea>=e^4+2e^3>e^4+e^3-2e^2+1, contradiction. Thus for a>=e^3+2e^2, every even Rg cut of size e has smaller side b<=e or b>=a+2-e. This removes one full side-size boundary for each fixed even e.

For e=2, (P) reduces to a^2<=14a+17, false for a>=16. For a>=16 the earlier size bound gives b=2 or b>=a-1, and even b plus the exclusion b=a-1 now yields:
    a odd: b=2 or b=a+1 (exactly balanced);
    a even: b=2 or b=a (the sides differ by two).
This rules out all previously permitted b=a-1 two-edge cuts for odd a>=17. It does not eliminate the two-label cut or the remaining almost-balanced/equal cuts.

## 5. Further middle-colour budget for the a-even surviving cut

Suppose a is even, a>=16, e=2, b=a, ell=1. By the reverse matching bound y>=2a-2 and y<=2a+2, hence
    2a-1-tau/2 <= V <= 2a+3-tau/2,
    |S0|=a+1+tau_B-tau/2 >= a+1-tau/2 >=0.
The ledger capacity (U) implies
    2(a^2-2a-2+V+VC) <= V^2-S0^2
      <= (a+2)(3a+4-tau).
Using VC>=0 and the lower bound on V gives
    (a+1)tau <= a^2+10a+14,
so tau<=a+9 for a>=6. The latest hollow parity theorem also forces tau divisible by four. This supplies a new necessary colour budget even in the surviving a-even cut family.

## Verification scope

Exact graph-derived block controls and hollow partial matching controls are separate from the full hollow saturation hypothesis. The full graph extraction is mathematical, not a canonical Lean solution. No universal forbidden orders, no resolution of lower-mean/unsaturated/regular witnesses. 
