# Affine origin obstruction and square transfer

These are supporting mathematical facts for MO511399, not a solution of its full existence question. They were derived by the root and independently checked by verification_route in this session. They are elementary observations; no historical novelty is asserted.

## Moving the known point at zero to a positive integer

Let 0<a<b<c be integers, and let x_1,...,x_r be positive integers with gcd g. Suppose an affine chart x=t+dX sends the original point x=0 and all x_i to positive integer X values, and the three normalized slopes a_i d/(1+a_i t) are positive integers. Then d>0. Indeed d<0 would force t>x_i>0 from positivity of the transformed marks, making every normalized slope negative.

Write N=-t/d>=1. Since every x_i/d is an integer, Bezout's identity gives L=g/d a positive integer; hence d=g/L and t=-Ng/L. For alpha_i=a_i g, each new slope is alpha_i/(L-N alpha_i). Its positive denominator is an integer. The least-slope denominator is at most ag, while the greatest-slope denominator is at least1. Subtracting gives

(c-a)gN <= ag-1.

In particular c>=2a rules out any such reorigin, regardless of whether the necessary ordinate normalization F(t) is a rational square. This scope concerns the original affine branch chart only; it does not rule out the other three branch-pole charts.

A nondegenerate calibration is (a,b,c)=(3,4,5), d=1/6, t=-1/6. It gives normalized slopes(1,2,5), F(t)=1/36, and maps the original zero point to X=1 with ordinate6. This shows why the spread condition matters; it does not give six inputs.

## Shifted degree-two map

Set A=ab, B=a+b, K=A-cB, D(v)=(1+av)(1+bv), and F(v)=D(v)(1+cv). For a rational s define

q_s(v)=(v-s)(1+cv)/D(v).

The second root w of q_s(w)=q_s(v), away from zero denominators and a double fiber, is

w=[1+s(B-c)+(c+sA)v]/[(K-Acs)v-(c+sA)].

This follows by factoring N(w)D(v)-N(v)D(w) by w-v, where N(z)=cz^2+(1-cs)z-s. Furthermore

F(w)/F(v)=[D(w)/D(v)]^2*(v-s)/(w-s).

Thus when F(v) is a nonzero rational square, the same is true of F(w) exactly when (v-s)/(w-s) is a nonzero rational square. The reciprocal ratio used in the construction code is equivalent. Degenerate branch points, poles and w=s or v=s must be treated separately. The identity does not assert that all fibers preserve square values.
