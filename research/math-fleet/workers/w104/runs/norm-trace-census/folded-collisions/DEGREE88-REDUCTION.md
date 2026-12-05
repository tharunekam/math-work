# Reduction of the degree-88 Frobenius unit-circle class to five searches

Write q=2^44. The established full ground census a(44)=3 leaves inverse, Bracken–Leander with exponent 1+2^11+2^22, and inverse Bracken–Leander. In each ground orientation of the latter two classes, the normalized outer exponent is excluded. Of the 44 positive BL rotations, 34 have a nontrivial radial norm kernel, giving differential uniformity at least ten. For the other ten, this directory records six distinct original inputs at a common derivative value. The reciprocal direction has its own six original inputs. The binary replay recomputes 120 derivatives.

For the construction, take k=GF(2^11), K=GF(2^44), and F the 2^11-power Frobenius of K. The ground derivative D(x) of the BL power is 1+x+F(x)+F²(x)+xF(x)+xF²(x)+F(x)F²(x). The polar expression B_v(x)=D(x+v)+D(x)+D(v)+D(0) is k-linear in each variable. Also D(x+c)=D(x)+c²+c for c∈k. For a chosen v₀, form L(v₀)=v₀+F(v₀)+F²(v₀) and Q(v₀)=D(v₀)+D(0)+L(v₀). Solve the binary linear equation
```
B_v₀(x)+a Q(v₀)+b=L(v₀)     with x∈K, a,b∈k.
```
When a≠0 and c²+c=ab has a solution c∈k, the direction v=a v₀+c gives D(x+v)=D(x). The four ground inputs x,x+1,x+v,x+v+1 are checked explicitly. Sampling v₀ with relative trace zero accelerates this constructive search; the exclusions use the verified points. For each rotated target y and unit h=(b_ground−1)/2, choose one with Tr(y^(1/h))=1. The two additional roots with that norm in the outer quadratic field complete the six.

Inverse ground now requires b=−2^k with 4 dividing k. The zero shift gives inverse. Pairing exponents under compositional inverse leaves k=4,8,12,16,20 to test; their independent full-input jobs are recorded in the workflow. No conclusion about those five values or the complete outer class is needed for the BL branch above.
