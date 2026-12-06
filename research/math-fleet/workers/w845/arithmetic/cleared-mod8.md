# Clearing the nine denominators modulo eight

For each weight (k), let (b_{k,j}) indicate a negative sign, with (b_{k,0}=0). Write (G_k=∑_j b_{k,j}x^{kj}), (T_k=(1-x^k)G_k), and (D=∏_{k=1}^9(1-x^k)). Then (D∏ F_k=∏(1-2T_k)). Modulo eight this product equals (1-2∑ T_k+4∑_{i<j}T_iT_j).

Every flat candidate can be written as (C=e-2u), where (e_n) is the known unsigned parity and (u_n) is a bit on its support. The coefficientwise integer polynomial ((De-1)/2) is defined because (De=1) modulo two. The exact remaining condition modulo four is

```
(De-1)/2 - Du + sum(T_k) - 2 sum(T_i T_j) = 0  (mod 4).
```

The implementation uses Boolean indicators of sign changes for the quadratic terms and short, integral linear forms for the other terms. The denominator has degree45 and constant one, so the cleared congruence exactly characterizes modular flatness through the specified horizon. Every returned sign assignment is separately multiplied with BigInt.

At horizon6, exhaustive enumeration recovers680 normalized signings flat modulo eight, including634 flat over the integers. A degree131 model with every sign fixed reproduces the saved exact certificate. With only the degree117 signs fixed, the first modular model fails exact flatness at125. With the degree131 signs fixed, a modular extension reaches132 and fails exact flatness at132.

The earlier unrestricted subset-circuit run at horizon137 lost its execution runtime before returning a verdict. The cleared circuit provides a smaller alternative for that same finite search. The original infinite theorem remains open.
