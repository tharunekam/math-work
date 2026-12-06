# A ninth-height curve and 28 Selmer-projected searches

For \((a,b,c)=(328, 6479, 1467367141837570946153157818426794371041627195261932567)\), every positive integer \(x\) satisfying \((1+ax)(1+bx)(1+cx)=y^2\) is one of the following four numbers.

- 81
- 172622165774259774327382575190708307999081170560
- 690489320956999417514539383536865055131977606480
- 760682401592213858495348128872614937846300693302354955367200

This is the resonant specialization \(h=9,T=163,j=-5\). The split model has rational rank three. Its local two-descent has upper rank three, and the points associated with the abscissas \(0,\ 81\) and 172622165774259774327382575190708307999081170560 are independent by reduction modulo three. The finite-field witnesses use the orders \(12,24,72\) at \(7,17,59\), together with order 8 at 5. The groups of orders 8 and 12 at 5 and 7 imply rational torsion of order four.

The \(h=7\) proof applies with one wider ratio, \(q/(q-p)<20\), so the real-period area term stays below \(3\pi20^{1/4}<20\). The integers \(\Delta_0,U,q\) have 347, 232, 58 decimal digits, respectively, and the largest chosen generator abscissa has 108. These give the same height and David bounds. The two exact Gram reductions give \(Z<10^{3559}\), followed by \(Z<10^{987}\). Its 16 positive projected Selmer radicands yield only the four displayed inputs through \(10^{1000}\), in 79,915 continued-fraction steps. This covers all positive heights. [Proof of the projection, finite-index bound and exact Gram test](TwoSeventhHeightFibers.md)

## Finite search on 28 curves

The following parameters all have exactly their four constructed positive inputs through \(10^{1000}\). The arithmetic receipt contains the exact coefficients, four inputs, local row matrices, projected radicands and individual norm-search counts for each.

| Prescribed-height parameter \(h\) | Specializations \(T\) |
|---:|---|
| 5 | 51, 574, 676, 1199, 1301, 1824, 1926, 2449, 2551, 3176, 3699, 3801, 4324, 4426, 4949, 5051, 5574, 6199, 6301 |
| 7 | 99, 2302, 4703, 9703, 11906, 12104, 21510, 24109 |
| 9 | 163 |

Together these calculations check 1,024 projected quadratic fields counted with multiplicity across fibers, in 67,078,741 continued-fraction steps. The sharper all-height result is available on the seven rank-three \(h=5\) fibers, two rank-three \(h=7\) fibers, and the \(h=9\) fiber above. The remaining searches are bounded. [Seven fifth-height fibers](SevenHigherFibers.md) · [Two seventh-height fibers](TwoSeventhHeightFibers.md)

The replay rebuilds all 28 curves from \(m=h^2,\  mA=T^2-1,\ mE=((m-1)/2)^2A-1,\ g=h(m-1),\ j=-(h+1)/2\). It checks all supplied prime supports and certificates, derives every two-descent row and computes the bounded searches again. The seventh-height module exposes its checked functions for reuse. Its original numerical entry point and receipts are preserved. The new module also verifies the complete real-logarithm and exact integer basis data for \(h=9\).

```sh
node verify-higher-projection.mjs
```

The W122 team supplied the prescribed-height construction, Pell enumeration and base real-period routines. W100 derived the projected search and finite-index argument, and produced the exact specialization certificates.
