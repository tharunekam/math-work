# Six marks on a cubic interpolation chart

MO511399 remains unresolved: no six positive integral inputs or new Lean proof was found.

For six marks x_i, write e_j for their elementary sums, u=-e1/2, b=(4e2-e1^2)/8, R(X)=X^3+uX^2+bX+V. Then R^2-product(X-x_i) is cubic, with constant D=V^2-e6 and coefficients N1=2bV+e5, N2=2uV+b^2-e4, N3=2V+e3+2ub. For D>0 a rational square, F=(R^2-product)/D has square values at every mark. Its full coefficient splitting and direct integer squares are checked separately. This constant-y-coefficient interpolation is a restricted construction, not a general parameterization of every six-point elliptic curve.

Fixing the smallest positive integer slope a forces V=1/a^3-u/a^2+b/a ± sqrt(product(1+a*x_i))/a^3. For five fixed integer marks y_i, write S=sum(y_i), K=product(1+a*y_i)=d*k0^2. The last mark must be t=(d*z^2-1)/a. The exact bound t<max(8S,128,ceil_cuberoot(8192*K/a^3)) is complete for this restricted chart and that least slope. For larger t, V<-t^2/(32a), D>t^4/(2048a^2), and N3<t^3/4, whence C=N3/D<512a^2/t<=4a^2<a(a+1)(a+2), contradicting three distinct integral slopes with least a. The bound was independently checked by the ownership_audit agent; a stronger slope-unbounded classification and six-rational-mark positive control are at W10 commit79128f8870fdfa98ddbb7a8fa2e36e5ab79e7fbb.

This exact scan covers all 53,130 increasing five-mark sets in 1..25, least slope a=1..12, both V signs, and every allowed sixth integer above the fifth mark and below the proven bound. No a,b,c with all three positive integral and distinct occurred. The other two coefficient slopes were not capped. The resulting negative statement is limited to the stated chart and marked domain; it is not a solution or disproof of MO511399.

All polynomial coefficient and split-root tests use BigInt. Number-valued preliminary elementary sums and squareclasses are explicitly checked for safe integers and checked against exact BigInt identities. Cube-root bounds are rounded upward and verified with integer cubes. The final direct square test would independently verify any successful witness.

Positive rational control: F=(1+X)(1+4X)(1+34X), marks 11,1/2,13/68,7/2,29/4,16/17. Parallel secants 42X-12 and42X-57 give R=(F-(42X-12)(42X-57))/136 and D=(45/136)^2. These are six rational marks, not six integral marks; clearing their denominators would make the slopes nonintegral.
