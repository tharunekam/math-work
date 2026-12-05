# An all-coefficient bound for two linear-factor square classes

On the n=a=4 family let T=12b+4, T²−13z²=3 and c=144b³+144b²+45b+4. Uniformly over every positive integral b on this Pell conic and 1≤x≤10¹⁵, the positive square-product inputs with 1+4x a square are precisely 2 and 6. Those with 1+4x equal to 13 times a square consist precisely of 3. The bound is on x; b has no cutoff. The fourth standard mark has a different linear-factor class.

Put d=12/x−4, D=xd=12−4x and R=(T+d)(T³−3T+d). Then (1+bx)(1+cx)=(x/12)²R. For integral x≥1, |d|≤8. The square completion S=T²+dT/2−(d²+12)/8 gives the identity

    64(R−S²)=(d²−4)(8dT+36−d²).

If 1+4x and the cubic value are squares, y²=(1+bx)(1+cx) for an integer y. Thus 8x²√R=96xy and W=8x²S are integers. For T≥16 we have W≥x²(8T²−32T−76)≥4x²T². The absolute residual after multiplication by x⁴ is at most 4260x⁴T since |d²−4|≤60 and |8dT+36−d²|≤71T. The residual vanishes precisely at the two fixed marks x=2,6: if d=0 the second factor is 36, and otherwise |d|≥1 for integral x, so 8|d|T>|36−d²|. At every other mark the two integer squares differ, hence their absolute difference is at least W. This gives T≤1065x².

If instead 1+4x is 13 times an integral square and the cubic value is a square, then 13(1+bx)(1+cx) is an integral square. Choose positive z. The integers V=2x√(13R) and W=13z(2xT+D) are positive, since T+d/2>0. They satisfy

    V²−W²=13(−D²T²+4xDT+7D²).

With T≥16 one has |R/T⁴−1|≤9/T, so |√R−T²|≤9T. Also |√(T²−3)−T|≤3/T, giving |√(T²−3)(T+d/2)−T²|≤5T. Consequently |(V+W)−4x√13 T²|≤28x√13 T and V+W≥2x√13 T².

Set M=4x(V−W) and β=√13 D². In (M+β)(V+W) the leading terms cancel, leaving absolute value at most

    52x(4x|D|T+7D²)+28x√13 T β ≤ 26416 x³T.

In particular |M+β|≤4403x²/T. If D=0 this is the known midpoint x=3. Otherwise β is irrational, M is integral, and |M²−13D⁴|≥1. If T>4403x² then |M|≤β+1 and |M|+β≤513x², whence |M+β|≥1/(513x²). In all cases T≤3000000x⁴.

The complete norm-three continued-fraction recurrence of FamilySearch.md supplies 20 possible positive b in the first range T≤1065·10³⁰ and 42 in the second T≤3000000·10⁶⁰. The finite tests run over x=[e(2j+1)²−1]/4, e=1 or 13, up to the inclusive bound 10¹⁵. Even square roots are incompatible with 1+4x. For each fiber chebyshev_uniform.cpp applies prime residue tables to e(1+bx)(1+cx), then takes exact GMP integer square tests on the survivors. Across the first case 65,037 exact square tests returned 2 and 6 on every candidate fiber. The second took 46,832 exact square tests and returned 3 on every one. Outside those b ranges the integer inequalities above exclude any additional input. cheby-uniform-input.txt gives d,b,c; cheby-uniform-output.txt gives d,b,largest j,exact square-test count and the accepted x. Re-run with the argument 1000000000000000. The general symbolic statements in this note are ordinary integer and real arithmetic proofs.