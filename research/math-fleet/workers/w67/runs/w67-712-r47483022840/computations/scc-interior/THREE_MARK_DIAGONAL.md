# Collision mass for a three-mark opposite signature set

If three marked B vertices are opposite A, write x1,x2,x3 for the A weights of singleton signatures, y1,y2,y3 for the doubletons and z for the tripleton. Assign zero to any missing signature. The total A mass is a=s+d+z, and the marked incidence mass is i=s+2d+3z, where s,d are the respective sums of the singleton and doubleton weights. Thus i=3−R where R is the sum of residuals on the three B marks. Since each B weight is at most one and unmarked B residuals vanish, R≥Z_B.

Expanding squares gives 168Σp²=24a²+(12a−7i)²+7(s−2d+3z)²+56V, where V sums the squared pair differences within the singleton and doubleton groups. Consequently

    Σ_A p²/a² ≥ 1/7+(7/24)[12/7−(3−Z_B)/a]_+².

On the side with three marks, let N>3 bound its support and let H be the combined mass of its three marks. If Z_B>0, Cauchy gives H≥Z_B²/D_B. Applying Cauchy on the marks and their complement gives
Σ_B p²≥H²/3+(B−H)²/(N−3). After completing a square and using H≥Z_B²/D_B, this gives

    Σ_B p²/B² ≥ 1/N+N/[3(N−3)]·[Z_B²/(B D_B)−3/N]_+².

The smaller-side correction above remains valid even when some of the seven labels are absent. Both estimates improve the diagonal coefficient 1/(1−Σp²/mass²) in the corresponding row. The accompanying Mathlib module isolates the seven-weight sum-of-squares identity and the transfer to a positive-part lower bound. Pinned kernel verification is pending.
