# Erdős 661: mixed-signature norm construction and an elementary geometric check

Status: ordinary proof of a conditional all-cardinality construction and a sharp auxiliary window bound. It does not assert that the required coefficient tends to zero.

Let K/F be quadratic over totally real F of degree d, with r>=1 complexified places and s=d-r real split places. Choose one complexified embedding as the physical plane. At each complexified place take the disk of radius R; at each real pair take the diamond |x|+|y|<=R. Let P_R be the full O_K lattice window. Its cardinality is asymptotic, for this fixed field, to
```
a_K R^(2d),   a_K = (2pi)^r 2^s / sqrt(|Delta_K|).
```
This is ordinary fixed-lattice point counting by the Jordan-measurable volume and the covolume 2^(-r)sqrt(|Delta_K|). For every difference w of two window points, the conjugates of N_{K/F}w are in [0,4R²] at complexified places and [-R²,R²] at real split places. At the latter places |u|+|v|<=2R gives |uv|<=R². The volume of this signed norm box is 4^r 2^s R^(2d). Its zero element cannot be a difference of two disjoint points. The relative norm value in the first embedding is the actual squared physical distance; the embedding is injective on F.

Let C_KF denote the density coefficient per unit *signed* box volume and covolume of O_F in the fixed-field integral norm-element asymptotic archived in the mixed-signature note. Explicitly C_KF=2^(1-t) sqrt(kappa_K E_in E_ram)/(sqrt(pi) kappa_F), where t counts finite ramified F-primes. The comparison denominator in the logarithm is the product of positive half-widths, asymptotic to a fixed multiple of R^(2d); its logarithm is asymptotic to log(R^(2d)). This gives the upper coefficient
```
E_mix = (2/pi)^r sqrt(|Delta_K|/Delta_F) C_KF .
```
Fix eta>0. For EVERY n set R_n=(2(1+eta)n/a_K)^(1/(2d)). Eventually the window contains at least 2n points. Partition any 2n distinct points into two exact n-point colors; the complete palette has size at most the above integral norm-element count. Therefore limsup_n F(n)sqrt(log n)/n <=2(1+eta) E_mix, and then <=2 E_mix. This is a sufficient construction for the actual root if a sequence of fields has inf E_mix=0: choose the field first at each desired epsilon and use its own all-n threshold. No uniform lattice-error theorem is needed for that implication; no such sequence of fields is currently supplied.

## A short independent proof at a single split place for symmetric convex windows

Let K0 be a centrally symmetric convex body of positive area in the real (x,y) plane, centered at zero; write M=max_{K0}xy and m=-min_{K0}xy. Both are positive. Choose a northeastern maximizer of xy and a southeastern maximizer of -xy, using central symmetry. At either extremum the gradient gives a supporting linear functional, since the derivative along every segment entering the body is nonpositive for the optimized function. Normalizing the coefficients and using central symmetry gives strips
```
|a x + a^(-1)y| <=2 sqrt(M),   |b x - b^(-1)y| <=2 sqrt(m)
```
for positive a,b. The determinant has absolute value a/b+b/a>=2. Thus the parallelogram intersection has area at most 8sqrt(Mm)<=4(M+m), bounding area(K0). Translating K0 cannot shrink the oscillation of xy: for each z and -z in K0 the average of the two products after translation by t is t_x t_y+z_x z_y. The range on the translated body therefore spans at least M+m.

If U,V are centrally symmetric convex bodies with arbitrary centers, their centered difference body has area at least (sqrt(area U)+sqrt(area V))² by Brunn–Minkowski. Combining with the strip argument gives length of the product image of U-V at least sqrt(area U area V). Continuous images of these connected bodies are intervals. Equal centered diamonds attain equality. The companion nonconvex note proves the same constant for arbitrary measurable masks, *image measure* rather than mere oscillation, and correlations across places; this strip proof supplies a short independent check in the convex case. Neither is a universal discrete palette lower bound.
