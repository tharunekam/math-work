# Recovering a cubic and a fourth signed mark from three prescribed marks

The signed quadratic condition on four abscissae means there are choices of ordinate signs such that one polynomial of degree at most two passes through the four points on the cubic F=∏(1+a_i x). All classification statements in this packet impose that extra condition. The unsigned square problem remains open.

The nine four-mark fibers previously observed on eight distinct coefficient models were classified over all triples of distinct positive integer coefficients. Each of the nine mark sets supports exactly its previously recorded model under the signed quadratic condition. More generally, three fixed positive inputs can suffice to recover every possible fourth signed mark and every eligible coefficient triple. Applying this argument to 107 further selected sets of three marks yielded a four-point signed fiber outside the previous nine. Its coefficient model (1,161,1680) and its four unsigned inputs had appeared in earlier group-point work. The new signed interpolation at (1,3,17,120) is

    Q(x)=(230x²+12597x−17993)/7
    Q(1),Q(3),Q(17),Q(120)=−738,3124,37518,686521.

The eligible three distinct common chord abscissae are 2581/294, 313/147 and 18829/14406. In each case the existing two chord pairs are the only possible positive integer pairs. All six choices of two of the four signed points were checked. The argument puts no bound on the larger mark. Thus this construction supplies four distinct positive inputs and no six-mark example.

## Bounding possible coefficients at four signed marks

Let x_1,...,x_4 be distinct positive integers, with positive ordered integral slopes a<b<c and reciprocals r=1/a, s=1/b, t=1/c. Divide the ordinates by √(abc). A signed quadratic exists precisely when their signed third divided difference vanishes. Its summands are signed √((x_i+r)(x_i+s)(x_i+t))/∏_{j≠i}(x_i−x_j). Fixing one sign leaves eight choices. With a≥n every ordinate magnitude is between x_i^(3/2) and (x_i+1/n)^(3/2). The code uses exact 150-bit rational outward rounding on square roots. If all eight signed intervals exclude zero, a<n. Every candidate coefficient a must also pass the exact dual quartic-square test ∏(1+a x_i) square. To see this, use Q²−F=w²∏(x−x_i) at x=−1/a. Here w is the nonzero quadratic coefficient; a line cannot meet a nonsingular cubic in four distinct abscissae.

For each surviving a, hold r fixed and repeat the interval argument on the two remaining reciprocals to bound b. Two special limiting cases required a first-order test. When all z_i=√(1+a x_i) are integers the ordinate, after rescaling, is z_i√((x_i+s)(x_i+t)). The identity

    √((x+s)(x+t))=x+(s+t)/2−(s−t)²/[4(x+(s+t)/2+√((x+s)(x+t)))]
    
bounds the last term by (s+t)/(8nx) and also by 1/(8n²x) when 0<s,t≤1/n. Let u_i be the integral signed divided-difference weights, D0=Σu_i z_i x_i, D1=Σu_i z_i, E=Σ|u_i|z_i/x_i. For D0=0, the strict condition 4n|D1|>E excludes the sign. For D0≠0, the strict condition 8n²|D0|−8n|D1|>E suffices. This resolves the two ordinary intervals that persisted for a=8 at (1,3,10,120) and a=24 at (1,2,26,117).

For fixed a,b, each squared weighted summand is a linear polynomial f_i(c)=u_i²(1+a x_i)(1+b x_i)(1+c x_i). A signed zero sum requires

    [(f1+f2−f3−f4)²−4f1f2−4f3f4]²−64f1f2f3f4=0.

This quartic in c is tested by exact positive-integer root isolation. A Cauchy bound gives a finite initial interval. On a candidate subinterval [l,u], the coefficients of (1+z)^d P((l+uz)/(1+z)) can certify a constant sign. Mixed intervals are subdivided, and individual integers are evaluated directly. The reported models each pass direct integer-square tests and each has a vanishing signed divided difference. The nine initial quartets all returned one model. In the two (1,55,276) quartets the smallest slope is below 8 and 4, respectively, and the second is below 256 and 128.

## Bounding the fourth mark from three inputs

For a prescribed triple, let w x²+v x+n interpolate the signed normalized ordinates. Their cubic has leading coefficient 1. The fourth abscissa is 1/w²−2v/w−Σx_i. The ordered slope reciprocals lie in [0,1]×[0,1/2]×[0,1/3]. Each dimension is divided into four equal subintervals. For each of these 64 boxes and four sign choices, linear interpolation gives enclosing signed rational intervals for w,v, using 120-bit outward-rounded ordinate bounds. If w can vanish, that triple is excluded from the new sample. Otherwise the maximum of y²−2vy for y=1/w occurs among the four corners of the independent y,v intervals. This supplies a rigorous upper bound for every fourth positive integer, even if it exceeds the original three marks. The code treats only nonrepeated fourth marks and certifies their complete classification using the argument above.

The three initial triples (1,8,12), (4,8,17), (2,17,23) gave maximum fourth integers 98, 122, 75 and 286 four-mark tests in total. Each returned its known signed fiber only. From the pinned catalog the code then took all other triples with each member at most 256, no box crossing zero and maximum fourth upper bound between 1 and 1,024. Of 129 distinct candidate source triples, 107 met this selection after removing the three initial ones. The 9,518 resulting four-mark tests comprised 9,468 distinct quartets. All were classified; there were six distinct signed fibers, five of them in the initial nine. This subset selection is finite, although each selected three-mark classification covers all possible positive integer slopes and all possible fourth marks.

## Completing the new chord pairs

For a common chord point R=(h,k), line slope d and distinct positive integer marks t≤u, differentiation at h gives 2kd=F′(h)−C(t−h)(u−h). Comparing quadratic coefficients gives d²=C(t+u+h)+B. If H≥2|h|+2, H²C≥8|F′(h)|, HC≥B and H³C>1024k², then t≥H is impossible. Indeed |F′(h)−C(t−h)(u−h)|≥Ctu/8, and C(t+u+h)+B≤4Cu; squaring would imply Ct²u≤1024k². The exact exclusive bounds H were 92, 25 and 16. Enumerating all smaller t and both signs determines u exactly. Every constructed pair was substituted directly into the original cubic.

## Separate rational-fourth check

On the 210 original catalog models, interpolate each signed triple while keeping its original coefficient model. The resulting fourth root is rational by the same root-sum formula. Of 1,920 triples up to global sign, 24 fourths repeated an initial mark and 36 were other catalogued inputs. The remaining 1,860 rational fourths went through all branch poles and both orientations. Only two origins passed the gcd normalization bound and neither made the whole quartet integral. No interval hit the cap.

Both standalone Node scripts take the exact earlier catalog as their only argument and print their corresponding one-line JSON receipt. Input blob 61b22d59cf1900572d4f2afa631f3a21b516c45e is checked at startup. At commit 9d5189ed44b9f253aad8357b15bcaef7de1d9dfe use research/math-fleet/workers/w10/runs/20261204T0458Z-mo511399-six-square-values/paired-parabolas-controls/single-fiber-catalog.json.