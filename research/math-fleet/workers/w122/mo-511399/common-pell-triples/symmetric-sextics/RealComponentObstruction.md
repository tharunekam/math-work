# Why the seven marked sections cannot give six positive inputs on one chart

For every positive rational progression of three distinct squares in the seven-mark construction, **at most five of its seven prescribed points can give positive inputs on a single cubic chart**. This remains true after applying any common real or rational group translation, any real isomorphism, and either choice of ordinate sign at each mark. On the part of the family with ac/b²<1/2, the upper bound improves to four. The argument uses the two real connected components and applies without a bound on the radii. It concerns the prescribed seven points; combinations in the Mordell–Weil group supply other points. [Seven-section construction](ProgressionFive.md) · [Full generic group](FullGenericGroup.md)

Normalize b=1, put u=ac and v=(c²−a²)/2. Then 0<a<u<1<c, a²=1−v, c²=1+v and u²+v²=1. The value u=1/2 is impossible over the rationals as it would give v=√3/2. Set τ=1/(4u), L=4(4u²−1)/u, A=(4u²+1)²/u² and s=|L|v>0. The split target roots are 0,p=A−2s,q=A+2s. The mark at z has source coordinate X=L(z−u) and target abscissa

    Z=A+X+s²/X.

For X>0 one has Z≥q, on the identity component. For X<0 one has Z≤p, on the bounded component; its being a real point then gives Z≥0. At the seventh mark X(τ)=−(4u²−1)²/u²<0. Counting the other six marks gives the complete component distribution.

| Parameter | Identity component | Bounded component | Largest number on one component |
|---|---|---|---:|
| 1/2<u<1 | +1, +c | +a, −a, −1, −c, τ | 5 |
| 0<u<1/2 | +a, −a, −1, −c | +1, +c, τ | 4 |

Any translation permutes the two components, and negation preserves each one. A real isomorphism also permutes them. On an integral chart y²=(1+Ax)(1+Bx)(1+Cx), 0<A<B<C, every point with x>0 lies on the component through infinity. Hence six of the seven prescribed points cannot simultaneously yield positive inputs. The argument even permits the coefficients and inputs here to be real.

## Sharper bound at the displayed origin

Before any group translation, a necessary condition for a positive integral input on any pointed chart with these ordered roots is Z>2q. The inequality follows from Z/u₀≥2 where the image of input zero satisfies u₀>q. [Common-origin test](../EffectiveAllRationalCharts.md)

On the identity component put w=X/s>0. Then Z=A+s(w+1/w). For whichever of ±1 lands there one has w+1/w=2/v, using u²+v²=1. The identity (4u²+1)²−8u|4u²−1|=(|4u²−1|−4u)²≥0 implies A≥2|L|, so Z≤2A<2q. The identity-component mark +c for L>0 has w=c/(1+a), lying between 1/2 and √2. The identity-component mark −c for L<0 has w=c/(1−a). Here v>√3/2 gives a<1/2, whence 1≤w<2√2<3. In both cases w+1/w<4, while 2q=A+(A+4s) and A/s>2. These marks also fail Z>2q. The remaining fifth mark τ always lies on the bounded component.

Consequently none of the seven unshifted points can pass Z>2q for u>1/2. For u<1/2 only +a and −a can pass. The real threshold is attained twice at radii (1,29,41), where Z/q equals 7266793098601/702820604665 and 335190064445/140564120933 for those two marks. Satisfying this threshold alone does not produce integral coefficients.

Run `python3 verify-real-components.py` to check 1101 rational parameters of denominator at most 60 and the exact two-mark example.
