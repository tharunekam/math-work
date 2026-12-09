# A further saving for double stars with two nontrivial pendant fans

The common-side fan geometry, opposite-family monotonicity and minimum-angle leaf pair already appear in `../diameter-gap-star/all-joined-double-stars-six-diameters.md`. That paper gives the stronger general bound e_L+d≤n+6 and therefore covers the rarity consequence below. This note is a shorter conditional count retaining the penultimate spoke degrees.

In the notation of `double-star-rare-bound.md`, if both b_o≥2 and b_p≥2, subtract one more from its upper bound for e_L. In particular two rare distances follow when the total pendant excess is at least two in this case.

Normalize D=1 and place o=(0,0) and p=(1,0). Each pendant edge at o must properly cross every pendant edge at p. Their tips therefore all lie in the same open half-plane of op. Reflect it above the axis. The two lists of tips have the form X(α)=(cos α,sin α) and Y(β)=(1−cos β,sin β), with 0<α,β<π/3. Indeed the distance from a pendant to the opposite center is at most L<1.

The squared distance from X(α) to Y(β) is 3−2cos α−2cos β+2cos(α+β). Its derivative in α is −4cos(α+β/2)sin(β/2)<0, since α+β/2<π/2. The same holds in β. Consequently at most one pair across the two pendant lists realizes L. It must join their respective minimum-angle tips x and y.

Both lists have at least two tips. The tip x is strictly angularly between p and the maximum-angle o-tip. For every site z of B outside the p-pendant list, the distances from z to p and to the maximum-angle o-tip are at most L. The strict semicircle inequality shows |z−x|<L. Thus x has no L-neighbor in B apart from y. Symmetrically y has none apart from x. Neither x nor y was removed by the previous inactive sets: each is angularly extreme among its own D-spokes, and has distance strictly below L to the opposite center because its own larger-angle tip has distance at most L to that center.

Delete x and y in addition to the previously inactive pins. This discards at most one L-edge. Hopf–Pannwitz on the remaining B therefore gives an upper bound one smaller than the earlier estimate, as asserted. If the pair xy itself is shorter than L, the improvement is two.
