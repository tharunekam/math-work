# Global linear 3-group bound from the common-fixed-line exclusion

Conditional on the 2187-point regular ternary translation model. This extends LINEAR-AUTOMORPHISM-OBSTRUCTION.md and the complete finite cap exclusion in elementary-nine/COMMON-FIXED-LINE.md at 63f2e8262c60b47cfa6296366a1181fb092d3296.

Let G be its full group of line-preserving linear automorphisms. The earlier result proves G is a 3-group. If G is nontrivial, choose a central element z of order three (the center of a finite nontrivial p-group is nontrivial). The fixed-space argument in the common-fixed-line result shows H=Fix(z) is a 27-point vector host.

Every nonidentity element t of order three has Fix(t)=H. This is immediate if t belongs to <z>. Otherwise, z and t commute and generate a group C3 x C3. Its common fixed space is three-dimensional by the new complete finite cap exclusion. Since Fix(z) and Fix(t) each have dimension three, both equal that common fixed space.

For an arbitrary nonidentity g in G, its order is 3^a for a>=1. Its power g^(3^(a-1)) has order three. Therefore Fix(g) is contained in H. It follows that every vector outside H has trivial stabilizer in G. The orbit-stabilizer theorem now gives |G| dividing |V-H|=2187-27=2160=27*80. Thus |G| divides 27, improving the previous general bound 3^7 to 3^3.

In addition G preserves H, since z is central. The local classification gives a homomorphism G -> C3 by restriction to H. Every element of order three lies in its kernel, and any element of order nine acts nontrivially on H: its unipotent Jordan form must be one size-seven block (the earlier no-square-zero obstruction for its cube), so its fixed space has dimension one, not three. In particular, if |G|=27 and G contains an order-nine element, the kernel has order nine and exponent three, hence is elementary abelian and fixes H pointwise. If G has exponent three, it fixes H pointwise itself.

All statements are consequences of the stated conditional mathematical inputs; no new Lean checker or root proof is claimed. These constraints leave the common-fixed-host case and asymmetric models open, and do not touch any construction reservation.
