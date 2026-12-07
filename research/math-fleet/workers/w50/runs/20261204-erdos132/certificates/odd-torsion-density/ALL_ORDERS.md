# A uniform count for every regular polygon order

Let n be the number of sites, j≥5 the number of marked sites chosen among the vertices of any one regular q-gon, and R the number of realized positive distances supported on at most n unordered pairs. There is no density condition on the marked vertices inside the q-gon. For odd q one has
$$
R\ \ge\ (j-1)/2-16(n/j)^2.
$$
For arbitrary q one has
$$
R\ \ge\ (j-1)/2-100(n/j)^2.
$$
The odd-order argument is elementary. The arbitrary-order result uses the torsion-point theorem of F. Beukers and C. J. Smyth, *Cyclotomic points on curves*, in particular their result for complex polynomial coefficients. Primary source: https://webhomes.maths.ed.ac.uk/~chris/preprints/beukers_smyth.pdf .

Let B be the marked set after normalizing the reference circumcircle, and let G be the qth roots of unity. Write ℓ for the number of realized chords of B, so 2ℓ≥j−1. The number g of noncentral dihedral classes counts sites up to multiplication by G and complex conjugation, and includes the class G. Put t=n/j≥1 and u=g−1. A class splits into at most two ordinary G-cosets. As in the neighboring odd-order proof, count all actual j-by-g distance observations from one noncentral representative per class to B. There are Z≤D+1 possible values including zero. The diagonal ordered coincidence sum is at most 2j for a single row. If R<(j−1)/2 then Z≤(n+j)/2 by the general frequency budget.

## Odd order

The proved bank comparison gives ℓ≤R+4u²+6u. The Cauchy count gives j²g≤Z(2j+8u), or
$$
 ju\ \le\ tj+4(t+1)u .
$$
If j≥16(t+1), then u≤4t/3. Consequently 4u²+6u≤64t²/9+8t≤16t². When j<16(t+1), (j−1)/2<8(t+1)≤16t² already. The case R≥(j−1)/2 is immediate. This removes the size hypothesis of the first half-survival statement and improves its uniform error.

## All orders

A Laurent polynomial
$$
 a+bx+c/x+dy+e/y
$$
with bcde nonzero has Newton polygon of area two. Beukers–Smyth therefore bounds its number of torsion pairs by 44 unless it contains a torsion translate of a one-dimensional subtorus. To check the exception, substitute x=ξz^i, y=ηz^j with roots of unity ξ,η and coprime integer exponents not both zero. If the absolute exponents differ, the highest positive exponent of the resulting Laurent polynomial has a single nonzero coefficient. This also covers one exponent zero. If their magnitudes agree, they are nonzero, the constant term forces a=0, and multiplying the two remaining cancellation identities gives bc=de. Either a≠0 or bc≠de therefore rules out the exception. Multiplication by a monomial does not change the nonzero-coordinate solutions or the polygon area.

For two representative observers at different radii the constant coefficient of their spoke coincidence equation is the nonzero difference of squared radii. There are at most 44 ordered coincidences. Equal-radius distinct dihedral classes have none on G, by the cosine identity. Cauchy gives j²g≤Z(2j+44u). For a bank from any two noncentral ordinary cosets of radii r,s against the reference old chords the exceptional equalities would require 2−r²−s²=0 and r²s²=1, hence r=s=1. Apart from that case there are at most 44 ordered torsion pairs. Every distinct positive matched old length contributes at least two pairs from the two inverse old exponents, except possibly the unique diameter exponent −1. Thus a bank can spoil at most 22 distinct positive old lengths. A pair of same-radius-one sites at any given old distance is already covered by the total degree-two bound on the unit circle.

Each nonbase dihedral class has at most two internal banks up to conjugation and at most one bank against the base. Two other dihedral classes have at most two banks between them. Exclude also the single possible old distance one. For every remaining old length the unit-circle edges and the central edges to its distinct radial shell have total multiplicity at most n. Hence
$$
 \ell\ \le\ R+1+66u+44\binom{u}{2}=R+1+22u^2+44u .
$$
If R<(j−1)/2, the Cauchy inequality gives ju≤tj+22(t+1)u. At j≥88(t+1) we get u≤4t/3 and 1+22u²+44u≤100t². At j<88(t+1) one has (j−1)/2<44(t+1)≤88t². This proves the unconditional all-order estimate.

In particular if j/n is bounded below, at least j/2 minus a constant number of distances are rare, regardless of q and of all the other site positions. More generally the error is o(j) whenever j/n^(2/3) tends to infinity. A regular odd polygon attains exactly (j−1)/2 rare distances with n=j. These conclusions concern sites with a shared finite rotation group. Arbitrary points of a common circle need not have that property.

The odd and all-order proofs use respectively the 8- and 44-pair incidence bounds, with separate dependencies. They have not been recorded as a complete native proof of this combined theorem. The unrestricted Erdős 132 root remains open.
