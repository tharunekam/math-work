# Exactly nine signs of the record ninth row can be matched while avoiding a zero through radius 17/20

Let F(t)=1+sum_{j>=1}a_j t^j range over all signed rows, independently of the interval-support conditions on a full nine-row product. The largest initial segment of the degree-136 record's ninth row that can occur in an F nonvanishing throughout |t|<=17/20 is exactly nine nonconstant signs.

For the upper bound, the eight exhaustive tenth-sign cases in the earlier ninth-row obstruction (tree 2620e2c6019f0b20be45cb9a4b8107fa0dacd612, paper 1f4f347a5caec69645c709af2badfa81cc7017c1) force a zero of the row in one of their displayed Rouché disks. Each satisfies x²+y²<(850−d)² when its centre coordinates and radius are in thousandths. Hence every continuation of the ten-sign prefix has a zero strictly inside the indicated circle. This part only uses the row-zero half of that earlier proof.

For the lower bound repeat the 27-sign block whose constant sign is + and whose remaining word is

    -+-++--+++--++--++-+++--++

The full row is P(t)/(1−t^27) with P its 26th-degree sign polynomial. Its first nine signs match the record; the tenth differs. To verify nonvanishing, put Q(z)=20^26 z^26 P(17/(20z)). All its roots are strictly inside the unit disk if and only if P has no roots in the closed disk of radius 17/20. For a real-coefficient polynomial Q(z)=sum_{i=0}^n q_i z^i, when |q_0|<|q_n| take the reduced polynomial

    [q_n Q(z)−q_0 z^n Q(1/z)] / z.

Multiplication or division by a nonzero scalar preserves roots. If the reduced polynomial has all its n−1 roots strictly in the unit disk, then Q has no unit-circle roots, as such a root would remain in the reduced polynomial. On that circle the reversed Q has the same modulus as Q, so Rouché shows that q_n Q and z times the reduced polynomial have the same number of interior roots. Thus Q has n such roots. This backward induction applies since all 26 strict inequalities are verified over the integers, dividing by polynomial content after each reduction, and the terminal constant is nonzero.

Run node verify.cjs. The checker verifies all disk inclusions in the original receipt and the exact integer recursion. The lower-bound example is a single signed factor. It does not assert flatness with any eight companion factors, or rule out an obstruction to the nine-sign parent using zero domains outside |t|<=17/20.
