# A sharp interval bound for every affine encoding of the high moments

The lower logarithmic exponent in [SubfieldMomentGrowth.md](SubfieldMomentGrowth.md) is optimal throughout the quadratic-field construction, including all invertible prime-field affine changes of its high coordinate system. The estimate below also applies to incomplete moment blocks and variable low tags.

Let h≥2 and p>h be prime. Write K=F_{p²}. The high moment vector is

    v(a)=(a,a²,…,a^{h−1}) ∈ K^{h−1} ≅ F_p^{2h−2}.

Apply an arbitrary invertible F_p-affine transformation to this vector, take the ordinary digit representatives of all coordinates, and encode them in any order in an integer H(a) with radix b≥p. For any common integer translation C, low radix L≥1 and arbitrary low payloads 0≤z(a)<L, put x(a)=C+L H(a)+z(a). Then for every interval I of length X the number of fresh sites in I is at most

    (h−1) (2 + X / (L b^{h−2})).

Indeed fix the quotient floor(H(a)/b^{h−2}). All but the lowest h−2 digits are fixed. Their inverse image under the affine map is an F_p-affine subspace of dimension h−2. Its K-affine span also has dimension at most h−2. Every h distinct vectors v(a) are affinely independent over K, because the h×h matrix with rows (1,a,…,a^{h−1}) is a Vandermonde matrix with nonzero determinant. At most h−1 parameters therefore occur for this quotient. Moreover the quotient equals floor((x(a)−C)/(L b^{h−2})), since 0≤z(a)<L. A length-X interval meets at most 2+X/(L b^{h−2}) such quotient blocks. This proves the bound. For h=2, zero free high digits give one possible parameter, as required.

Consider successive quadratic-field stages with old endpoint R comparable to p², low radix L comparable to p² and b comparable to p. Suppose new integer sites lie above the preceding endpoint and each stage reaches physical height comparable to p^{2h}, so later stages cannot add sites below the test height. A B_h seed in [0,R] has O_h(p^{2/h}) sites by counting all h-term sums. Taking X=floor(p^{h+2/h}), strictly between consecutive endpoints for large p, the entire infinite row therefore satisfies A(X)=O_h(p^{2/h}). Its lower logarithmic exponent is at most 2/(h²+2). A uniform positive lower bound at any larger exponent is impossible for this construction family. The subfield-first coordinate order and full parameter set in the companion note attain this upper bound.

The group argument only uses affine independence of h graph sites, so the same interval formula holds over any finite extension of F_p. The exponent stated here uses specifically the quadratic size relationship R,L≈p² and the next endpoint of order p^{2h}. The proof does not assert an upper bound of this size for general B_h sets.
