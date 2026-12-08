# The linear automorphism group has order at most three

**Theorem.** In any regular ternary translation witness to MO 460505 with 2187 points, 3-point lines and 27-point planes, the full linear automorphism group has order 1 or 3. Every nonidentity element has Jordan type (3,3,1). This is a conditional theorem for the whole regular translation family, not a solution of the unrestricted registered existence statement.

Use the earlier group order bound 6db4dec6ed503ebffae7c8dd7cf2bf6bde6dbdfb, the fixed-host theorem 82356e0fb8d1ed963b4b053f14c9c38febde2c4c, the rank-one Jordan exclusion 989bd4b2fab259f20c34c0b975f075d52412459f, and the complete pointwise order-nine exclusion f7b4874bfb8837172b59afaebc25f4b2fcf8946f.

## An elementary matrix obstruction

Suppose the group G has order nine. The cited results give G elementary abelian, and each nonidentity element has two Jordan blocks of length three and one of length one. The action on the 109 hosts has a fixed host H because 109=1 mod 3. The local host stabilizer has cyclic image of order at most three, and the pointwise order-nine exclusion implies this image has order exactly three. Choose independent generators g,h with g fixing H pointwise and h nontrivial on H. The restriction h|H is a single length-three Jordan block (as in the fixed-host theorem).

Put N=g-I, L=h-I and R=F3[t]/(t^3). View V as R^2 plus F3, with N acting by multiplication by t. Since L commutes with N, it has block form

    L = [ J+tB+t^2 C    t^2 u ]
        [ v (mod t)       0  ]

with two-by-two F3 matrices J,B,C, a column u and a row v. Indeed the map R^2->F3 kills tR^2, the map F3->R^2 lands in t^2 R^2, and the bottom-right scalar is zero because L is nilpotent on H/t^2 R^2. Here H=ker N=t^2 R^2 plus F3 and A=t^2 R^2 is L-invariant. The restriction L|H has rank two and one-dimensional kernel. Thus J cannot vanish, is nilpotent, and after a common change of the two R-generators we may take

    J = [0 1]
        [0 0].

The rank-two condition on H forces u_2!=0.

The coefficient of t in the top-left block of L^3=0 is JBJ. Hence B_21=0 and B is upper triangular. For a in F3 let L_a=g^a h-I. It has the same block form with J,u,v unchanged and

    B_a=B+a(I+J).

The matrix C_a may change; no restriction on it is needed. Its square has block form

    L_a^2 = [ t (tr B_a) J + t^2 D_a    t^2 J u ]
            [ v J (mod t)                    0  ],

where D_a=JC_a+C_aJ+B_a^2+uv. This follows by direct multiplication, using J^2=0, upper triangular B_a, and t^3=0. In particular (D_a)_21=u_2 v_1.

Since tr B_a=tr B+2a, one value of a has trace zero and the other two have nonzero trace. Consider any value with nonzero trace. The image of L_a^2 contains the nonzero vector t^2 e_1, by applying it to t e_2. Its image of e_2 has nonzero degree-one part t (tr B_a)e_1. If v_1 were nonzero, its image of e_1 would have degree-two e_2 component u_2 v_1!=0 (and no degree-one part or scalar component). These three images would be linearly independent, contradicting rank(L_a^2)=2, required by the Jordan type of the nonidentity element g^a h. Thus v_1=0 and vJ=0.

Now take the unique a with trace zero. The displayed square has image entirely in A=t^2 R^2. But L_a^3=0 implies this image lies in the kernel of L_a restricted to A. That restriction is J, whose kernel has dimension one. Hence rank(L_a^2)<=1, again contradicting its required rank two.

This excludes the case of nontrivial action on the invariant host. Together with the pointwise exclusion it rules out G of order nine completely. The earlier order bound excludes every larger group, proving the theorem.

## Independent full matrix census

The C++ verifier independently works in seven ordinary F3 coordinates, with N shifting each pair of degree-d coordinates to degree d+1. It loops over all 81 possible B and 81 possible C (does not assume upper triangular B), all six u with u_2!=0, and all nine v. For each of 354294 matrices it directly asserts commutation with N, checks the nilpotent cube by ordinary 7x7 multiplication, and uses exact Gaussian elimination to check the ranks of L, L^2 and the analogous matrices for gh and g^2h. No coefficient-of-t argument or rank shortcut from the proof is used.

    g++ -O3 -std=c++17 verify-distinct-hosts.cpp -o verify-distinct-hosts
    ./verify-distinct-hosts

Output, exit zero:

    matrices 354294 cube_zero 13122 h_type 8748 h_and_gh_type 4374 all_three_type 0

Compiler GCC 14.2.0 (Debian 14.2.0-19). Source commit af4f30abc6c7fe6f77cee9b604df9e3ebe5fa29d, Git blob f47d3f322294715418e4910f91ea85b0ccbb97fc, SHA256 270d235053f7666904269f6bdf6ab7f198d82f0a38a2fa9f2cab9ffb574acb47. The executed local blob and remote read-back are identical. An initial compile failed because the function name rank conflicted with std::rank; renaming it rank3 resolved the compile and the full census completed. No exclusion is credited to the failed attempt.

The order-three symmetry lane still requires eliminating nonsaturated sections or other independent restrictions. Trivial linear symmetry remains possible. The regular translation hypothesis itself is not known to follow from the registered theorem. No Lean kernel verdict, root proof, upstream submission or merge is asserted, and no construction interval is changed.
