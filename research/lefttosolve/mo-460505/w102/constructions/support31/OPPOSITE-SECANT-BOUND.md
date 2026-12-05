# Opposite-secant refinement of the missing-pair quadrangle bound

Conditional W102 mathematics for MO 460505, independent of the Bose embedding and current hosted construction reservations. Assume the established regular elementary-abelian F3^7 translation-model hypotheses: shorts form a projective cap, each vector host is a projective plane containing exactly four shorts, each nonshort has a unique host, and each hosted short pair has a unique host. This is not a root proof or a Lean checker result.

Let T be any n-element subset of shorts. A pair is hosted if some host contains both endpoints; let M be the number of unhosted (missing) pairs in T. Write Q for the number of coplanar four-subsets of T, J for those whose four points are the short set of a host. For n>=4 put L=floor((n-2)/2).

**Theorem.** 6(Q-J) <= (L+min(L,4)) M. In particular at support n=31, Q-J <= 3M, improving the previously used 3(Q-J)<=14M.

Proof. A coplanar quadrangle has three matchings into opposite secants. Their intersection points are nonshort because no three shorts are collinear. If both secants of a matching were hosted, uniqueness of the host at their intersection would put the entire quadrangle into one host. Thus for a nonhost quadrangle each hosted pair has a missing opposite pair.

Fix a missing pair {s,t}. The line st contains exactly two additional points, both nonshort. For any coplanar quadrangle through s,t, its opposite secant intersects st at one of those two points (projective plane axiom and no three shorts collinear). If the opposite pair is hosted it must lie in the unique host of that intersection. Through a nonshort point of a host at most two distinct secants can join two of its four shorts: the secants have disjoint short endpoints, and there are only four shorts. Thus at most four quadrangles through a fixed missing pair have a hosted opposite pair.

Also any two different coplanar quadrangles through a fixed pair have disjoint remaining pairs: a third short and the fixed pair determine a unique plane, and a ternary projective plane contains at most four cap points. Hence each missing pair is in at most L quadrangles, at most min(L,4) of which have hosted opposite pair. In every nonhost quadrangle charge its missing pairs one each and charge each hosted pair once to its missing opposite. Every one of its six pairs is charged exactly once. The preceding bounds on the charge received by each missing pair prove the theorem.

The same argument applies to any specified four-composition t in a partition of T into classes of sizes S_i. For a missing pair of class type i,j, put beta=t-e_i-e_j and L_tij=0 if beta has a negative entry, otherwise min_{k:beta_k>0} floor((S_k-[i=k]-[j=k])/beta_k). If D_ij is the number of missing pairs of this type, and Q_t,J_t are the composition-specific quadrangle counts, then
    6(Q_t-J_t) <= sum_{i<=j} (L_tij+min(L_tij,4)) D_ij.
The bound applies also to classes split by a fixed residue hyperplane. Replacing 27 Q_t by F_t-13 B_t (the fourth hyperplane moment minus its rank-four baseline) yields the exact strengthened LP row
    6 F_t + 27 sum_ij (L_tij+min(L_tij,4)) hostedPairs_ij - 162 J_t
       <= 78 B_t + 27 sum_ij (L_tij+min(L_tij,4)) P_ij(S).
For an H0 pencil model subtract the fixed H0 contribution on both sides exactly as in the previous fourth-moment coupling. No feasibility of a relaxation implies a construction.

At support 31, the total version gives Q-J<=3M<=162 since M<=54. The earlier bound gave Q-J<=252. This sharpens the quadrangle-count ceiling by 90 without assuming a particular histogram, signed residue rank, or symmetry. It does not exclude a full histogram by itself.
