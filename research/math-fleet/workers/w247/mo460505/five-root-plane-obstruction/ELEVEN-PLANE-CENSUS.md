# Eleven prescribed rooted planes on three layers

Take eleven translated copies of a labelled STS(13) with a fixed common root. Their six root rays occupy three direction layers in multiplicities 3, 2, 1. In the two normalized supports studied here their starting positions modulo eleven are (0,1,3), (0,d), (0), for d=4 or 5. Opposite endpoints of each ray lie in distinct physical point layers. The eleven local tables together specify 67 points. The ambient Steiner geometry is allowed to be asymmetric.

Exactly **26,197 of the 28,800** labelled-table and support representatives already violate the 13-plane requirement under direct three-point closure. This leaves 2,603 representatives whose partial hulls pass this test. The positive count records consistent partial tests, not existence of completions.

| Local STS(13) | d | Labelled representatives | Fail direct hull/intersection test | Pass |
| --- | ---: | ---: | ---: | ---: |
| Noncyclic | 4 | 12,480 | 11,324 | 1,156 |
| Noncyclic | 5 | 12,480 | 11,358 | 1,122 |
| Cyclic | 4 | 1,920 | 1,745 | 175 |
| Cyclic | 5 | 1,920 | 1,770 | 150 |

For each STS(13) template, the program enumerates its full automorphism group by all possible images of one noncollinear generating triple and verifies the 26 blocks under each candidate. The group sizes are 6 and 39 respectively. It then takes root representatives under these groups, assigns all six root rays bijectively to the given support, and chooses the endpoint orientations. Quotient by simultaneously reversing the two physical endpoint layers over each direction layer and by the stabilizer of the template root. Each canonical labeling is used once.

For the resulting family of eleven prescribed planes, take two points determining a known line in one plane and any point outside that plane. The two starting endpoints can be chosen arbitrarily on the line, because their product is its third point. Translation permutes the explicit eleven-plane partial table, so it suffices to use lines in copy zero. A triple which starts without a known pair cannot grow under the partial table; a triple lying in one plane stays there. Repeatedly apply every prescribed pair product. Reject a hull with fourteen points, or one containing a noncollinear triple of one prescribed plane and a point outside it. The latter condition follows from unique determination of a 13-plane by its noncollinear triples. The program checks all overlapping pairs agree before doing any search.

The computations here do not assume that translation extends from the eleven prescribed planes to an automorphism of a full solution. The stronger cap and periodic-completion filters available under a global order-eleven automorphism are separate. The five-plane witness in this directory is a subconfiguration of one of the rejected noncyclic layouts.
