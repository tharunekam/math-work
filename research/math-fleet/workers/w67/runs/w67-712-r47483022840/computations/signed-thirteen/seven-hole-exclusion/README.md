# Thirteen ordinary colours with seven holes cannot have signed score 161

The setting is a directed graph on thirteen colours and an ordinary tetrahedron-free 3-graph. Each triple is ordinary, a hole, or a fork with two arcs from one source. Write F=E−H and T=E−2H. This proof excludes E=168,H=7 at the previously established ceiling F13≤161. It is a finite native certificate. The upstream theorem and a Lean bridge for these censuses remain open.

## Required lower-order results

We use F12≤124, T12≤120 and the exclusion of E128/H4 at twelve points, as well as the following equality statements for E129/H5 on twelve. Every vertex of such a system has signed degree 31 and lies on at most two holes. For any vertex j on two holes, its signed pair codegree with k is at most 6, and at most 5 when k still lies on two holes after removing j. The first statements were proved by the complete E100/H5, E98/H4, and E99/H5 extension checks (2,384 E99 ordinary parents, 9,054 orientations, 83,942,925 eligible terminal attachments). The second pair cap follows on deleting j, giving E96/H3 at eleven points: its T-degree at k is at least 24 and, if k lies on no remaining hole, at least 25 by the E72/H3 marked restoration. At two remaining holes this implies q≤5, at one q≤6, and at zero q≤6. The E96/H3 exclusion with an isolated ordinary-degree-24 point used 3,989 E72/H3 assignments and 16,015,835 matching attachments. The proof uses these conditional implications even if no E129/H5 system exists.

## Regular double-hole vertices

The signed degree r_i equals 37+s_i by F12≤124, with nonnegative integral s_i summing to 2. Call s_i=0 regular and every positive s_i special. The hole degree h_i obeys h_i≤3+s_i from T12≤120. A regular vertex cannot have h_i=3, since deleting it gives E128/H4. Thus regular vertices have hole degree zero, one or two. Denote the set of regular vertices of hole degree two by D, and k=|D|. A double vertex always exists by summing the 21 hole incidences: if D were empty the upper bounds would give at most 12+5=17 or 11+4+4=19.

Deleting i in D leaves E129/H5. Consequently h_v−h_iv≤2 for all v≠i and every signed pair codegree involving i is
  q_iv=r_v−31=6+s_v.
Thus c_iv=q_iv+h_iv and the number of forks on this pair is 5−s_v−2h_iv.

Two doubles i,j with disjoint incident-hole sets leave j on two holes after i is deleted. For any third vertex v, in this deletion the pair jk (k=v) has signed codegree q_jv−w_ijv, where w is the F-value of the removed triple (1 ordinary, 0 fork, −1 hole). The local bounds above imply w_ijv≥s_v; if v still lies on two holes after deleting both doubles then w_ijv≥1+s_v.

If a single special v has s_v=2, nonnegative pair fork counts give h_iv≤1 for every double i. Since h_v−h_iv≤2, h_v≤3. With z isolated regular vertices, the incidence count gives k=9−h_v+z≥6. A double meets at most four other doubles in its two holes, so some two doubles are disjoint. The inequality w_ijv≥2 is impossible. Both specials therefore have s=1.

Suppose a special v lies on four holes. Each double lies on two holes together with v, giving c_iv=9 and zero forks on that pair. For any two doubles i,j, c_ij≥6. An ordinary triple in thirteen colours has sum of its three pair codegrees at most 23: for each of the other ten colours at most two of the three possible extensions are ordinary, and the distinguished triple contributes three. Thus vij is not ordinary, since its sum would be at least 24. All other doubles must consequently be among the two holes on vi, and k≤3.

The second special u cannot also lie on four holes, because both distinct holes of every double i would then be the identical triple uvi. Thus h_u≤3 and k=6−h_u+z≥3, where z counts isolated regular points. Necessarily k=3 and h_u=3. Each double must meet u as well as v in a hole. In the four holes on v, the eight other slots would have to contain six double incidences and at least three u incidences, an impossibility. Both special hole degrees are at most three.

## Finite hole patterns

Label the seven holes. Give the two specials incident-label sets A,B of sizes at most three. Each member of D is an edge of a loop-free multigraph on the seven labels. Distinct vertices may give parallel edges. The remaining slots in each hole are filled with distinct regular degree-one vertices, and regular isolated points complete the thirteen.

Every double edge e satisfies |A minus e|≤2 and |B minus e|≤2. If e,f are disjoint then |A minus (e union f)| and its B analogue are at most one, since w_ijv≥1+s_v is impossible at a special v. For every such pair the triples with either special are ordinary. Three mutually disjoint double edges would also form an ordinary triple by the same local bound. Together with either special they would give a tetrahedron, so the matching number is at most two.

The primary generator quotients the multigraph edges under all hole-label permutations preserving the two special sets up to exchange. An independent enumeration with no partial canonical pruning visits 941,919 states and finds 802 labelled terminal configurations under fixed A,B representatives. Explicit mapping under all 5,040 hole-label permutations verifies that these are precisely 42 isomorphism classes, with 10,11,12,6,3 classes for k=4,5,6,7,8. Hole triples must be distinct in both enumerations.

## Exact integer certificates for ordinary triples

In each of the 42 classes take one variable in [0,1] for each orbit of individual ordinary triples under automorphisms of the marked hole family. A putative system yields such variables by averaging the ordinary incidence indicators. All the inequalities below hold before averaging in every automorphic image.

The constraints are ordinary vertex degrees 37+s_i+h_i; pair codegrees 6+s_v+h_iv at every regular double i; and, on other pairs, the upper bounds from the eleven-point deletion and the number of non-hole triples. Forced ordinary triples of disjoint doubles with either special get value one. Designated holes get zero. For each induced set we use the established ordinary cap at its size and retained hole count. The proof uses the selected constraints written in the certificate; some small-H caps, including E11/H0≤89, may be weakened whenever the selected bound stays valid. That latter cap is independently reproducible from tree 121d45c77272a10b8270f978b865d865948154c8. The complete small signed-endpoint packets, including T10≤66 and E97/H3 excluded, are in the W67 signed-twelve, signed-eleven, and signed-thirteen research directories.

The final family of constraints uses an unconditional upper M on the sum of the three codegrees of a triple absent from the ordinary family. We may take M equal to the smaller of 30 and the sum of its three pair upper bounds; if the triple is absent, its ten outside extensions give at most three each. When it is ordinary the sum is at most 23. For M>23, write the linear inequality
  sum of three codegrees + (M−23) times ordinary indicator ≤ M.
Each actual system satisfies it, so the same holds after averaging.

For each case, multiply the indicated inequalities by their nonnegative integer weights and combine the coefficients by orbit. The exact lower bound on the combined left side is the sum of all negative column coefficients, since every orbit variable lies in [0,1]. This integer exceeds the combined right side in every case. The 42 certificates use 1,410 inequalities in total and gaps from 16,651 to 1,999,959. The independent replayer reconstructs every selected bound and coefficient by enumerating all 286 labelled triples. It independently maps orbit representatives by actual hole permutations and compatible bijections of colours, verifies all 286 are covered exactly once, and computes all arithmetic using integers. A floating-point solver was used only to discover multipliers.

Run `node replay.js` to verify the independent 802-to-42 roster and all 42 contradictions directly, without an LP solver. Run `node primary-roster.js` for the independent canonical construction. The retained exact computations ran in V8. The native certificate assumes the stated hereditary inputs; no Lean proof of the original theorem is claimed.
