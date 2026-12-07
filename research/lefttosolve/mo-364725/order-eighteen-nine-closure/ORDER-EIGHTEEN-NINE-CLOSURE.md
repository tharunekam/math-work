# Order eighteen: coverage-nine residual closure

Ordinary mathematics conditional on the established physical incidence dictionary and the exact prior coverage-nine reduction at 799743305aba0e15a9513b1d7088c95de2b675cc (workflow 2927256fa3a9f05f83ac27350f07ea2e3491daac). Not a kernel proof of the physical geometry, a determinant ceiling, or the unrestricted original.

Use the previous notation I={a,b,c,d}, x on bc,bd,cd; y on ac,ad,cd; z on ab. The eight chosen one-external neighbors are exactly x at b,c,d; y at a,c,d; z at a,b. The seven internal covered rows already occupy two outside incidences of each x- and y-neighbor and one of each z-neighbor. The chosen neighbors have exactly sixteen outside incidences in total (seven internal rows twice, two dangling rows once). Since each chosen neighbor needs at least two outside incidences, every one has exactly two. Thus the two dangling rows are z-rows, exactly one at a and one at b. This observation concerns covered rows, not the exceptional one-external rows.

In either residual case there are exactly two distinct external-pair types E (the larger group) and D (the singleton group). The seven internal rows require a two-external coface, so x,y,z all occur in E union D. In the 2+1 case the two exceptional one-external rows meet both types; consequently E and D have a common label. In the 4+1 case we first show this below. For any label w in D minus E, every one of the three singleton cofaces (omitted pairs from its omitted triple L) has just one selected two-external ridge, and therefore needs both its one-external ridges. Its w-row has exactly one selected two-external coface and thus both possible one-external endpoints must be selected. When no extra one-external chamber has label w, all three endpoints are chosen neighbors. This forces w=x or y, and L equals its triangle. In particular no other external label can be unique to D.

## Three exceptional two-external rows, A=1 and B=8

The two exceptional one-external rows must meet the unique extra one-external chamber as well as both E and D (prior reduction). Their label is the common label v in E intersect D, so that extra chamber has label v. Let w be the label in D minus E, and q the label in E minus D. Since the internal rows use x,y,z, these three distinct labels are precisely x,y,z. The preceding singleton argument applies to w and forces L to equal its x- or y-triangle.

Each exceptional one-external row is identified by its omitted pair P and label v. To meet the singleton type its omitted pair must be contained in L. As it is exceptional (not covered by a chosen neighbor), neither of the two endpoints (i,v) for i in P is a chosen neighbor. Therefore P is a two-subset of L minus the chosen v-indices. The two exceptional rows have distinct omitted pairs. But the chosen v-indices intersect L in at least one index: if v is the other triangle they intersect in two, and if v=z they intersect in one. Thus L minus the chosen v-indices has at most two elements and admits at most one two-subset. Contradiction. No claim about signs is required.

## Five exceptional two-external rows, A=0 and B=9

The four-row group has all six omitted-pair cofaces of a single four-set J (prior reduction); each such coface meets exactly two selected two-external rows, so it needs at least one selected one-external ridge. The singleton type has all three cofaces of its triple L and needs both one-external ridges of each.

If D and E are disjoint, both labels of D are forced by the singleton argument to be x or y, with L simultaneously the x-triangle and the y-triangle. These triangles differ, contradiction. Thus their intersection has one label v; write D={v,w}, E={v,q}. The three labels v,w,q are x,y,z because the internal rows need their two-external cofaces. The singleton argument again forces w=x or y and L its triangle.

Every internal row whose label is not w must meet an E-coface: if the label is q this is immediate; if it is v, a D-coface can also cover it. We must account for that possible overlap rather than assume all v-rows meet E. The pairs of internal q-rows and those internal v-rows not in L are necessarily in J. In addition, if an internal w-row meets D then its pair is in L, and every selected E-coface must have a selected row of label v or q. Since A=0 and all one-external rows are covered, such rows are exactly the seven internal rows and the two z-dangling rows. In particular for each of the six pairs of J there must be a selected row of label v or q with that omitted pair.

We now force J=I without relying on the ambiguous internal v-row overlap. If J contains an index outside I, all three pairs in J incident with that index require distinct selected one-external rows of label v or q. No internal row has such an omitted index; only the two dangling rows could supply them. Three distinct pairs exceed two available rows. Hence J is contained in I and, as both are four-sets, J=I.

If w=x, E consists of y,z. Internal y,z rows cover ac,ad,cd,ab, leaving bc and bd. Every E-coface needs at least one selected one-external ridge; neither of the missing pairs can be supplied by an internal y,z row. Both need a z-dangling row, and each such row must be incident with b because c,d are not chosen z-indices. There is just one z-dangling slot at b. The two distinct omitted pairs cannot fit in it. If w=y, the identical argument with x,z leaves ac and ad, both needing the sole z-dangling slot at a. Contradiction.

Consequently both residual coverage-nine profiles are excluded conditional on the prior incidence lemmas. Coverage ten and eleven and the two nine-label cubic censuses remain outstanding.

## Verification boundary

The Lean candidates prove abstract finite-set and explicit normalized triangle/pair facts, not the complete physical geometry. The checker enumerates normalized singleton profiles and dangling choices after J=I; it is a cross-check of the endpoint implications, not a complete census or a Lean kernel certificate. Native strict compilation and direct axiom audit are pending. The exact original remains open.
