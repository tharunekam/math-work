# Common-host q=84: large-class incidence budget

Conditional on W102's regular elementary-abelian ternary translation model, common-host weight-21 reduction. Original geometry and constructive ownership remain with W102 and prior contributors. This extends PLANE-INCIDENCE-REFINEMENT.md, LARGE-CLASS-CAPACITY.md and PROJECTION-RESIDUE-OBSTRUCTION.md. No unrestricted root conclusion.

**Theorem.** At q=84, the earlier upper bound D<=56 improves to D<=45. If any projection class has multiplicity at least four, D<=44. Consequently D=45 forces fifteen triple classes. The all-triple case is not excluded.

## Defect and size-five restrictions

Write E=3, U for the number of neither-labelled charts, u(C) for their indicator, b(C) for baseline incidence, and v(C)=b(C)+e(C) so r(C)=3v(C). As before b<=2+u, sum e=3, and U<=8. Both defect masses F_i are positive multiples of three and their sum is 30-3U. If U=7, both masses are <=6 and hence pointwise tripled by small-mass rigidity. Their difference g_s-g_t is then pointwise tripled, but the disjoint pure deficits are bounded by two, so both vanish, forcing both masses to equal E=3, a contradiction. If U=6, the pair (6,6) is excluded in the same way, and (3,9) is excluded by MASS-NINE-DEFECTS.md's joint bound. Thus U is one of 0,1,2,3,4,5,8. At U=8 both masses equal 3, pure deficits vanish, and e is pointwise tripled, hence concentrated at one chart.

For a projection plane P of multiplicity m, the local incidence inequality is
    4m+l_P <= 11+U_P+E_P,
where l_P counts weighted line intersections with other distinct planes, and U_P,E_P are the actual chart budgets on P. It follows that m<=5. If m=5, U=8, l_P<=2 and U_P>=6. Such a plane contains the unique residual chart (otherwise U_P<=8<9). Two size-five planes could only intersect in one point, since a line would contribute five to l_P. Their union would contain at least eleven neither-labelled points, contradicting U=8. Furthermore every size-four plane must contain the residual chart: otherwise it needs at least five neither points, and intersects the size-five plane in only one point (a line would contribute four to l_P). Their union would contain at least ten neither points, impossible. At the residual chart r<=18, so the number n4 of size-four planes is at most three in the presence of a size-five plane.

## Shared incidence capacity

Let n_i be the number of distinct projection classes of multiplicity i, i=1,...,5, and H=n4+n5. At each chart let p,t count distinct incident large (size>=4) and triple classes, respectively. They obey 4p+3t<=3v. Every pair of distinct projective planes in PG(4,3) meets in at least one point. Therefore
    choose(H,2) <= sum choose(p,2),
    H*n3 <= sum p*t,
    choose(H,2)+H*n3 <= sum (choose(p,2)+p*t).
For v=0,...,6, the exact maxima of the three summands over nonnegative integers p,t are respectively
    (0,0,0),(0,0,0),(0,0,0),(1,1,1),(3,2,3),(3,4,6),(6,6,9).
Since v<=2+u+e, the summands are bounded by u+2e,u+2e,u+3e, respectively (check u=0,1 and e=0,1,2,3). Summing gives the upper bounds U+6,U+6,U+9. If U=8, e is concentrated, so the table improves these to U+5,U+5,U+8, whether the residual chart is neither-labelled or not.

Summing the local plane inequality over all large planes, dropping the nonnegative line counts, gives
    5*n4+9*n5 <= sum p*(u+e) <= 2U+14.
Indeed p<=floor(3v/4), and (u+e)*floor(3(2+u+e)/4) <= 2u+f(e), where f(0),f(1),f(2),f(3) are 0,4,7,14. Any allocation of the three units has sum f(e)<=14.

For one fixed large plane, each other triple or large class consumes at least three incidences at an intersection chart. Its capacity at a point is floor((3v-m)/3)=v-2 for m=4,5 (all points on this plane have v>=2). Summing and using b<=2+u yields n3+H-1<=U+3.

## Exact arithmetic conclusion

Use  sum i*n_i=45, D=n2+3n3+6n4+10n5 and the preceding constraints. The existing mod-three residue argument applies without change with a=n1+n4 positive and b'=n2+n5 negative classes: either a+b'=0 or >=6; equality six requires (a,b')=(3,3), with all six planes meeting pairwise in lines as in PROJECTION-RESIDUE-OBSTRUCTION.md. Their weighted line contribution is at least 33 (the minimum weights 1 and 2). The existing moment upper bound is M=126+9U+3*floor((24-3U)/2)+27, hence require 4D<=M, or 4D+33<=M for six nontriples.

The finite loops in q84-large-class-budget.mjs exhaust every integer partition and U above. They retain 3201 relaxed rows; the maxima of D are 45 with no large class, 44 with size-four but no size-five, and 45 with size-five. Exactly two large-class rows attain 45, both U=8:
    (n1,n2,n3,n4,n5)=(3,2,11,0,1), (0,11,2,3,1).
The first has precisely six nontriples, so the size-five plane meets all other five nontriple planes in lines. Its l_P is at least 3*1+2*2=7, contradicting l_P<=2. The second has all four large planes through the unique residual chart, using 5+3*4=17 incidences. The total there must be divisible by three and at most 18, hence exactly 18. One further singleton incidence would be needed, but n1=0. This is impossible. Thus D<=44 whenever H>0; otherwise D=45-(n1+n2)<=45 and equality requires all triples.

The JavaScript enumeration was executed in the connector runtime and independently replicated by local Python integer loops: 3201 rows, same three maxima and two endpoints. Source read back at f65168f894662c4524d29730a888f468c1539877, blob f52d3c18c1266b037daaa3a565c220a27046dc98. This is an arithmetic relaxation, not an exhaustive geometric census. Independent owner review and Lean formalization remain required. No new filing or root solution.
