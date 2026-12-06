# Every radius from the two primitive column marginals

For a subset X of the original SL₂(ℤ/n), n>2, let h(v) and j(v) be the numbers of its elements with first and second primitive column v respectively. Put m(t)=min(n,t+2) for t>0 and m(0)=0. On the primitive vector space V, let L={S,S⁻¹,T,T⁻¹}. Define

    M(v) = max( m(h(v)), max_(A∈L) h(A⁻¹v), j(v), j(−v) ).

The exterior of the full closed bilateral marked neighborhood of X has size at least Σ_v (M(v)−h(v)). Indeed right translations retain the first column and have the closed n-cycle bound, whereas each left translation or left rotation sends all sources with first column A⁻¹v injectively to v. For right S and S⁻¹ the new first column is respectively the former second column and its negative. All these targets use the same fibre at v, so their maximum is justified, and distinct v give disjoint physical matrices. With X the global closed ball or the global upper tail, the whole exterior lies in the next or previous original sphere respectively. This gives both adjacent lower bounds without any sign-symmetry restriction, at even and odd and composite moduli alike.

For even n apply the same open-neighborhood argument to the sources of parity p=r mod 2, as in column-cylinder-isoperimetry.md: replace m(h(v)) by min(n/2,h_p(v)+1) for nonempty p-fibres and zero otherwise, and replace the remaining counts by their p-fibres. Subtract h_(1−p)(v) from the resulting M_p(v) and take the positive part before summing. All candidates now have the opposite parity, so the complementary parity fibre is the only occupied obstruction. The original first-column cylinder case uses the two left rotations, and can be improved in two stages by adding the left shears and then the second-column counts. The first full shape was sharp for its restricted four moves. This extended expression need only be a lower bound for the enlarged marked family.

The cumulative first- and second-column histograms of 97 exact walks, 3≤n≤99, give these comparisons. There are 1,714 rank gaps before the first recorded global mode and 687 afterwards. Counts use the derived bound on the unknown adjacent size, compared only to the source sphere size.

| Input | Ascending comparisons certified | Descending comparisons certified |
|---|---:|---:|
| First-column four-row cylinder | 1,305 | 424 |
| First-column with left shears | 1,332 | 455 |
| First-column with left shears and even parity strengthening | 1,376 | 501 |
| Both primitive columns, all eight physical left/right marks | 1,346 | 457 |
| Both columns with even parity strengthening | 1,390 | 506 |

More generally, for any primitive column x and chosen source family X write h_X(x,v)=#{g∈X:g x=v}. A left A move supplies h_X(x,A⁻¹v) targets, a right B move supplies h_X(Bx,v), and summing the maximum over v always gives a genuine closed-neighborhood lower bound. At x=(1,0), the two right translations fix x and their joint action inside each fibre is precisely the cycle contribution that improves on the individual maxima. Inversion-symmetric balls and upper tails have h_X(x,v)=h_X(v,x). The measurements use only the two specified columns.

Reproduce the full original sphere and derived bounds with `node verify-two-column-profile.mjs`. The unresolved middle comparisons are visible in the attached per-radius data; the finite results do not establish full unimodality at unbounded modulus.
