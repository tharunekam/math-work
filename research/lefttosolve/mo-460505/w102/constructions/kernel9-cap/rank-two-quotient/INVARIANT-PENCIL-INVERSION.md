# Affine pencil inversion for the last gamma-zero elementary-nine profiles

Conditional regular ternary translation model (2187,3,27), residual (beta,gamma)=(0,0), not the registered root. Inputs: FIXED-HOST-ORBIT-BUDGET.md, WEIGHTED-MOMENT-OBSTRUCTION.md, CHART-PROFILE-AND-GAMMA-ONE-OBSTRUCTION.md (ae12d143b33476018b0ca80ec0020879a5fec05f), B2-INVARIANT-HYPERPLANE-PROFILES.md (d4dacb110ce297b376e03e025ceaf393e7ba98b4), and ../../WEIGHTED-CAP-SECTIONS.md.

For every t chart let f_t(d) be the total short weight of its orbits with r=d. The nine K-invariant hyperplanes r=lambda(t) are indexed by the affine plane of functionals lambda in Hom(T,F3). Every chart gives a parallel class of three affine lines lambda(t)=d in this plane. Let n_t(d) count size-three non-H host orbits of rank-one t projection in chart t with exterior r coordinate d at the normalized t. The fixed-host budget proves these stabilized hosts meet H in J, and their E-intersection has r=0 because gamma=0. Hence every member of such an orbit is contained in precisely the three hyperplanes lambda(t)=d; conversely no member lies in another invariant hyperplane. Let F_t count free rank-one host orbits in chart t, and define C_t=sum_d f_t(d), N_t=sum_d n_t(d).

The established section budget gives
    C_t = 3-B+3 F_t+N_t,
    sum_t C_t=12-B, sum_t N_t=A, 9B=9 sum F_t+3A.
Here A=0 or 3, B=1 or 2, and W_J=6 or 15. For each lambda, let n(lambda)=sum_t n_t(lambda(t)) and k(lambda) count the free host orbits contained in its hyperplane. The hyperplane count is a=3n+9k, with a<=17. Therefore k(lambda) is binary, and if n(lambda)=3 then k(lambda)=0. Write R=(24-W_J)/9, an integer equal to 2 or 1 respectively. The section weight identity gives
    sum_t [f_t(lambda(t))-n_t(lambda(t))]=R+3 k(lambda).

Set K0={lambda:k(lambda)=1}, an actual subset of the nine affine points, not a putative cap. Summing the last identity over lambda and noting each cell appears three times gives
    |K0|=12-B-A-3R.
For each fixed chart line L={lambda:lambda(t)=d}, all other chart evaluations range bijectively through F3 on L. Sum the identity over L, divide by three, and substitute C_t-N_t above. This yields the exact inversion
    f_t(d)-n_t(d)=|K0 intersect L| + R - 3 + A/3 + F_t.
The identity uses no search and holds for every realized residual profile. Conversely if cell totals and the number of points of K0 satisfy these formulas, the affine incidence identity (each point is on one line in each parallel class; any distinct two points lie together on exactly one line) reconstructs the original hyperplane weight formula. Nonnegative weights, actual cap and host realization still need separate enforcement.

## A=0, B=1

Then W_J=6, R=2, |K0|=5, and exactly one rank-one free orbit occurs. Call its chart special. Its C_t=5 and the three ordinary charts have C_t=2. The special chart cell weights equal the line intersection sizes |K0 intersect L|, while the ordinary weights equal |K0 intersect L|-1. Consequently the complement M of K0, of size four, contains no complete affine line in any ordinary direction. It is either an affine quadrangle (no collinear triple), or a line of the special direction plus a point outside that line. A four-set cannot contain two full lines: intersecting lines have union of size five and parallel lines have union of size six. There are binom(9,4)=126 four-sets, 12*6=72 with a full line, hence 54 quadrangles. Exactly 3*6=18 of the sets with a full line have it in the special direction. The full invariant-hyperplane weight relaxation is thus exactly 72 labeled configurations, with weights uniquely reconstructed by the formulas, instead of the 4536 raw cell tuples. No affine equivalences were assumed.

An independent direct JavaScript loop over the 21*6^3 raw cell compositions of totals (5,2,2,2) evaluated D=sum f_t(lambda(t)) on all nine functionals. Keeping D in {2,5} gave 72 distinct arrays, with 54 missing quadrangles and 18 missing sets containing a line in the special direction; this agrees with the incidence proof. The code is appended below.

## A=3

Now R=2 gives |K0|=3-B, i.e. two occupied free-orbit hyperplanes when B=1 and one when B=2. The exact inversion simplifies to f_t(d)=n_t(d)+|K0 intersect L|+F_t. In particular every cell used by a stabilized orbit must carry at least its stabilized-orbit multiplicity in short weight. When R=1 (W_J=15), B=2 and |K0|=4; f_t(d)=n_t(d)+|K0 intersect L|-1+F_t. A cell without stabilized multiplicity or a free rank-one orbit in its chart must then have a point of K0 on its line. In both cases K0 avoids every lambda where n(lambda)=3. These formulas pin the weight distribution from finitely many orbit labels and a subset of the nine affine points; they do not require enumerating arbitrary weight assignments.

## Independent replay for A=0, B=1

    const comps=n=>Array.from({length:n+1},(_,a)=>Array.from({length:n-a+1},(_,b)=>[a,b,n-a-b])).flat();
    const P=Array.from({length:9},(_,i)=>[Math.floor(i/3),i%3]);
    const forms=([x,y])=>[x,y,(x+y)%3,(x-y+3)%3];
    let records=[],hist={};
    for(const a of comps(5))for(const b of comps(2))for(const c of comps(2))for(const d of comps(2)){
      const f=[a,b,c,d], D=P.map(p=>forms(p).reduce((s,v,i)=>s+f[i][v],0));
      if(D.some(z=>z!==2&&z!==5))continue;
      const missing=P.filter((p,i)=>D[i]===2),dirs=[];
      for(let i=0;i<4;i++)for(let v=0;v<3;v++)
        if(missing.filter(p=>forms(p)[i]===v).length===3)dirs.push(i);
      hist[JSON.stringify(dirs)]=(hist[JSON.stringify(dirs)]||0)+1;
      records.push(D.join(""));
    }
    if(records.length!==72||new Set(records).size!==72||hist["[]"]!==54||hist["[0]"]!==18)
      throw Error("unexpected invariant-pencil profile");
    console.log(JSON.stringify({count:records.length,hist}));

No Lean acceptance or unrestricted existence conclusion. This is an independently replayed arithmetic-geometric reduction of the residual symmetry model; all constructive lane reservations remain unchanged.
