# Five invariant-hyperplane weight profiles when A=0 and B=2

Conditional result for the residual (beta,gamma)=(0,0) regular ternary translation model, not the registered root. Inputs: CHART-PROFILE-AND-GAMMA-ONE-OBSTRUCTION.md (ae12d143b33476018b0ca80ec0020879a5fec05f), WEIGHTED-MOMENT-OBSTRUCTION.md, RANK-ONE-PROJECTION-PACKING.md, and ../../WEIGHTED-CAP-SECTIONS.md.

Suppose all non-H hosts are free under K (A=0) and W(H)=18 (B=2). The prior results give W_J=6, two large charts with four short orbits and total weight 4 each, and two small charts with two short orbits and total weight 1 each. All nine hyperplanes r=lambda(t) are K-invariant because gamma=0, and meet H in J. For a chart t, define its three-cell vector f_t(d) as the sum of the nonnegative integral weights of the selected outside short orbits with r=d (r is constant on an orbit). The two small charts each have exactly one positive-weight orbit of weight 1. A linear coordinate shift of r by a functional of t sends both their d labels to zero, since the two small chart directions are independent. Choose coordinates x,y on the space of functionals lambda by evaluation at these small chart representatives. Normalize the other chart representatives to their sum and difference; changing a projective representative also negates d, and does not affect its weight.

Let f,g be the three-cell vectors of the large charts in this normalization. They have nonnegative integer entries summing to 4. For each (x,y) in F3^2 the short-section weight and number a of contained hosts are exactly

    D(x,y) = [x=0]+[y=0]+f(x+y)+g(x-y),
    W = 6+9D,   a=3D-6.

No such hyperplane contains H, and all other host orbits have size nine. Consequently a is a nonnegative multiple of nine. The general hyperplane theorem gives a<=17. Hence D is 2 or 5; the sum of D over all nine functionals is 30, so precisely four hyperplanes contain nine hosts apiece and the other five contain none.

**Exact classification.** The only possibilities for (f,g), with coordinates ordered 0,1,-1, are

    (0,2,2) / (0,2,2)
    (1,0,3) / (2,1,1)
    (1,3,0) / (2,1,1)
    (2,1,1) / (1,0,3)
    (2,1,1) / (1,3,0).

Proof independent of enumeration: over F3 write f(z)=a+bz+cz^2 and g(z)=a'+b'z+c'z^2. Since D is identically 2 modulo 3, comparison of the unique reduced polynomial in x,y gives b+b'=b-b'=0, c-c'=0, c+c'=1, and a+a'=0. Therefore b=b'=0 and c=c'=-1. The three possible residue vectors are (0,2,2), (1,0,0), (2,1,1); the sum-four requirement lifts (1,0,0) to (4,0,0), (1,3,0) or (1,0,3), while the other two have unique lifts. The (4,0,0)/(2,1,1) pair and its reversal would yield D(0,0)=8, hence 18 contained hosts, impossible. This proves the five profiles. In particular each large chart has at least two distinct r values of positive weight. The four occupied hyperplanes in the first profile have coordinates (0,1),(0,2),(1,0),(2,0), forming an affine quadrangle. In each other profile three of the four occupied coordinates are collinear. The exact positions are obtained by substituting into D above.

A direct independent exact JavaScript enumeration over all 15*15 pairs of weak compositions of 4 confirmed seven nonnegative multiple-of-nine host profiles before the hyperplane bound, and precisely these five after the bound. Reproduction (no external inputs):

    const comps=n=>Array.from({length:n+1},(_,a)=>Array.from({length:n-a+1},(_,b)=>[a,b,n-a-b])).flat();
    let before=0, survivors=[];
    for(const f of comps(4))for(const g of comps(4)){
      let h=[];
      for(let x=0;x<3;x++)for(let y=0;y<3;y++){
        let D=+(x===0)+ +(y===0)+f[(x+y)%3]+g[(x-y+3)%3];
        h.push({x,y,a:3*D-6});
      }
      if(h.every(z=>z.a>=0&&z.a%9===0)){
        before++;
        if(h.every(z=>z.a<=17))survivors.push({f,g,occupied:h.filter(z=>z.a>0).map(z=>[z.x,z.y])});
      }
    }
    if(before!==7||survivors.length!==5)throw Error("profile mismatch");
    console.log(JSON.stringify(survivors));

The B=1 and A=3 cases remain open, as does the actual realization of any of the five B=2 profiles. No construction reservation or Lean verdict is changed.
