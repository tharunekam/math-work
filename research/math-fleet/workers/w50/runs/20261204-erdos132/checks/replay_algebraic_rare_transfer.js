// Exhaustive nonempty subsets of a 3x3 and 4x3 grid.  The sqrt(2) scale
// is represented exactly by its squared-distance multiplier 2.
// Arbitrary strictly increasing nonlinear label substitution also tests
// the purely finite quotient/frequency part independently of realizability.
const report={configurations:0,ordered_pairs:0,labels:0,rare_labels:0,
  nonlinear_comparisons:0,threshold_equal:0,threshold_above:0,failures:0};
for(const [w,h] of [[3,3],[4,3]]){
  const pts=Array.from({length:w*h},(_,i)=>[BigInt(i%w),BigInt(Math.floor(i/w))]);
  for(let mask=1;mask<(1<<pts.length);mask++){
    const A=pts.filter((_,i)=>(mask>>i)&1);const n=A.length;
    const maps=[new Map(),new Map(),new Map()];
    const xs=[];
    for(let i=0;i<n;i++)for(let j=0;j<n;j++)if(i!==j){
      const dx=A[i][0]-A[j][0],dy=A[i][1]-A[j][1],d=dx*dx+dy*dy;
      xs.push(d);
      const labs=[d,2n*d,d*d*d+1n];
      for(let a=0;a<3;a++)maps[a].set(labs[a],(maps[a].get(labs[a])||0)+1);
    }
    const count=m=>[...m.values()].filter(c=>c/2>=1&&c/2<=n).length;
    const r=count(maps[0]);
    if(count(maps[1])!==r||count(maps[2])!==r)throw Error("rare count");
    for(const [d,c] of maps[0]){
      if(c%2||maps[1].get(2n*d)!==c||maps[2].get(d*d*d+1n)!==c)throw Error("multiplicity");
      if(c/2===n)report.threshold_equal++;
      if(c/2===n+1)report.threshold_above++;
    }
    const keys=[...maps[0].keys()];
    for(const a of keys)for(const b of keys){
      if((a<b)!==(a*a*a+1n<b*b*b+1n))throw Error("order");
      report.nonlinear_comparisons++;
    }
    report.configurations++;report.ordered_pairs+=xs.length;report.labels+=keys.length;report.rare_labels+=r;
  }
}
console.log(JSON.stringify(report));
