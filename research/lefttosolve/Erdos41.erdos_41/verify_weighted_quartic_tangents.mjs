const rows=[
  [0,6,14,23,47,68,120,252,324,540,941,1556,2027,2723,3128,3746,4860,5586,6582,7826],
  [0,4,7,27,32,93,137,212,355,500,667,864,2006,2615,3195,4006,4425,5358,6275],
  [0,4,7,27,32,93,137,212,355,500,667,864]
];
function audit(row) {
  const n=row.length, w=row.map((_,i)=>BigInt((i*7+3)%11)), Q=w.reduce((s,x)=>s+x**4n,0n), M=w.reduce((s,x)=>s+x*x,0n);
  const cells=new Map(),diff=new Map();
  for(let a=0;a<n;a++)for(let b=0;b<n;b++)if(a!==b){const d=row[a]-row[b];if(diff.has(d))throw Error('repeated difference');diff.set(d,[a,b]);}
  for(let a=0;a<n;a++)for(let b=0;b<n;b++)for(let c=0;c<n;c++)for(let e=0;e<n;e++){
    const d=row[a]+row[b]-row[c]-row[e];let bucket=cells.get(d);
    if(!bucket){bucket={deg:new Uint16Array(4*n),p:0n,other:0n};cells.set(d,bucket);}
    const weight=w[a]*w[b]*w[c]*w[e];
    if(a!==c&&a!==e&&b!==c&&b!==e){if(!d)throw Error('non-B3');bucket.p+=weight;for(const [slot,x] of [a,b,c,e].entries())bucket.deg[slot*n+x]++;}
    else bucket.other+=weight;
  }
  let maxDegree=0,worst=0n;
  for(const [d,v] of cells){for(const deg of v.deg)maxDegree=Math.max(maxDegree,deg);if(maxDegree>2)throw Error('primitive coordinate degree');if(v.p>2n*Q)throw Error('weighted primitive fourth-degree bound');if(v.p>worst)worst=v.p;const pair=diff.get(d);const otherBound=d===0?2n*M*M:pair?4n*M*w[pair[0]]*w[pair[1]]:0n;if(v.other>otherBound)throw Error('shared-coordinate contribution');}
  return {row_size:n,displacements:cells.size,maximum_fixed_coordinate_primitive_degree:maxDegree,maximum_primitive_weight:String(worst),primitive_upper:String(2n*Q)};
}
console.log(JSON.stringify(rows.map(audit),null,2));
