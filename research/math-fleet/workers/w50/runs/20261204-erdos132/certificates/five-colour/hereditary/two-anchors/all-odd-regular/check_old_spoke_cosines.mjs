// Compare the actual squared-distance equation to the cosine equation
// in Z[zeta_t], using scaled integer coefficient vectors on both sides.
export function audit(limit=65){
 const fs=new Map(),polys=n=>{if(fs.has(n))return fs.get(n);let p=Array(n+1).fill(0);p[0]=-1;p[n]=1;
  for(let d=1;d<n;d++)if(n%d===0){const q=polys(d),r=Array(p.length-q.length+1).fill(0);
   for(let j=r.length-1;j>=0;j--){r[j]=p[j+q.length-1];for(let k=0;k<q.length;k++)p[j+k]-=r[j]*q[k]}
   if(p.some(x=>x!==0))throw Error('division');p=r}
  fs.set(n,p);return p};
 let anglePairs=0,physicalHits=0,translatedHits=0,normalizedObservers=0,maximum=0;
 for(let n=3;n<=limit;n++){const mod=polys(n),m=mod.length-1;
  const canon=(c0,k,c)=>{const p=Array(n).fill(0);p[0]=c0;p[k]+=c;p[(n-k)%n]+=c;
   for(let j=n-1;j>=m;j--){const v=p[j];if(v)for(let k=0;k<=m;k++)p[j-m+k]-=v*mod[k]}return p.slice(0,m).join(',')};
  for(let a=1;a<=5;a++)for(let b=1;b<=9;b++)if(a!==b){
   normalizedObservers+=n;
   const labels=new Map(),left=new Map();
   for(let e=1;e<=Math.floor(n/2);e++){
    labels.set(canon(2*a*a,e,-a*a),e);
    left.set(canon(0,e,a*a),e);
   }
   if(labels.size!==Math.floor(n/2)||left.size!==Math.floor(n/2))throw Error('half-grid collision');
   let E=0;
   for(let j=0;j<n;j++){
    const byMetric=labels.get(canon(a*a+b*b,j,-a*b));
    const byCosine=left.get(canon(a*a-b*b,j,a*b));
    if(byMetric!==byCosine)throw Error('cosine mismatch');
    anglePairs+=Math.floor(n/2);
    if(byMetric!==undefined){physicalHits++;translatedHits+=n;E++}
   }
   maximum=Math.max(maximum,E);
  }
 }
 return {max_order:limit,physical_orders:limit-2,normalized_observers_with_all_rotations:normalizedObservers,
  independent_folded_angle_pair_comparisons:anglePairs,hits_at_normalized_rotation:physicalHits,
  distinct_spoke_hits_with_all_rotations:translatedHits,largest_hit_count:maximum};
}
if(typeof process!=='undefined'&&process.argv[1]?.endsWith('check_old_spoke_cosines.mjs'))console.log(JSON.stringify(audit(),null,2));
