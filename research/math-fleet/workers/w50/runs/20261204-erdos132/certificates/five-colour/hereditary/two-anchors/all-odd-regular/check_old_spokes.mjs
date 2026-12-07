// Compute genuine squared distances in Z[zeta_N] for each physical polygon
// and its observer. Chord keys are reduced polynomial coefficient vectors.
export function run(limit=14,maxSites=320) {
 const cache=new Map();
 const phi=n=>{if(cache.has(n))return cache.get(n);let p=Array(n+1).fill(0);p[0]=-1;p[n]=1;
  for(let e=1;e<n;e++)if(n%e===0){const q=phi(e),o=Array(p.length-q.length+1).fill(0);
   for(let i=o.length-1;i>=0;i--){o[i]=p[i+q.length-1];for(let j=0;j<q.length;j++)p[i+j]-=o[i]*q[j]}
   if(p.some(Boolean))throw Error('nonexact division');p=o}
  cache.set(n,p);return p};
 let configurations=0,zero=0,sharp=0,fullCard=0,rounding=0,tight=0,geomIndices=0;
 for(let n=3;n<=limit;n++){const f=phi(n),deg=f.length-1;
  const key=(a,b,d)=>{const p=Array(n).fill(0);p[0]=a*a+b*b;p[d]-=a*b;p[(n-d)%n]-=a*b;
   for(let k=n-1;k>=deg;k--)for(let i=0,v=p[k];i<deg+1;i++)p[k-deg+i]-=v*f[i];
   return p.slice(0,deg).join(',')};
  const chords=Array.from({length:n},(_,i)=>key(2,2,i));
  for(let mask=1;mask<2**n;mask+=2){const B=[];
   for(let i=0;i<n;i++)if(mask&(1<<i))B.push(i);
   if(B.length<2)continue;
   const old=new Set();for(const i of B)for(const j of B)if(i!==j)old.add(chords[(n+i-j)%n]);
   for(const radius of [1,3,4])for(const pin of [0,1]){
    configurations++;const newLabels=new Set(),hitIndex=[];
    for(let j=0;j<n;j++)if(old.has(key(radius,2,(n+j-pin)%n)))hitIndex.push(j);
    for(const j of B){const k=key(radius,2,(n+j-pin)%n);if(!old.has(k))newLabels.add(k)}
    if(B.length>hitIndex.length+2*newLabels.size)throw Error('failed physical charging');
    if(B.length===hitIndex.length+2*newLabels.size)sharp++;
    if(!hitIndex.length)zero++;
    if(new Set(hitIndex).size!==hitIndex.length)throw Error('duplicate residue index');
    geomIndices+=hitIndex.length;
    if(B.length>=n/2&&old.size===Math.floor(n/2))fullCard++;
   }
  }
 }
 for(let n=5;n<=maxSites;n++)for(let h=1;h<=n;h++)if(3*h>2*n)
  for(let t=h;t<=n;t++){const old=Math.floor(t/2),allowed=Math.floor(n/2)-old;
   const guaranteed=Math.max(0,h-2*allowed);
   if(guaranteed<old)throw Error('rounding inequality');
   rounding++;if(guaranteed===old)tight++;
  }
 return {largest_cyclotomic_order:limit,physical_configurations:configurations,sharp_charging:sharp,
  zero_hits:zero,distinct_index_hits:geomIndices,full_old_spectrum_cases:fullCard,
  maximum_integer_cardinality:maxSites,integer_triples:rounding,sharp_arithmetic_bounds:tight};
}
if(typeof process!=='undefined'&&process.argv[1]?.endsWith('check_old_spokes.mjs'))console.log(JSON.stringify(run(),null,2));
