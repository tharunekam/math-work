function checkAffineBridges() {
 const targets=[
  [1,1,4,3,[3]],[2,8,7,15,[3,5]],[3,39,8,105,[3,5,7]],[4,94,52,105,[3,5,7]],
  [5,225,323,1155,[3,5,7,11]],[6,533,521,1155,[3,5,7,11]],
  [7,900,16,15015,[3,5,7,11,13]],[8,1479,838,15015,[3,5,7,11,13]],
  [9,3454,2788,15015,[3,5,7,11,13]],[10,4423,2788,15015,[3,5,7,11,13]]
 ];
 const counts=targets.map(()=>0),points=16;
 let scalar=0, translated=0;
 for(let mask=1;mask<(1<<points);mask++){
  const row=Array.from({length:points},(_,n)=>n).filter(n=>mask&(1<<n));
  let jump=0;for(let i=1;i<row.length;i++)jump=Math.max(jump,row[i]-row[i-1]);
  targets.forEach(([gap,diameter,origin,period,wheel],index)=>{
    if(jump>gap)return;
    const missing=wheel.map(p=>{const seen=new Set(row.map(n=>n%p));for(let r=0;r<p;r++)if(!seen.has(r))return r;return -1});
    if(missing.includes(-1))return;
    const coefficients=wheel.map(p=>{let c=period/p;while(c%p!==1)c+=period/p;return c});
    const translation=coefficients.reduce((a,c,i)=>a+c*(wheel[i]-missing[i]),(period-origin%period)%period);
    const f=n=>origin+(n+translation)%period,first=f(row[0]);
    for(const n of row){
      if(wheel.some(p=>f(n)%p===0))throw Error("mapped site left wheel support");
      if(f(n)-first!==n-row[0])throw Error("cut wrapping broke affine embedding");
      scalar++;
    }
    for(const p of [3,5,7,11,13,17,19]){
      let r=0;while(row.some(n=>n%p===r)&&r<p)r++;
      if(r===p)continue;
      const residue=(r+first+(p-row[0]%p))%p;
      if(row.some(n=>f(n)%p===residue))throw Error("the map lost an admissibility witness");
      translated++;
    }
    counts[index]++;
  });
 }
 return {all_nonempty_subsets_of_16:(1<<16)-1,passed_walks_by_gap:counts,
  scalar_translation_identities:scalar,admissibility_transfers:translated};
}

process.stdout.write(JSON.stringify(checkAffineBridges(),null,2)+"\n");
