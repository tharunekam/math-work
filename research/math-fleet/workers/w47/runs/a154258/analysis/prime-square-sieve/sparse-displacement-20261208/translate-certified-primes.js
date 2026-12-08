"use strict";
function translateAtlas(m, displacements) {
  const root=BigInt(m), bound=2n*root, ds=displacements.map(BigInt);
  const max=bound+ds.reduce((a,b)=>a>b?a:b,0n);
  const f=[0n,1n];while(f.at(-1)<=max)f.push(f.at(-1)+f.at(-2));
  const witnesses=new Map();
  for(let j=2;f[j]*f[j]+1n<=max;j++){
    const squared=f[j]*f[j];
    for(let i=2;i<f.length;i++){const u=f[i]+squared;if(u>max)break;
      if(((f[i]|f[j])&1n)!==0n&&!witnesses.has(u))witnesses.set(u,[i,j]);}
  }
  const hits=ds.map(()=>0),assigned=ds.map(()=>0),sample=ds.map(()=>[]);let total=0,covered=0;
  for(const [u,w] of witnesses){
    if(u>bound)continue;total++;let first=true;
    for(let i=0;i<ds.length;i++){
      const target=witnesses.get(u+ds[i]);if(!target)continue;
      if(f[w[0]]+f[w[1]]**2n!==u||f[target[0]]+f[target[1]]**2n!==(u+ds[i]))throw Error("inconsistent witness");
      hits[i]++;if(first){assigned[i]++;covered++;first=false;}
      if(sample[i].length<4)sample[i].push({u:String(u),given:w,alternative:target});
    }
  }
  return {m:String(m),max_offset:String(bound),count_all_eligible_offsets:total,covered_by_verified_competitors:covered,overlap_inclusive_by_residual:hits,disjoint_by_first_residual:assigned,examples:sample};
}
if(typeof module!=="undefined")module.exports={translateAtlas};
