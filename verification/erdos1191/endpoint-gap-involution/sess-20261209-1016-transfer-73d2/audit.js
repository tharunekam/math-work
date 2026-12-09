// Exact integer sanity check, run with node audit.js.
function audit(){
 const out={subsets:0,sidonSets:0,transforms:0,horizons:0,scaledComparisons:0,layerIdentities:0,subsetComparisons:0,maxM:0};
 const assert=(v,msg)=>{if(!v)throw Error(msg)};
 const root=x=>Math.floor(Math.sqrt(x));
 for(let mask=0;mask<65536;mask++){
  out.subsets++; const a=[]; for(let x=1;x<=16;x++)if(mask&(1<<(x-1)))a.push(x);
  const diffs=new Set();let ok=true;
  for(let i=0;i<a.length;i++)for(let j=i+1;j<a.length;j++){const d=a[j]-a[i];if(diffs.has(d))ok=false;diffs.add(d)}
  if(!ok)continue;out.sidonSets++;
  for(const scale of [1,2,5])for(const shift of [0,7,61]){
   out.transforms++;const A=a.map(x=>scale*x+shift),code=new Map();
   for(let i=0;i<A.length;i++)for(let j=i+1;j<A.length;j++)code.set(A[j]-A[i],A[i]);
   for(const H of [1,2,3,4,5,8,12,16,24,32,64]){
    out.horizons++;const entries=[...code].filter(([d,x])=>d<=H),sorted=entries.map(([d,x])=>x).sort((a,b)=>a-b);
    const w=(N,x)=>root(Math.floor(N/x)), S=sorted.reduce((s,x)=>s+w(H,x),0);
    let m=20;const c=x=>sorted.filter(z=>z<=x).length;
    for(const x of [H,...sorted.filter(z=>z>H)])if(c(x))m=Math.min(m,root(Math.floor(x/c(x))));
    assert(m>=1,"admissible m");out.maxM=Math.max(out.maxM,m);
    for(const q of [1,2,3,4,7,10,17,32]){
     const N=q*q*H,P=sorted.reduce((s,x)=>s+w(N,x),0),D=P-q*S;
     const tail=sorted.filter(x=>x>H).reduce((s,x)=>s+w(N,x),0);
     let layers=0;for(let t=1;t<q;t++)layers+=sorted.filter(x=>x>H&&x*t*t<=N).length;
     assert(tail===layers,"layer identity");out.layerIdentities++;
     assert(D>=0&&m*D<=4*q*H,"scaled error");out.scaledComparisons++;
     for(const choose of [(d,x)=>d%2===0,(d,x)=>x>=d,(d,x)=>x>H]){
      const ds=entries.filter(([d,x])=>choose(d,x)).reduce((s,[d,x])=>s+w(N,x)-q*w(H,x),0);
      assert(ds>=0&&ds<=D&&m*ds<=4*q*H,"subset error");out.subsetComparisons++;
     }
    }
   }
  }
 }
 return out;
}
console.log(JSON.stringify(audit(),null,2));
