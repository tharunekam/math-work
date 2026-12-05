const fs=require('fs');
function review(inputs,results){
 const mod=(a,p)=>(a%p+p)%p;
 const gcd=(a,b)=>{while(b)[a,b]=[b,a%b];return a<0n?-a:a};
 const inv=(a,p)=>{let b=p,x=1n,y=0n;a=mod(a,p);while(b){let q=a/b;[a,b]=[b,a%b];[x,y]=[y,x-q*y]}if(a!==1n)throw Error("inverse");return mod(x,p)};
 const sqrt=n=>{if(n<2n)return n;let a=1n<<BigInt(Math.ceil(n.toString(2).length/2));while(true){let b=(a+n/a)/2n;if(b>=a)return a;a=b}};
 const floor=(a,b)=>a>=0n?a/b:-((-a+b-1n)/b);
 const ceil=(a,b)=>-floor(-a,b);
 const out=[];
 for(const r of results){
  const input=inputs[r.block-1],ps=input.blocks.flat().map(BigInt),roots=ps.map(p=>{let s=1n;while(mod(s*s+1n,p)!==0n)s++;return s}),P=ps.reduce((a,b)=>a*b,1n),PB=ps.slice(0,5).reduce((a,b)=>a*b,1n);
  const coord=i=>input.nearest512[i].xy.map(BigInt);
  const hist=new Map(),vectors=new Map(),seen=new Set([...r.A,...r.B]);if(seen.size!==2*r.n||r.A.length!==r.n||r.B.length!==r.n)throw Error("disjointness");
  let g=0n,X=0n;
  for(const i of r.A)for(const j of r.B){
   const [x,y]=coord(i),[u,v]=coord(j),dx=x-u,dy=y-v,t=dx*dx+dy*dy;if(t<=0n)throw Error("zero");
   const a=dx<0n||dx===0n&&dy<0n?[-dx,-dy]:[dx,dy],key=a.join(","),res=ps.map((p,k)=>mod(a[0]+roots[k]*a[1],p)),mask=res.reduce((s,v,k)=>s|(v===0n?1<<k:0),0);
   let promised=0;for(let k=0;k<10;k++)if(input.nearest512[i].tag[k]===input.nearest512[j].tag[k])promised|=1<<k;
   if(mask!==promised||!(mask&31)||!(mask&992))throw Error("residue support");
   if(!hist.has(t))hist.set(t,new Set());hist.get(t).add(key);
   vectors.set(key,{a,t,res,mask});g=gcd(g,t);if(t>X)X=t;
  }
  if(hist.size!==r.actualPalette||String(g)!==r.gcd||String(X)!==r.maxSquaredNorm)throw Error("independent count");
  const prod=(mask,start=0,end=10)=>ps.reduce((z,p,k)=>k>=start&&k<end&&(mask&(1<<k))?z*p:z,1n);
  function test(a,b,t){
   const D=prod(a.mask^b.mask),U=prod(a.mask|b.mask),UB=prod(a.mask|b.mask,0,5);
   if(t%U!==0n)return null;
   const Q=gcd(P,t),C=Q/D,T=t/C,old=(P/U<=2n*T**3n&&PB/UB<=2n*T);
   const S=[1n,1n,1n,1n];
   for(let k=0;k<10;k++){if((a.mask|b.mask)&(1<<k))continue;const p=ps[k],ratio=mod(a.res[k]*inv(b.res[k],p),p);
    let phase=ratio===1n?0:ratio===p-1n?1:mod(ratio*ratio+ratio+1n,p)===0n?2:mod(ratio*ratio-ratio+1n,p)===0n?3:-1;
    if(phase<0||k<5&&phase>=2)throw Error("alphabet ratio");
    S[phase]*=p;
   }
   const moduli=[S[0]**2n,S[1]**2n,S[2],S[3]];
   const M=moduli.reduce((a,b)=>a*b,1n);
   let z=0n;for(let i=0;i<4;i++){const m=moduli[i];if(m===1n)continue;const target=i===0?T:i===1?-T:i===2?-T*inv(2n,m):T*inv(2n,m);z+=mod(target,m)*(M/m)*inv(M/m,m)}
   z=mod(z,M);const lo=ceil(-T+1n-z,M),hi=floor(T-1n-z,M),num=hi<lo?0n:hi-lo+1n;
   let phase= num===0n?"excluded":"unresolved";
   if(num>0n&&num<=64n){phase="excluded";for(let j=lo;j<=hi;j++){const u=z+j*M,v=T*T-u*u,s=sqrt(v);if(s*s===v){phase="feasible";break}}}
   return {old,phase,T,C,M,z,S};
  }
  let actual=0,actualResolved=0,actualOld=0;
  for(const [t,vs] of hist){const arr=[...vs].map(k=>vectors.get(k));for(let i=0;i<arr.length;i++)for(let j=0;j<i;j++){
   actual++;const a=arr[i],b=arr[j],q=test(a,b,t);if(!q||!q.old||q.phase==="excluded")throw Error("false exclusion");
   const dot=a.a[0]*b.a[0]+a.a[1]*b.a[1],det=a.a[0]*b.a[1]-a.a[1]*b.a[0];
   if(dot%q.C||det%q.C||mod(dot/q.C-q.z,q.M)!==0n||(dot/q.C)**2n+(det/q.C)**2n!==q.T*q.T)throw Error("normalized dot");
   actualOld++;if(q.phase==="feasible")actualResolved++;
  }}
  const arr=[...vectors.values()];let seed=(0x7f4a7c15+r.block*97+r.n)>>>0;const rng=()=>{seed=(Math.imul(1664525,seed)+1013904223)>>>0;return seed};
  let probes=0,eligible=0,oldPass=0,newExcluded=0,newFeasible=0,newUnresolved=0;
  for(let i=0;i<4096;i++){const a=arr[rng()%arr.length],b=arr[rng()%arr.length];if(a.t===b.t||a===b)continue;probes++;const q=test(a,b,a.t);if(!q)continue;eligible++;if(!q.old)continue;oldPass++;if(q.phase==="excluded")newExcluded++;else if(q.phase==="feasible")newFeasible++;else newUnresolved++}
  out.push({block:r.block,n:r.n,actualPalette:hist.size,primitive:g===1n,actualDistinctAntipodalCollisionPairs:actual,actualOld,actualResolved,probes,eligible,oldPass,newExcluded,newFeasible,newUnresolved});
 }
 return out;
}
const results=JSON.parse(fs.readFileSync(process.argv[2],'utf8'));const inputs=process.argv.slice(3).map(f=>JSON.parse(fs.readFileSync(f,'utf8')));console.log(JSON.stringify(review(inputs,results),null,2));
