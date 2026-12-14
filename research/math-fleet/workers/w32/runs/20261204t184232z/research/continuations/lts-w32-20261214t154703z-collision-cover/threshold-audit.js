const fs=require('fs');
function thresholdAudit(cases){
 let out=[],totals={cases:0,edges:0,strictVsUnit:0,strictVsPinnedCrude:0,noViolation:true};
 const mod=(a,p)=>(a%p+p)%p,N=(x,y)=>x*x-x*y+y*y,gcd=(a,b)=>b?gcd(b,a%b):a;
 const sqrt=x=>{if(x<2n)return x;let z=x,y=(z+x/z)/2n;while(y<z){z=y;y=(z+x/z)/2n}return z};
 const ceilSqrt=x=>{let z=sqrt(x);return z*z===x?z:z+1n};
 const ceilDiv=(a,b)=>(a+b-1n)/b;
 for(const c of cases){
  let A=c.A.map(z=>z.map(BigInt)),B=c.B.map(z=>z.map(BigInt)),ps=c.ps.map(BigInt),m=BigInt(A.length),n=BigInt(B.length),R2=A.concat(B).reduce((a,z)=>{let q=N(...z);return q>a?q:a},0n),support=new Map(),labels=new Map(),primitive=0n;
  for(let a of A)for(let b of B){let x=a[0]-b[0],y=a[1]-b[1],L=((2n*x-y)**2n+3n*y*y)/4n;
   if(L!==N(x,y)||L<=0n)throw Error("norm");primitive=gcd(primitive,L);labels.set(L,(labels.get(L)||0n)+1n);
   let Q=1n;for(let p of ps)if(mod(L,p)!==0n)Q*=p;support.set(Q,(support.get(Q)||0n)+1n)}
  if(labels.size!==c.expectedK||primitive!==1n)throw Error("palette");
  for(let z of A.concat(B))if(z.some(x=>typeof x!=="bigint"))throw Error("integer");
  let edgeCounts=[...support].filter(([Q])=>Q>1n).map(([Q,e])=>({Q,e,T:ceilDiv(ceilSqrt(R2),Q)})).sort((a,b)=>a.T<b.T?-1:a.T>b.T?1:0);
  let grouped=0n,groupedOld=0n,best={bound:0n,T:0n,edges:0n,cap:0n},acc=0n;
  // Labels with Q=1: ordinary common-neighbor estimate, clipped to all edges.
  let e0=support.get(1n)||0n;
  if(e0){let old=n+m*ceilSqrt(2n*n);let cap=old<m*n?old:m*n;grouped+=ceilDiv(e0,cap);groupedOld+=ceilDiv(e0,cap)}
  for(let j=0;j<edgeCounts.length;){
   let T=edgeCounts[j].T,cap=n+m*(1n+2n*T);if(cap>m*n)cap=m*n;let capOld=n+m*ceilSqrt(2n*n);if(capOld>m*n)capOld=m*n;if(cap>capOld)cap=capOld;
   let next=j;
   while(next<edgeCounts.length&&edgeCounts[next].T===T){
    let {Q,e}=edgeCounts[next];acc+=e;grouped+=ceilDiv(e,cap);groupedOld+=ceilDiv(e,capOld);next++;
   }
   let bound=ceilDiv(acc,cap);
   if(bound>best.bound)best={bound,T,edges:acc,cap};
   j=next;
  }
  // Independently verify actual label capacities at exact Q.
  for(let [L,E] of labels){let Q=ps.reduce((q,p)=>L%p===0n?q:q*p,1n);if(Q>1n){let T=ceilDiv(ceilSqrt(R2),Q),cap=n+m*(1n+2n*T);if(E>cap)throw Error("capacity violation")}}
  if(grouped>BigInt(labels.size)||best.bound>BigInt(labels.size))throw Error("lower violation");
  let entry={id:c.id,n:Number(n),K:labels.size,R2:String(R2),supportClasses:support.size,grouped:Number(grouped),ordinaryGrouped:Number(groupedOld),threshold:{bound:Number(best.bound),T:String(best.T),edgeFraction:Number(best.edges)/Number(m*n),edges:String(best.edges),cap:String(best.cap)}};
  out.push(entry);totals.cases++;totals.edges+=Number(m*n);totals.strictVsUnit+=+(grouped>groupedOld);
 }
 return {classification:"RESEARCH_ONLY",totals,out};
}
const cases=process.argv.slice(2).flatMap(f=>{let c=JSON.parse(fs.readFileSync(f,'utf8'));if(Array.isArray(c)){if(c[0].trials)return c.flatMap(x=>x.trials.filter(t=>t.best).flatMap(t=>['start','best'].map(k=>({id:'multi-'+x.seed+'-'+x.h+'-'+t.mode+'-'+k,ps:x.ps,A:t[k].A,B:t[k].B,expectedK:t[k].K}))));return c.filter(x=>x.best).map(x=>({id:'antipodal-'+x.seed,ps:x.ps,A:x.best.A,B:x.best.B,expectedK:x.best.K}));}return ['start','control','union','lowOverlap'].map(k=>({id:f+'-'+k,ps:c.ps,A:c[k].A,B:c[k].B,expectedK:c[k].K}))});console.log(JSON.stringify(thresholdAudit(cases),null,2));
