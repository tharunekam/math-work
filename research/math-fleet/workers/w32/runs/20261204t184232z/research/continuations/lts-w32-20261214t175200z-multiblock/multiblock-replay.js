const fs = require('fs');
function replay(input){
 const abs=x=>x<0n?-x:x,gcd=(a,b)=>{a=abs(a);b=abs(b);while(b){let t=a%b;a=b;b=t}return a}, pc=x=>{let z=0;for(;x;x&=x-1)z++;return z};
 const norm=([x,y])=>(x*x+3n*y*y)/4n, pair=([x,y])=>[2n*BigInt(x)-BigInt(y),BigInt(y)], multiply=([x,y],[u,v])=>[(x*u-3n*y*v)/2n,(x*v+y*u)/2n], dnorm=([x,y],[u,v])=>norm([x-u,y-v]);
 const max=(a,b)=>a>b?a:b;const check=(x,msg)=>{if(!x)throw Error(msg)};
 let edges=0,checks=0,strict=0,caseCount=0;
 function calc(row,A,B,expected){
  const ps=row.ps.map(BigInt),P=ps.reduce((x,y)=>x*y,1n),factors=row.factors.map(pair);
  const gam=Array.from({length:16},(_,t)=>factors.reduce((acc,[a,b],i)=>multiply(acc,[a,(t>>i)&1?-b:b]),[2n,0n]));
  function convert(x){let z=multiply(gam[x.tag],pair(x.uv));check(gcd(norm(pair(x.uv)),P)===1n,"unit");check(norm(z)===P*norm(pair(x.uv)),"norm mult");return {tag:x.tag,z}}
  let X=A.map(convert),Y=B.map(convert);
  check(new Set([...X,...Y].map(x=>x.z.join(","))).size===X.length+Y.length,"distinct");
  check(X.every(x=>pc(x.tag)%2===0)&&Y.every(x=>pc(x.tag)%2===1),"parity");
  const C=Array.from({length:16},(_,t)=>[...X,...Y].filter(x=>x.tag===t)), D=C.map(c=>{let q=0n;for(let a of c)for(let b of c)q=max(q,dnorm(a.z,b.z));return q});
  const dis=Array.from({length:16},()=>new Set()),G=new Set(),freq=Array.from({length:16},()=>new Map()),radii=[...X,...Y].map(x=>norm(x.z));let maxRadius=radii.reduce(max,0n),g=0n; 
  check(maxRadius<P*P,"subperiod");
  const dp=d=>ps.reduce((a,p,k)=>a*((d>>k)&1?p:1n),1n);
  function cap(t,d){let mod=P*dp(d);if(D[t]<mod)return 1;let c=1;while(BigInt(c+1)**2n*mod<=16n*D[t])c++;return Math.min(C[t].length,c)}
  for(let a of X)for(let b of Y){let d=a.tag^b.tag,L=dnorm(a.z,b.z);check(L>0n&&gcd(L,P)===P/dp(d),"gcd");g=gcd(g,L);G.add(L);dis[d].add(L);freq[d].set(L,(freq[d].get(L)||0)+1);edges++}
  check(g===1n,"primitive");check(ps.every((p,k)=>dis.some((d,i)=>d.size>0&&!((i>>k)&1))),"active");
  let aggregated=0,old=0,parts=[];
  for(let d=0;d<16;d++){let lower=0;for(let t=0;t<16;t++)if(C[t].length&&C[t^d].length&&pc(d)%2)lower=Math.max(lower,Math.ceil(C[t].length/cap(t,d)));check(lower<=dis[d].size,"lower");aggregated+=lower;if(dis[d].size)parts.push([d,dis[d].size,lower]);checks++}
  for(let t=0;t<16;t++)if(C[t].length){let local=0;for(let u=0;u<16;u++)if(C[u].length&&(pc(t^u)%2))local+=Math.ceil(C[u].length/cap(u,t^u));old=Math.max(old,local)}
  check(old<=aggregated&&aggregated<=G.size,"global");
  if(aggregated>old)strict++;
  if(expected){check(G.size===expected.K&&maxRadius===BigInt(expected.maxNorm)&&aggregated===expected.lower&&old===expected.old,"expected");check(D.every((v,k)=>v===BigInt(expected.diam[k])),"diam");
    const hyp=D.every(v=>v*v<P**3n);check(hyp===expected.parityHyp,"exact threshold");
    if(hyp)check(aggregated>=4*Math.max(...C.map(x=>x.length)),"skew");
  }
  // Verify every actual pinned fiber against the classwise diameter bound, both directions.
  for(let [pins,targets] of [[X,Y],[Y,X]])for(let a of pins){let f=new Map();for(let b of targets){let L=dnorm(a.z,b.z),k=b.tag+":"+L;f.set(k,(f.get(k)||0)+1)}for(let [k,c] of f){let t=Number(k.split(":")[0]);check(c<=cap(t,t^a.tag),"pinned cap");checks++}}
  caseCount++;
  return {K:G.size,lower:aggregated,old,radius2:maxRadius.toString(),diam2:D.map(String),counts:C.map(x=>x.length),parts};
 }
 let original=[];
 for(let r of input)for(let x of r.rows)for(let stage of ["initial","final"]){let y=x[stage];original.push({ps:r.ps,n:r.n,mode:x.mode,stage,...calc(r,y.A,y.B,y.stats)})}
 const sparse=[];
 for(let r of input.filter(x=>x.n===128))for(let H of [1,2,4,8,16])for(let mode of ["full-flip","partial-flip"]){
   const h=mode==="full-flip"?15:12,T=mode==="full-flip"?[0,15,3,12]:[0,12,3,15],S=mode==="full-flip"?[1,14,4,11]:[1,13,2,14];
   const pool=[];let P=BigInt(r.P);
   for(let x=-25;x<=25;x++)for(let y=-25;y<=25;y++){let v=norm(pair([x,y]));if(v&&gcd(v,P)===1n)pool.push({uv:[x,y],v})}
   pool.sort((a,b)=>Number(a.v-b.v)||a.uv[0]-b.uv[0]||a.uv[1]-b.uv[1]);
   function mask(tags,n){return tags.flatMap((tag,i)=>pool.slice(0,i===0?n-tags.length+1:1).map(x=>({tag,uv:x.uv})))}
   let A=mask(T,Math.floor(128/H)),B=mask(S,128),s=calc(r,A,B,null),ph=r.ps.reduce((a,p,k)=>a*((h>>k)&1?BigInt(p):1n),1n);
   check(s.diam2.every(v=>BigInt(v)**2n<P*P*ph),"flip diameter");
   check(T.every(t=>T.includes(t^h))&&S.every(t=>S.includes(t^h)),"invariance");
   check(s.lower>=Math.min(A.length,B.length)/2,"flip theorem");
   sparse.push({ps:r.ps,factors:r.factors,P:r.P,H,h,A,B,stats:s,checked_threshold:true});
 }
 return {caseCount,edges,checks,strict,original,sparse}
}
console.log(JSON.stringify(replay(JSON.parse(fs.readFileSync(process.argv[2], 'utf8'))),null,2));
