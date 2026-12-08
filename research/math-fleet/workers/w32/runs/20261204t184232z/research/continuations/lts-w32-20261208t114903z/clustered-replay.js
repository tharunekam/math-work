function clusterExperiment(){
 const N=([x,y])=>x*x+y*y,m=([x,y],[u,v])=>[x*u-y*v,x*v+y*u],c=([x,y])=>[x,-y],dif=([x,y],[u,v])=>[x-u,y-v],dot=([x,y],[u,v])=>x*u+y*v,prod=a=>a.reduce((x,y)=>x*y,1n),ok=(x,s)=>{if(!x)throw Error(s)},gcd=(a,b)=>b===0n?a:gcd(b,a%b);
 const ps=[5,29,37,41,101,109,113].map(BigInt),F=ps.map(p=>{for(let d=2n;d*d<=p;d++)ok(p%d!==0n,"prime");for(let x=1n;x*x<p;x++)for(let y=1n;x*x+y*y<=p;y++)if(x*x+y*y===p)return[x,y];throw Error("split")}),q=prod(ps);
 const A=[[0,0],[0,1],[1,2],[2,0]],B=[[0,2],[1,0],[1,1],[2,2]];
 function disk(T){let z=[];for(let x=-T;x<=T;x++)for(let y=-T;y<=T;y++)if(x*x+y*y>0&&x*x+y*y<=T)z.push([BigInt(x),BigInt(y)]);return z}
 function mk(ws,Ts){let groups=[];let seen=new Set();for(let k=0;k<ws.length;k++){let [j,l]=ws[k];for(let sign of [1,-1]){let s=[sign,...[0,1,2].map(i=>i===j?-1:1),...[0,1,2].map(i=>i===l?-1:1)],alpha=F.map((p,i)=>s[i]===1?p:c(p)).reduce(m,[1n,0n]),T=Ts[k],points=[];for(let u of disk(T)){let z=m(alpha,u);if(seen.has(String(z)))continue;seen.add(String(z));points.push({s,u,z,k:groups.length})}groups.push({s,T,points})}}return groups}
 function divides(g,z){let r=m(z,c(g)),n=N(g);return r.every(x=>x%n===0n)}
 function bounds(a,groups){
  let U=N(a.u),good=groups.map(g=>{let d=1n;for(let i=0;i<ps.length;i++)if(a.s[i]!==g.s[i]&&!divides(g.s[i]===1?F[i]:c(F[i]),a.u))d*=ps[i];return d>4n*BigInt(g.T)});
  let edge=groups.map((g,i)=>groups.map((h,j)=>i!==j&&prod(ps.filter((p,k)=>g.s[k]!==h.s[k]&&U%p!==0n))<=BigInt(g.T*h.T)));
  let best=0;
  for(let mask=1;mask<1<<groups.length;mask++){let w=0,valid=true;for(let i=0;i<groups.length&&valid;i++)if(mask>>i&1){if(!good[i]){valid=false;break}w+=groups[i].points.length;for(let j=0;j<i;j++)if((mask>>j&1)&&edge[i][j]){valid=false;break}}if(valid&&w>best)best=w}
  return {best,good,edge};
 }
 const res=[];
 for(const Ts of [[4,9,16,25],[9,16,25,25],[25,25,25,25]]){
  const G=mk(A,Ts),H=mk(B,Ts),X=G.flatMap(x=>x.points),Y=H.flatMap(x=>x.points),n=X.length;
  ok(n===Y.length&&new Set([...X,...Y].map(a=>String(a.z))).size===2*n,"balanced disjoint");
  const P=new Set();let gg=0n,checks=0,allPinChecks=0,unit=0,unitBound=Infinity,unitActual=Infinity,minBound=Infinity,minActual=Infinity,crossComponentCollisions=0,withinGood=0,edgeCheck=0;
  for(const [XX,YY,YYgroups] of [[X,Y,H],[Y,X,G]])for(const a of XX){
   const {best,good,edge}=bounds(a,YYgroups),labels=new Set(),byGroup=YYgroups.map(()=>new Set());
   for(const b of YY){let d=N(dif(a.z,b.z));ok(d===N(a.z)+N(b.z)-2n*dot(a.z,b.z)&&d>0n,"actual replay");P.add(d);gg=gcd(gg,d);labels.add(d);byGroup[b.k].add(d);let covered=[0,0];for(let i=1;i<ps.length;i++){if(d%ps[i]===0n)covered[Math.floor((i-1)/3)]++;checks++}ok(covered.every(x=>x>=1),"block coverage")}
   for(let i=0;i<YYgroups.length;i++){if(good[i]){ok(byGroup[i].size===YYgroups[i].points.length,"within good group");withinGood++}for(let j=0;j<i;j++){let count=0;for(const d of byGroup[i])if(byGroup[j].has(d))count++;if(count)crossComponentCollisions+=count;if(!edge[i][j]){ok(count===0,"nonedge labels disjoint");edgeCheck++}}}
   ok(labels.size>=best,"weighted independent set bound");allPinChecks++;
   minBound=Math.min(minBound,best);minActual=Math.min(minActual,labels.size);
   if(N(a.u)===1n){unit++;unitBound=Math.min(unitBound,best);unitActual=Math.min(unitActual,labels.size)}
  }
  ok(gg===1n,"primitive");
  res.push({Ts,n,K:P.size,gcd:String(gg),q:String(q),groupSizesA:G.map(x=>x.points.length),groupSizesB:H.map(x=>x.points.length),mixedPairs:n*n,directedRecounts:2*n*n,blockChecks:checks,allPinChecks,withinGood,edgeCheck,crossComponentCollisions,minBound,minActual,unitPins:unit,unitBound,unitActual});
 }
 return {kind:"research only: variable-radius clustered codes with small-prime overlaps and exact actual palettes",results:res};
}
console.log(JSON.stringify(clusterExperiment(),null,2));
