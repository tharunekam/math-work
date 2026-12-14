function run(){
const mod=(x,p)=>((x%p)+p)%p, norm=(x,y)=>x*x-x*y+y*y, dist=(a,b)=>norm(a[0]-b[0],a[1]-b[1]);
const gcd=(a,b)=>b?gcd(b,a%b):a;let seed=661180;const rand=()=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return seed/4294967296};
const roots=p=>{let rr=[];for(let x=0;x<p;x++)if(mod(x*x+x+1,p)===0)rr.push(x);if(rr.length!==2)throw Error("split");return rr};
const pools=[[7,13,43,61],[7,19,67,103],[13,31,109,337]];
const widths=[[2,3,8,12],[2,4,12,18],[3,7,24,68]];
function assess(A,B,ps,qs){
 let N=A.length, counts=new Map(), Z=ps.map(()=>0), multi=0, sum=0, sumB=0, logB=0, max=0;
 for(let a of A)for(let b of B){let L=dist(a,b);if(!L)throw Error("overlap");counts.set(L,(counts.get(L)||0)+1);let h=0;for(let j=0;j<ps.length;j++)if(L%ps[j]===0){Z[j]++;h++}multi+=+(h>=2);sum+=L;max=Math.max(max,L);let x=L,Bpart=1;for(let p=2;p*p<=x;p++)if(x%p===0){while(x%p===0){x/=p;if(p%3===1)Bpart*=p}}if(x>1&&x%3===1)Bpart*=x;sumB+=Bpart;logB+=Math.log(Bpart)}
 let palette=[...counts.keys()].sort((a,b)=>a-b), R2=Math.max(...A.concat(B).map(z=>norm(...z))), n2=N*N, bs=qs.map((q,i)=>2*Math.min(q,ps[i]-q)-1);
 let S=ps.reduce((s,p)=>s+Math.log(p),0), A0=ps.reduce((s,p,i)=>s+Math.log(p)/bs[i],0), avgRem=ps.reduce((s,p,i)=>s+Math.log(p)*Z[i]/(n2*bs[i]),0);
 let cap=0;for(let k=1;k<=N;k++){let delta=ps.reduce((s,p,i)=>s+Math.log(p)*Math.max(0,(1-Z[i]/n2)/bs[i]-k/N),0)-Math.log(sum/n2)/4-k/N*Math.log(1+N/k);if(delta>1e-10)cap=k}
 // Independent residue-count census of exactly the zero-norm incidence, no distances.
 for(let i=0;i<ps.length;i++){let p=ps[i],[s,t]=roots(p), u=a=>mod(a[0]+s*a[1],p),v=a=>mod(a[0]+t*a[1],p);let dot=(f)=>{let c=new Map;for(let a of A)c.set(f(a),(c.get(f(a))||0)+1);return B.reduce((z,b)=>z+(c.get(f(b))||0),0)};let z=dot(u)+dot(v)-dot(a=>u(a)*p+v(a));if(z!==Z[i])throw Error("zero incidence mismatch")}
 // Independent norm expression.
 let replay=new Set;for(let a of A)for(let b of B){let x=a[0]-b[0],y=a[1]-b[1],v=(2*x-y)**2+3*y*y;if(v%4)throw Error("norm");replay.add(v/4)}
 if(replay.size!==palette.length||palette.some(x=>!replay.has(x)))throw Error("palette replay");
 return {n:N,K:palette.length,palette,A,B,Z,multi,sum,sumB,meanLogSplit:logB/n2,R2,D:max,gcd:palette.reduce(gcd),subperiod:4*R2<ps.reduce((a,b)=>a*b,1),A0,S,averageRemoved:avgRem,meanDen:A0-avgRem-Math.log(sum/n2)/4,exactSplitDiagnostic:A0-avgRem-logB/(4*n2),worstDen:A0-(.25+1/Math.min(...bs))*Math.log(4*R2),excludedKDiagnostic:cap}
}
function pick(ps,qs,n){
 let rr=ps.map(roots), best=null;
 for(let z=0;z<16;z++){
  let strips=ps.map((p,i)=>{let q=qs[i],s=Math.floor(rand()*p),t=Math.floor(rand()*p);let U=new Set,V=new Set;for(let a=0;a<q;a++){U.add(mod(s+a,p));V.add(mod(t+a,p))}return [U,V]});
  let pts=[];for(let x=-85;x<=85;x++)for(let y=-85;y<=85;y++){let good=true;for(let j=0;j<ps.length;j++){let p=ps[j],[s,t]=rr[j],[U,V]=strips[j];if(U.has(mod(x+s*y,p))===V.has(mod(x+t*y,p))){good=false;break}}if(good)pts.push([x,y])}
  pts.sort((a,b)=>norm(...a)-norm(...b)||a[0]-b[0]||a[1]-b[1]);if(pts.length<3*n)continue;let radius=norm(...pts[2*n-1]);if(!best||radius<best.radius)best={strips: strips.map(z=>z.map(s=>[...s])),pts:pts.slice(0,Math.min(5*n,pts.length)),radius};
 }
 if(!best)throw Error("no occupancy");
 return best;
}
function optimize(pts,n,ps,lambda,initial){
 let idx=initial.slice(), used=new Set(idx), A=idx.slice(0,n),B=idx.slice(n), cnt=new Map,multi=0;
 const cache=pts.map(a=>pts.map(b=>{let l=dist(a,b),h=ps.reduce((t,p)=>t+(l%p===0),0);return[l,+(h>=2)]}));
 function update(a,b,d){let [l,h]=cache[a][b],x=(cnt.get(l)||0)+d;if(x<0)throw Error("negative");if(x)cnt.set(l,x);else cnt.delete(l);multi+=d*h}
 for(let a of A)for(let b of B)update(a,b,1);
 let score=()=>cnt.size-lambda*multi/n;
 let best=idx.slice(),bestScore=score(),accepted=0;
 for(let it=0;it<2200;it++){
  let i=Math.floor(rand()*2*n),j=Math.floor(rand()*pts.length);if(used.has(j))continue;
  let a=idx[i],old=score(),op=i<n?idx.slice(n):idx.slice(0,n);
  for(let b of op){update(a,b,-1);update(j,b,1)}
  let ns=score();if(ns<=old||rand()<Math.exp((old-ns)/(.6*(1-it/2200)+.05))){used.delete(a);used.add(j);idx[i]=j;accepted++;if(ns<bestScore){bestScore=ns;best=idx.slice()}}else for(let b of op){update(j,b,-1);update(a,b,1)}
 }
 return {A:best.slice(0,n).map(i=>pts[i]),B:best.slice(n).map(i=>pts[i]),accepted};
}
let rows=[];
for(let i=0;i<pools.length;i++)for(let n of [12,24,36]){
 let ps=pools[i],qs=widths[i],pick0=pick(ps,qs,n),idx=Array.from({length:2*n},(_,i)=>i);
 for(let k=idx.length-1;k>0;k--){let j=Math.floor(rand()*(k+1));[idx[k],idx[j]]=[idx[j],idx[k]]}
 let base=assess(idx.slice(0,n).map(i=>pick0.pts[i]),idx.slice(n).map(i=>pick0.pts[i]),ps,qs);
 let a=optimize(pick0.pts,n,ps,0,idx),b=optimize(pick0.pts,n,ps,12,idx);
 let pure=assess(a.A,a.B,ps,qs),cover=assess(b.A,b.B,ps,qs);
 for(let x of [base,pure,cover]){for(let z of x.A.concat(x.B))for(let j=0;j<ps.length;j++){let p=ps[j],[s,t]=roots(p),[U,V]=pick0.strips[j];if(U.includes(mod(z[0]+s*z[1],p))===V.includes(mod(z[0]+t*z[1],p)))throw Error("strip")}}
 rows.push({ps,qs,strips:pick0.strips,ambient:pick0.pts.length,base,pure,cover,accepted:[a.accepted,b.accepted]})
}
return {classification:"RESEARCH_ONLY",seed:661180,rows,summary:{configs:3*rows.length,edges:rows.reduce((s,r)=>s+3*r.base.n**2,0),bothActive:rows.reduce((s,r)=>s+[r.base,r.pure,r.cover].filter(x=>x.Z.every(z=>z>0)).length,0),primitiveSubperiod:rows.reduce((s,r)=>s+[r.base,r.pure,r.cover].filter(x=>x.gcd===1&&x.subperiod).length,0),positiveMean:rows.reduce((s,r)=>s+[r.base,r.pure,r.cover].filter(x=>x.meanDen>0).length,0),positiveExactSplit:rows.reduce((s,r)=>s+[r.base,r.pure,r.cover].filter(x=>x.exactSplitDiagnostic>0).length,0),positiveWorst:rows.reduce((s,r)=>s+[r.base,r.pure,r.cover].filter(x=>x.worstDen>0).length,0)}}}

console.log(JSON.stringify(run(),null,2));
