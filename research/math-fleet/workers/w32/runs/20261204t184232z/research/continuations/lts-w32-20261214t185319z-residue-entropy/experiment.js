function experiment(){
 const pools=[[7,13,19,73,313],[7,19,37,109,1009],[13,19,31,127,1009]], ns=[20,40,80,120];
 const norm=([x,y])=>x*x-x*y+y*y, sub=(a,b)=>[a[0]-b[0],a[1]-b[1]], mul=([a,b],[c,d])=>[a*c-b*d,a*d+b*c-b*d], mod=(x,p)=>((x%p)+p)%p;
 const gcd=(a,b)=>b?gcd(b,a%b):Math.abs(a), pop=x=>x.toString(2).replace(/0/g,"").length;
 const masks=Array.from({length:32},(_,i)=>i).filter(x=>pop(x)===3);
 let seed=123456789;const rnd=k=>{seed=(Math.imul(1664525,seed)+1013904223)>>>0;return seed%k};
 function getAlpha(p){for(let x=0;x<=2*Math.sqrt(p)+1;x++)for(let y=-2*Math.sqrt(p)|0;y<=2*Math.sqrt(p)+1;y++)if(norm([x,y])===p)return [x,y];throw p}
 function stats(A,B,ps,prod){
  const labels=new Map(), cA=new Map(), cB=new Map();let r=0,all=0,coverage=Array(6).fill(0);
  for(const a of A){r=Math.max(r,norm(a.xy));if(!cA.has(a.t))cA.set(a.t,[]);cA.get(a.t).push(a)}
  for(const b of B){r=Math.max(r,norm(b.xy));if(!cB.has(b.t))cB.set(b.t,[]);cB.get(b.t).push(b)}
  for(const a of A)for(const b of B){const L=norm(sub(a.xy,b.xy));if(!L)throw "overlap";labels.set(L,(labels.get(L)||0)+1);let c=0;for(let i=0;i<5;i++)if(L%ps[i]===0){c++;all|=1<<i}coverage[c]++;if(L%prod(a.t&b.t)!==0)throw "cover"}
  const dia=X=>Math.max(0,...X.flatMap(a=>X.map(b=>norm(sub(a.xy,b.xy)))));
  const cap=(X,Y)=>{let d=dia(X), t=X[0].t,s=Y[0].t,step=prod(t)*prod(t&~s);return d<step?1:Math.min(X.length,Math.max(1,Math.floor(Math.sqrt(16*d/step))))};
  let constraints=[],byD=new Map(),bestPin=0,actualPairMax=0;
  for(const [t,X] of cA)for(const [s,Y] of cB){
   let lo=Infinity,hi=0,loc=new Set(),pa=0,pb=0;
   for(const a of X){let zz=new Set();for(const b of Y){let l=norm(sub(a.xy,b.xy));lo=Math.min(lo,l);hi=Math.max(hi,l);loc.add(l);zz.add(l)}pa=Math.max(pa,zz.size)}
   for(const b of Y){let zz=new Set(X.map(a=>norm(sub(a.xy,b.xy))));pb=Math.max(pb,zz.size)}
   let d=prod(t&s), lb=Math.max(Math.ceil(X.length/cap(X,Y)),Math.ceil(Y.length/cap(Y,X)));
   if(lb>loc.size)throw "cap";
   constraints.push({t,s,d,lo,hi,lb,actual:loc.size,pin:Math.max(pa,pb)});
   byD.set(d,Math.max(byD.get(d)||0,lb));actualPairMax=Math.max(actualPairMax,loc.size);
  }
  for(const [X,Y] of [[A,B],[B,A]])for(const a of X)bestPin=Math.max(bestPin,new Set(Y.map(b=>norm(sub(a.xy,b.xy)))).size);
  const intersect=(a,b)=>{let d=a.d/gcd(a.d,b.d)*b.d;return Math.max(0,Math.floor(Math.min(a.hi,b.hi)/d)-Math.floor((Math.max(a.lo,b.lo)-1)/d))};
  // Greedy lower certificate: for every newly selected constraint subtract
  // an upper bound on overlap with earlier constraints. Pairwise overlap
  // cannot exceed either whole arithmetic progression, even without strict tags.
  let best=0,chosen=[];
  const orderings=[...constraints.map((_,i)=>i),-1];
  for(const start of orderings){let set=[],bound=0,rest=[...constraints];if(start>=0){let a=constraints[start];set.push(a);bound=a.lb;rest=rest.filter(b=>b!==a)}
   while(rest.length){let bestC=null,bestGain=0;for(const c of rest){let gain=c.lb-set.reduce((s,a)=>s+Math.min(intersect(a,c),Math.floor(a.hi/a.d)-Math.floor((a.lo-1)/a.d),Math.floor(c.hi/c.d)-Math.floor((c.lo-1)/c.d)),0);if(gain>bestGain){bestGain=gain;bestC=c}}if(!bestC)break;set.push(bestC);bound+=bestGain;rest=rest.filter(c=>c!==bestC)}
   if(bound>best){best=bound;chosen=set.map(c=>[c.t,c.s])}
  }
  if(best>labels.size)throw "aggregation";
  let g=0;for(const l of labels.keys())g=gcd(g,l);
  return {K:labels.size,radius2:r,gcd:g,coverage,active:all,bestPin,actualPairMax,basic:Math.max(...byD.values()),arithmeticBound:best,chosen,edgeCount:A.length*B.length, A:A.map(a=>[a.t,...a.xy]),B:B.map(a=>[a.t,...a.xy])}
 }
 let out=[];
 for(const ps of pools){
  const alphas=ps.map(getAlpha),roots=ps.map((p,i)=>{for(let r=0;r<p;r++)if(mod(r*r+r+1,p)===0&&mod(alphas[i][0]+r*alphas[i][1],p)===0)return r;throw p});
  const prod=t=>ps.reduce((s,p,i)=>t>>i&1?s*p:s,1),tag=([x,y])=>ps.reduce((s,p,i)=>mod(x+roots[i]*y,p)===0?s|1<<i:s,0);
  const cells=new Map();
  for(const t of masks){let a=[1,0];for(let i=0;i<5;i++)if(t>>i&1)a=mul(a,alphas[i]);let L=[];for(let x=-10;x<=10;x++)for(let y=-10;y<=10;y++){let xy=mul(a,[x,y]);if(tag(xy)===t)L.push({t,xy,key:xy.join(",")})}L.sort((a,b)=>norm(a.xy)-norm(b.xy)||a.key.localeCompare(b.key));cells.set(t,L)}
  const universe=[...cells.values()].flat();
  for(const n of ns){
   let A=[],B=[];
   for(let i=0;i<masks.length;i++){let t=masks[i],q=Math.floor(n/10)+(i<n%10?1:0),L=cells.get(t);if(L.length<2*q)throw "quota";for(let j=0;j<q;j++){A.push(L[2*j]);B.push(L[2*j+1])}}
   const init=stats(A,B,ps,prod), ceiling=init.radius2, candidates=universe.filter(a=>norm(a.xy)<=ceiling);
   let used=new Set([...A,...B].map(a=>a.key)),cnt=new Map();
   function add(l,delta){let z=(cnt.get(l)||0)+delta;if(z<0)throw "counter";if(z)cnt.set(l,z);else cnt.delete(l)}
   for(const a of A)for(const b of B)add(norm(sub(a.xy,b.xy)),1);
   let moves=0;
   for(let it=0;it<5000;it++){
    let color=rnd(7)%2, X=color?B:A,Y=color?A:B,i=rnd(n),old=X[i],cand=candidates[rnd(candidates.length)];if(used.has(cand.key))continue;
    if(cand.t!==old.t&&X.filter(a=>a.t===old.t).length===1)continue;
    let before=cnt.size;for(const b of Y){add(norm(sub(old.xy,b.xy)),-1);add(norm(sub(cand.xy,b.xy)),1)}
    if(cnt.size<before||(cnt.size===before&&norm(cand.xy)<norm(old.xy))){used.delete(old.key);used.add(cand.key);X[i]=cand;moves++}
    else for(const b of Y){add(norm(sub(cand.xy,b.xy)),-1);add(norm(sub(old.xy,b.xy)),1)}
   }
   const final=stats(A,B,ps,prod);if(final.K!==cnt.size||final.K>init.K||final.radius2>ceiling||final.gcd!==1||final.active!==31)throw "final";
   // Compact lattice control: same n, parity coloring nearest nonzero lattice points.
   let grid=[];for(let x=-20;x<=20;x++)for(let y=-20;y<=20;y++)grid.push([x,y]);grid.sort((a,b)=>norm(a)-norm(b)||a[0]-b[0]||a[1]-b[1]);let ca=grid.filter(a=>(a[0]&1)===0).slice(0,n),cb=grid.filter(a=>(a[0]&1)===1).slice(0,n),control=new Set(ca.flatMap(a=>cb.map(b=>norm(sub(a,b))))).size;
   out.push({ps,alphas,roots,n,moves,control,init,final});
  }
 }
 return out;
}
console.log(JSON.stringify(experiment(),null,2));
