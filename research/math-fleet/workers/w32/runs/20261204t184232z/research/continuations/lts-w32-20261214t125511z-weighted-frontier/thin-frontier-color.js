function experiment(){
 const norm=([x,y])=>x*x-x*y+y*y,dist=(a,b)=>norm([a[0]-b[0],a[1]-b[1]]),mod=(x,p)=>(x%p+p)%p,gcd=(a,b)=>b?gcd(b,a%b):Math.abs(a);
 let seed=32525127;const rand=()=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return seed/2**32},ri=n=>Math.floor(rand()*n);
 function roots(p){return Array.from({length:p},(_,i)=>i).filter(x=>mod(x*x+x+1,p)===0)}
 function sample(p,q,kind,offset){let a=Array.from({length:p},(_,i)=>i);if(kind===0)return new Set(a.slice(0,q).map(i=>mod(i+offset,p)));if(kind===1){let st=1+ri(p-1);return new Set(a.slice(0,q).map(i=>mod(i*st+offset,p)))}for(let i=p-1;i>0;i--){let j=ri(i+1);[a[i],a[j]]=[a[j],a[i]]}return new Set(a.slice(0,q))}
 function fitMin(W,p,rs){let par=Array.from({length:2*p},(_,i)=>i);const f=x=>{while(par[x]!==x){par[x]=par[par[x]];x=par[x]}return x};for(let [x,y] of W)par[f(mod(x+rs[0]*y,p))]=f(p+mod(x+rs[1]*y,p));let comp=new Map;for(let i=0;i<2*p;i++){let a=f(i);if(!comp.has(a))comp.set(a,[0,0]);comp.get(a)[+(i>=p)]++}let dp=Array(p+1).fill(0n);dp[0]=1n;for(let [a,b] of comp.values()){let nd=dp.slice();for(let x=a;x<=p;x++)nd[x]|=dp[x-a]<<BigInt(b);dp=nd;}for(let q=1;q<p;q++)if((dp[q]>>BigInt(p-q))&1n)return q;return null}
 let rows=[];
 for(let [ps,qs] of [[[7,13,43,61],[2,3,8,12]],[[7,19,67,103],[2,4,12,18]]]){
  const rs=ps.map(roots),P=ps.reduce((a,b)=>a*b,1),radius2=10000,h=Math.ceil(2*Math.sqrt(radius2/3)),pool=[];
  for(let x=-h;x<=h;x++)for(let y=-h;y<=h;y++)if(norm([x,y])<=radius2)pool.push([x,y]);pool.sort((a,b)=>norm(a)-norm(b)||a[0]-b[0]||a[1]-b[1]);
  for(let n of [24,48,96]){
   let bestW=null,offsetTries=48;
   for(let t=0;t<offsetTries;t++){
    let sets=ps.map((p,i)=>[sample(p,qs[i],t%3,ri(p)),sample(p,qs[i],t%3,ri(p))]),W=[];
    for(let a of pool){if(sets.every(([S,T],i)=>S.has(mod(a[0]+rs[i][0]*a[1],ps[i]))!==T.has(mod(a[0]+rs[i][1]*a[1],ps[i]))))W.push(a);if(W.length===2*n)break}
    if(W.length<2*n)continue;let R2=norm(W.at(-1)),sum=W.reduce((s,a)=>s+norm(a),0);if(!bestW||R2<bestW.R2||R2===bestW.R2&&sum<bestW.sum)bestW={W,sets,R2,sum};
   }
   if(!bestW)throw Error("no mask");let {W,sets,R2}=bestW,NN=2*n,labels=new Map;
   for(let i=0;i<NN;i++)for(let j=i+1;j<NN;j++){let L=dist(W[i],W[j]);if(!labels.has(L))labels.set(L,[]);labels.get(L).push([i,j])}
   const ls=[...labels.entries()],count=color=>{let palette=[],g=0,act=ps.map(()=>0),mixed=0;for(let [L,edges] of ls){let e=0;for(let [i,j] of edges)if(color[i]!==color[j])e++;if(e){palette.push(L);g=gcd(g,L);ps.forEach((p,i)=>{if(L%p===0)act[i]+=e});mixed+=e}}if(mixed!==n*n)throw Error("imbalance");return{K:palette.length,palette:palette.sort((a,b)=>a-b),g,act,valid:g===1&&act.every(x=>x>0)}};
   const baseline=Array.from({length:NN},(_,i)=>i<n?0:1),bscore=count(baseline);let best=null;
   function consider(color,method){const s=count(color);if(s.valid&&(!best||s.K<best.K))best={...s,color:color.slice(),method};return s}
   consider(baseline,"radial");consider(Array.from({length:NN},(_,i)=>i%2),"alternating");
   function f(par,x){while(par[x]!==x)x=par[x];return x}
   function components(par){let cs=new Map;for(let i=0;i<NN;i++){let r=f(par,i);if(!cs.has(r))cs.set(r,[]);cs.get(r).push(i)}return [...cs.values()]}
   function possible(par){let d=1n;for(let c of components(par))d|=d<<BigInt(c.length);return Boolean((d>>BigInt(n))&1n)}
   function colorOf(par){let cs=components(par),dp=[1n];for(let c of cs)dp.push(dp.at(-1)|(dp.at(-1)<<BigInt(c.length)));let k=n,c=Array(NN).fill(1);for(let i=cs.length-1;i>=0;i--){if((dp[i]>>BigInt(k))&1n)continue;for(let j of cs[i])c[j]=0;k-=cs[i].length}if(k!==0)throw Error("DP");return c}
   for(let t=0;t<64;t++){
    let priorities=ls.map(([L,E])=>({L,E,priority:(t===0?E.length:t===1?-E.length:Math.log(E.length+1)*(t%3-1)+rand()*3)}));priorities.sort((a,b)=>b.priority-a.priority||a.L-b.L);
    let par=Array.from({length:NN},(_,i)=>i),deleted=0;
    for(let {E} of priorities){let next=par.slice();for(let [i,j] of E)next[f(next,i)]=f(next,j);if(possible(next)){par=next;deleted++}}
    const c=colorOf(par),s=consider(c,"component deletion");if(s.K>ls.length-deleted)throw Error("deletion");
   }
   if(!best)throw Error("no valid coloring");let preSwap=best.K,working=best.color.slice(),hs=new Int32Array(4*R2+1),K=0;
   function reset(){hs.fill(0);K=0;for(let i=0;i<NN;i++)for(let j=i+1;j<NN;j++)if(working[i]!==working[j]){let L=dist(W[i],W[j]);if(!hs[L]++)K++}}reset();
   function adj(L,d){let was=hs[L];hs[L]+=d;if(hs[L]<0)throw Error("negative");if(!was&&hs[L])K++;if(was&&!hs[L])K--}
   function swap(i,j){for(let k=0;k<NN;k++)if(k!==i&&k!==j){adj(dist(W[i],W[k]),working[i]===working[k]?1:-1);adj(dist(W[j],W[k]),working[j]===working[k]?1:-1)}[working[i],working[j]]=[working[j],working[i]]}
   for(let t=0;t<10000;t++){if(t%2500===0){working=best.color.slice();reset()}let i=ri(NN),j=ri(NN);if(working[i]===working[j])continue;let old=K;swap(i,j);let temp=0.75*(1-(t%2500)/2500);if(K>old&&rand()>=Math.exp((old-K)/temp)){swap(i,j);continue}if(K<best.K){let s=consider(working,"component + swap");if(s.K!==K)throw Error("incremental")}}
   let A=W.filter((_,i)=>best.color[i]===0),B=W.filter((_,i)=>best.color[i]===1),check=new Map;for(let a of A)for(let b of B){let dx=a[0]-b[0],dy=a[1]-b[1],L=((2*dx-dy)**2+3*dy*dy)/4;check.set(L,(check.get(L)||0)+1)}
   if(check.size!==best.K||[...check.keys()].sort((a,b)=>a-b).join()!==best.palette.join()||A.length!==n||B.length!==n||4*R2>=P)throw Error("independent palette");
   const minWidths=ps.map((p,i)=>fitMin(W,p,rs[i]));if(minWidths.some((q,i)=>q===null||q>qs[i]))throw Error("minimum width");
   rows.push({n,ps,qs,minWidths,roots:rs,P,R2,sets:sets.map(x=>x.map(s=>[...s].sort((a,b)=>a-b))),A,B,palette:best.palette,K:best.K,radialK:bscore.K,radialValid:bscore.valid,componentK:preSwap,method:best.method,activeEdges:best.act,gcd:best.g,ambientLabels:ls.length,mixedEdges:n*n});
  }
 }
 return{classification:"RESEARCH_ONLY",offsetTries:48,componentOrders:64,swapTrials:10000,rows};
}
console.log(JSON.stringify(experiment(),null,2));
