function search(input){
 const N=([x,y])=>x*x-x*y+y*y,D=(a,b)=>N([a[0]-b[0],a[1]-b[1]]),key=z=>z.join(","),gcd=(a,b)=>b?gcd(b,a%b):Math.abs(a),mod=(x,p)=>(x%p+p)%p;
 function fit(W,p,q,rs){
  let par=Array.from({length:2*p},(_,i)=>i);function f(x){while(par[x]!==x){par[x]=par[par[x]];x=par[x]}return x}
  for(let [x,y] of W)par[f(mod(x+rs[0]*y,p))]=f(p+mod(x+rs[1]*y,p));
  let cs=new Map;for(let i=0;i<2*p;i++){let a=f(i);if(!cs.has(a))cs.set(a,[[],[]]);cs.get(a)[+(i>=p)].push(i%p)}
  let isoL=[],isoR=[],active=[];for(let [a,b] of cs.values()){if(!a.length)isoR.push(...b);else if(!b.length)isoL.push(...a);else active.push([a,b])}
  let dp=Array(q+1).fill(0n);dp[0]=1n;let history=[dp],mask=(1n<<BigInt(p-q+1))-1n;
  for(let [a,b] of active){let next=dp.slice();for(let l=a.length;l<=q;l++)next[l]|=(dp[l-a.length]<<BigInt(b.length))&mask;dp=next;history.push(dp)}
  let l=-1,rr=-1;outer:for(let i=Math.max(0,q-isoL.length);i<=q;i++)for(let j=Math.max(0,p-q-isoR.length);j<=p-q;j++)if((dp[i]>>BigInt(j))&1n){l=i;rr=j;break outer}
  if(l<0)return null;let S=isoL.slice(0,q-l),nonT=isoR.slice(0,p-q-rr);
  for(let i=active.length-1;i>=0;i--){let [a,b]=active[i];if((history[i][l]>>BigInt(rr))&1n)continue;S.push(...a);nonT.push(...b);l-=a.length;rr-=b.length}
  if(l||rr)throw Error("backtrack");let excluded=new Set(nonT),T=Array.from({length:p},(_,i)=>i).filter(i=>!excluded.has(i)),s=new Set(S),t=new Set(T);
  if(S.length!==q||T.length!==q||W.some(([x,y])=>s.has(mod(x+rs[0]*y,p))===t.has(mod(x+rs[1]*y,p))))throw Error("bad fit");return [S.sort((a,b)=>a-b),T];
 }
 let rows=[];
 for(let row of input.rows){
  let {n,si,ps,qs,roots,P}=row, W=row.A.concat(row.B).map(x=>x.slice()), sets=row.sets, cap=row.actualR2, h=Math.ceil(2*Math.sqrt(cap/3)), pool=[];
  for(let x=-h;x<=h;x++)for(let y=-h;y<=h;y++)if(N([x,y])<=cap)pool.push([x,y]);
  let rng=(928141+(si+1)*123123+n*45121)>>>0;const rnd=()=>{rng=(Math.imul(rng,1664525)+1013904223)>>>0;return rng/4294967296},ri=n=>Math.floor(rnd()*n);
  let hist=new Int32Array(4*cap+1),K=0,radSum=W.reduce((s,a)=>s+N(a),0);
  function adj(L,d){let a=hist[L];hist[L]+=d;if(hist[L]<0)throw Error("negative");if(!a&&hist[L])K++;if(a&&!hist[L])K--}
  function reset(v){W=v.map(x=>x.slice());hist.fill(0);K=0;for(let a=0;a<n;a++)for(let b=n;b<2*n;b++)adj(D(W[a],W[b]),1);radSum=W.reduce((s,a)=>s+N(a),0)}
  function eligible(W,ss){return ps.every((p,i)=>{let S=new Set(ss[i][0]),T=new Set(ss[i][1]);return W.every(([x,y])=>S.has(mod(x+roots[i][0]*y,p))!==T.has(mod(x+roots[i][1]*y,p)))})}
  function allFit(W){let ss=[];for(let i=0;i<ps.length;i++){let t=fit(W,ps[i],qs[i],roots[i]);if(!t)return null;ss.push(t)}return ss}
  function valid(){let g=0,act=ps.map(()=>false);for(let L=1;L<hist.length;L++)if(hist[L]){g=gcd(g,L);ps.forEach((p,i)=>{if(L%p===0)act[i]=true})}return g===1&&act.every(Boolean)}
  reset(W);if(K!==row.K||!valid()||!eligible(W,sets))throw Error("seed");
  let best={W:W.map(x=>x.slice()),sets,K,radSum},accepted=0,clusterAccepted=0,refit=0,uphill=0,invalid=0;
  for(let t=0;t<16000;t++){
   if(t%4000===0){reset(best.W);sets=best.sets}
   const i=ri(2*n),mode=ri(7);let ix=[i],newp=[],a=W[i],dx=ri(7)-3,dy=ri(7)-3;
   if(mode===0){let j=i<n?n+ri(n):ri(n);ix.push(j);newp=[W[j],a]}
   else if(mode===1){newp=[pool[ri(pool.length)]]}
   else if(mode===2){newp=[[a[0]+dx,a[1]+dy]]}
   else if(mode===3){let j=ri(2*n);if(i===j)continue;ix.push(j);newp=[[a[0]+dx,a[1]+dy],[W[j][0]-dx,W[j][1]-dy]]}
   else{
    let count=[2,3,4,6][ri(4)],same=mode===4;
    ix=Array.from({length:2*n},(_,j)=>j).filter(j=>!same||(j<n)===(i<n)).sort((j,k)=>D(a,W[j])-D(a,W[k])||j-k).slice(0,count);
    if(mode===6){let center=a;newp=ix.map(j=>{let x=W[j][0]-center[0],y=W[j][1]-center[1];return [center[0]+x-y+dx,center[1]-y+dy]})}
    else newp=ix.map(j=>[W[j][0]+dx,W[j][1]+dy])
   }
   let changed=new Map(ix.map((j,k)=>[j,newp[k]])); if(newp.some(x=>N(x)>cap)||new Set(W.map((x,j)=>key(changed.get(j)||x))).size!==2*n||ix.every((j,k)=>key(W[j])===key(newp[k])))continue;
   let old=K,oldSum=radSum,newSum=oldSum+newp.reduce((s,x)=>s+N(x),0)-ix.reduce((s,j)=>s+N(W[j]),0),edges=[];
   for(let j of ix){if(j<n){for(let l=n;l<2*n;l++)edges.push([j,l])}else for(let l=0;l<n;l++)if(!changed.has(l))edges.push([l,j])}
   for(let [j,l] of edges){adj(D(W[j],W[l]),-1);adj(D(changed.get(j)||W[j],changed.get(l)||W[l]),1)}
   let T=0.95*(1-(t%4000)/4000),diff=K-old,accept=diff<0||(diff===0&&(newSum<=oldSum||rnd()<0.08))||(diff>0&&rnd()<Math.exp(-diff/T));
   let ns=null,WW=null;if(accept&&valid()){WW=W.map((x,j)=>changed.get(j)||x);if(eligible(WW,sets))ns=sets;else{ns=allFit(WW);if(ns)refit++}}
   if(ns){W=WW;sets=ns;radSum=newSum;accepted++;if(ix.length>=3)clusterAccepted++;if(diff>0)uphill++;if(K<best.K||(K===best.K&&radSum<best.radSum))best={W:W.map(x=>x.slice()),sets,K,radSum}}
   else{invalid++;for(let [j,l] of edges){adj(D(changed.get(j)||W[j],changed.get(l)||W[l]),-1);adj(D(W[j],W[l]),1)}if(K!==old)throw Error("rollback")}
  }
  reset(best.W);sets=best.sets;let A=W.slice(0,n),B=W.slice(n),palette=[];for(let L=1;L<hist.length;L++)if(hist[L])palette.push(L);
  let full=new Map;for(let a of A)for(let b of B){let l=D(a,b);full.set(l,(full.get(l)||0)+1)}
  if(full.size!==K||[...full].some(([l,c])=>hist[l]!==c)||!valid()||!eligible(W,sets)||K>row.K||4*cap>=P)throw Error("final");
  rows.push({si,n,ps,qs,roots,P,A,B,sets,palette,K,previousK:row.K,actualR2:Math.max(...W.map(N)),cap,accepted,clusterAccepted,refit,uphill,invalid})
 }
 return{classification:"RESEARCH_ONLY",proposals_per_row:16000,rows}
}
console.log(JSON.stringify(search(JSON.parse(require('fs').readFileSync(process.argv[2],'utf8'))),null,2));
