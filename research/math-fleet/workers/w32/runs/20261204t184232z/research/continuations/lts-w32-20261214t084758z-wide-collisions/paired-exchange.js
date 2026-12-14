function optimize(input){
const N=([x,y])=>x*x-x*y+y*y,D=(a,b)=>N([a[0]-b[0],a[1]-b[1]]),id=z=>z.join(","),gcd=(a,b)=>b?gcd(b,a%b):Math.abs(a),mod=(x,p)=>(x%p+p)%p;
function solve(W,p,q,rs){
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
for(const row of input.rows){
 const {n,ps,qs,roots}=row; let W=[...row.A,...row.B].map(z=>z.slice()),sets=row.sets,hist=new Map,state=(987654321+row.si*12345+row.seed*654321)>>>0;
 const rnd=k=>{state=(Math.imul(state,1664525)+1013904223)>>>0;return Math.floor(state/4294967296*k)};
 function upd(L,v){let t=(hist.get(L)||0)+v;if(t<0)throw Error("negative");if(t)hist.set(L,t);else hist.delete(L)}
 for(let i=0;i<n;i++)for(let j=n;j<2*n;j++)upd(D(W[i],W[j]),1);
 const initial=hist.size,rad=Math.ceil(Math.sqrt(row.radius2)*1.12),lim=Math.ceil(rad*2/Math.sqrt(3));let pool=[];
 for(let x=-lim;x<=lim;x++)for(let y=-lim;y<=lim;y++)if(N([x,y])<=rad*rad)pool.push([x,y]);
 const allSolve=W=>{let ss=[];for(let k=0;k<ps.length;k++){let s=solve(W,ps[k],qs[k],roots[k]);if(!s)return null;ss.push(s)}return ss};
 let accepted=0,paired=0,indivInfeasible=0,check=0,rejected=0,activeReject=0;
 const active=()=>ps.every(p=>[...hist.keys()].some(L=>L%p===0))&&[...hist.keys()].reduce(gcd,0)===1;
 for(let t=0;t<24000;t++){
  let i=rnd(2*n),j=rnd(2*n),mode=rnd(6),ix=[i],z=W[i],w,zz;const dx=rnd(7)-3,dy=rnd(7)-3;
  if(mode===0){j=i<n?n+rnd(n):rnd(n);ix.push(j);w=W[j];zz=z;}
  else if(mode<=3&&j!==i){ix.push(j);w=[z[0]+dx,z[1]+dy];let v=W[j];zz=mode===1?[v[0]+dx,v[1]+dy]:mode===2?[v[0]-dx,v[1]-dy]:[v[0]+rnd(7)-3,v[1]+rnd(7)-3];}
  else{w=mode===4?[z[0]+dx,z[1]+dy]:pool[rnd(pool.length)];}
  let nw=ix.length===1?[w]:[w,zz];if(nw.some(x=>N(x)>rad*rad)||nw.some((x,k)=>id(x)===id(W[ix[k]])))continue;
  let ov=ix.map(i=>W[i]),map=new Map(ix.map((i,k)=>[i,nw[k]]));let ids=new Set(W.map((x,i)=>id(map.get(i)||x)));if(ids.size!==2*n)continue;
  let edges=[];for(let i of ix){if(i<n){for(let j=n;j<2*n;j++)edges.push([i,j])}else for(let j=0;j<n;j++)if(!map.has(j))edges.push([j,i])}
  let oldK=hist.size;for(let [i,j] of edges){upd(D(W[i],W[j]),-1);upd(D(map.get(i)||W[i],map.get(j)||W[j]),1)}
  let better=hist.size<oldK||(hist.size===oldK&&nw.reduce((s,z)=>s+N(z),0)<=ov.reduce((s,z)=>s+N(z),0));
  let ss=null;
  if(better){if(mode===0){if(active())ss=sets;}else{check++;let next=W.slice();ix.forEach((i,k)=>next[i]=nw[k]);ss=allSolve(next);if(!ss)rejected++;else if(!active()){activeReject++;ss=null}}}
  if(ss){if(ix.length===2&&mode!==0){paired++;let single=W.slice();single[ix[0]]=nw[0];let single2=W.slice();single2[ix[1]]=nw[1];if(!allSolve(single)||!allSolve(single2))indivInfeasible++}
    ix.forEach((i,k)=>W[i]=nw[k]);sets=ss;accepted++;
  }else for(let [i,j] of edges){upd(D(map.get(i)||W[i],map.get(j)||W[j]),-1);upd(D(W[i],W[j]),1)}
 }
 const A=W.slice(0,n),B=W.slice(n),pal=[...hist.keys()].sort((a,b)=>a-b),actual=new Map;for(let a of A)for(let b of B){let l=D(a,b);actual.set(l,(actual.get(l)||0)+1)}if(actual.size!==hist.size||[...actual].some(([k,v])=>hist.get(k)!==v))throw Error("incremental histogram mismatch");
 let radius2=Math.max(...W.map(N));if(!active()||4*radius2>=row.P||!allSolve(W))throw Error("invalid result");
 rows.push({si:row.si,seed:row.seed,n,ps,qs,roots,P:row.P,A,B,sets,palette:pal,K:pal.length,initialK:initial,radius2,initialRadius:row.radius2,accepted,paired,indivInfeasible,check,rejected,activeReject});
}
return {rows,proposals_per_row:24000};
}
const fs=require('fs');console.log(JSON.stringify(optimize(JSON.parse(fs.readFileSync(process.argv[2],'utf8')))));
