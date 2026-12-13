"use strict";
const blockExperiment = function blockExperiment(){
 const ck=(x,s)=>{if(!x)throw Error(s)};
 const mul=(a,b)=>[a[0]*b[0]-a[1]*b[1],a[0]*b[1]+a[1]*b[0]],add=(a,b)=>[a[0]+b[0],a[1]+b[1]],sc=(a,k)=>[a[0]*BigInt(k),a[1]*BigInt(k)],N=a=>a[0]*a[0]+a[1]*a[1];
 const g=[[2n,1n],[3n,2n],[10n,1n],[10n,3n],[28n,15n],[22n,23n]].reduce(mul,[1n,0n]),gc=[g[0],-g[1]],pn=N(g);
 const gcd=(x,y)=>{while(y){let t=x%y;x=y;y=t}return x};
 function pool(d){
  let f=[[1]];for(let b of [2,3,5,7].slice(0,d)){let z=[];for(let q of f)for(let a of [[1,b],[b,1]]){let v=Array(q.length+1).fill(0);for(let j=0;j<q.length;j++){v[j]+=q[j]*a[0];v[j+1]+=q[j]*a[1]}z.push(v)}f=z}return f;
 }
 function run(d,k,mode){
  const hs=pool(d),h=hs.length,L=2*d+3;
  const shifts=Array.from({length:k+1},(_,j)=>mode==="sidon"?L*(2**j-1):mode==="jitter"&&j>0&&j<k?j*L+(j%2?1:-1):j*L);
  const D=shifts[k]+d;
  let gp=[[1n,0n]],cp=[[1n,0n]];for(let i=1;i<=D;i++){gp.push(mul(gp[i-1],g));cp.push(mul(cp[i-1],gc))}
  const basis=gp.map((x,i)=>mul(x,cp[D-i]));
  const evalP=c=>c.reduce((s,v,i)=>v?add(s,sc(basis[i],v)):s,[0n,0n]);
  const A=[],B=[];
  for(let i=0;i<(h+1)**k;i++){
   let v=i,active=0,zeros=0,word=[];
   const base=Array(D+1).fill(0);
   for(let j=0;j<k;j++){const t=v%(h+1);v=Math.floor(v/(h+1));word.push(t);if(t){active++;hs[t-1].forEach((x,b)=>base[shifts[j]+b]=x)}else zeros++}
   for(let e=0;e<2;e++){let c=base.slice();if(e)hs[0].forEach((x,b)=>c[shifts[k]+b]=x);const pt={c,coord:evalP(c),zeros,e,word};( (active+e)%2?B:A ).push(pt);}
  }
  const n=A.length;ck(B.length===n&&new Set([...A,...B].map(a=>a.coord.join(","))).size===2*n,"balanced disjoint");
  const unit=Array(D+1).fill(0);hs[0].forEach((x,i)=>unit[i]=x);
  const designated=N(evalP(unit)).toString();
  let r2=0n,g0=0n;
  for(let p of [...A,...B]){let z=N(p.coord);if(z>r2)r2=z}
  const labels=new Map(),inv=new Map(),pA=A.map(()=>new Map()),pB=B.map(()=>new Map());
  const inc=(m,x)=>m.set(x,(m.get(x)||0)+1);
  for(let i=0;i<n;i++)for(let j=0;j<n;j++){
   const a=A[i],b=B[j];const v=[a.coord[0]-b.coord[0],a.coord[1]-b.coord[1]],ln=N(v);ck(ln>0n,"zero");
   let label=ln.toString();g0=gcd(g0,ln);
   const nz=[];for(let r=0;r<=D;r++){let x=a.c[r]-b.c[r];if(x)nz.push([r,x])}
   const ac=Array(D+1).fill(0);for(let r=0;r<nz.length;r++)for(let s=r;s<nz.length;s++){ac[nz[s][0]-nz[r][0]]+=nz[r][1]*nz[s][1]}
   const sig=ac.map((x,j)=>x?j+":"+x:"").filter(x=>x).join(",");
   ck(!labels.has(sig)||labels.get(sig)===label,"ac mismatch");ck(!inv.has(label)||inv.get(label)===sig,"scalar merge");labels.set(sig,label);inv.set(label,sig);
   inc(pA[i],label);inc(pB[j],label);
  }
  let min=n,max=0,extras=0,witnessEdges=0,pinnedMax=0;
  for(let [pts,maps] of [[A,pA],[B,pB]])for(let i=0;i<n;i++){const z=maps[i].get(designated)||0,required=k+1+(h-1)*pts[i].zeros;ck(z>=required,"lost designated fiber");min=Math.min(min,z);max=Math.max(max,z);extras+=z-required;witnessEdges+=required;pinnedMax=Math.max(pinnedMax,...maps[i].values())}
  if(mode==="sidon")ck(labels.size>=Math.ceil(n/2),"sidon lower");
  return {d,k,mode,n,edges:n*n,palette:labels.size,degree:D,designated_min:min,designated_max:max,designated_extra_directed:extras,designated_witness_directed:witnessEdges,max_pinned:pinnedMax,raw_subperiod:r2<(pn**BigInt(D))**2n,spectrum_gcd:g0.toString()};
 }
 const rows=[];for(let [d,k] of [[1,2],[1,3],[1,4],[1,5],[2,2],[2,3],[3,1],[3,2],[4,1],[4,2]])for(let mode of (k===1?["AP"]:["AP","jitter","sidon"]))rows.push(run(d,k,mode));
 return {classification:"RESEARCH_ONLY",rows,total_edges:rows.reduce((s,r)=>s+r.edges,0),directed_designated_witnesses:rows.reduce((s,r)=>s+r.designated_witness_directed,0),all_actual_decoding:true};
};
console.log(JSON.stringify(blockExperiment(),null,2));
