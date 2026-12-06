"use strict";
const {makeOracle}=require("./band-permanent");
const SLOPE=2**17, LOG=2**22, TOTAL=SLOPE*LOG;
const caches=new Map();
function workspace(n){
  if(caches.has(n))return caches.get(n);
  const lim=2**n,rank=new Uint8Array(lim),idx=new Uint8Array(lim);
  for(let j=0;j<n;j++)idx[1<<j]=j;
  for(let s=1;s<lim;s++)rank[s]=rank[s&(s-1)]+1;
  const obj={lim,rank,idx,F:new Float64Array(lim),G:new Float64Array(lim)};
  caches.set(n,obj);return obj;
}
// These tangent estimates locate candidate pruning witnesses. Only an exact
// BigInt replay can certify them; floating-point comparisons have no verdict.
function reference(g,natural){
  const n=g.length,{lim,rank,idx,F,G}=workspace(n),full=lim-1,counts=new Float64Array(n);
  const A=Array.from({length:n},(_,i)=>g.map((_,j)=>g[Math.abs(i-j)]));
  F[0]=1;
  for(let m=1;m<lim;m++){
    const row=A[rank[m]-1];let v=0;
    for(let x=m;x;x&=x-1){const bit=x&-x;v+=row[idx[bit]]*F[m^bit];}F[m]=v;
  }
  G[full]=1;
  for(let m=full-1;m>=0;m--){
    const i=rank[m],row=A[i];let v=0;
    for(let x=full^m;x;x&=x-1){const bit=x&-x,j=idx[bit],t=row[j]*G[m|bit];
      counts[Math.abs(i-j)]+=F[m]*t;v+=t;
    }
    G[m]=v;
  }
  const p=F[full],w=Array.from(counts,x=>x/p);
  let intercept=Math.log(p/Number(natural));
  for(let d=1;d<n;d++)intercept-=w[d]*Math.log(g[d]);
  const c=Math.floor((intercept-1e-8)*TOTAL),slope=w.map(x=>Math.floor(x*SLOPE));
  const order=Array.from({length:n-1},(_,i)=>i+1).sort((a,b)=>slope[b]-slope[a]||a-b);
  return {c,slope,order,profile:g.slice()};
}
function makeBank(n){
  const id=Array.from({length:n},(_,i)=>i),p=makeOracle(n).value(id,true);
  const raw=[reference(id,p),reference(id.map(v=>v?1:0),p)];
  for(let j=1;j<=7;j++)raw.push(reference(id.map(d=>d?Math.round(100*d**(j/8)):0),p));
  const first=[];
  for(let d=1;d<n;d++){let w=2;first[d]=reference(id.map(i=>!i?0:i===d?1:w++),p);}
  return{n,p:String(p),raw,first,log:id.map(d=>d?Math.floor(Math.log(d)*LOG):0)};
}
module.exports={reference,makeBank};