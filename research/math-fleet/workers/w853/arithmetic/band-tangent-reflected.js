"use strict";
const {makeOracle}=require("./band-permanent");
const SLOPE=2**17, LOG=2**22, TOTAL=SLOPE*LOG;
const caches=new Map();
function workspace(n) {
  if(caches.has(n))return caches.get(n);
  const size=2**n,rank=new Uint8Array(size),index=new Uint8Array(size),reverse=new Uint32Array(size);
  for(let j=0;j<n;j++)index[1<<j]=j;
  for(let s=1;s<size;s++){
    const bit=s&-s,previous=s^bit;
    rank[s]=rank[previous]+1;
    reverse[s]=reverse[previous]|(1<<(n-1-index[bit]));
  }
  const data={size,rank,index,reverse,forward:new Float64Array(size),adjoint:new Float64Array(size)};
  caches.set(n,data);
  return data;
}
// These floating tangents guide discovery. Integer replay authenticates every proposed cut.
function reference(g,natural) {
  const n=g.length,h=Math.floor(n/2);
  const {size,rank,index,reverse,forward,adjoint}=workspace(n),full=size-1;
  const rows=Array.from({length:h+1},(_,i)=>g.map((_,j)=>g[Math.abs(i-j)]));
  const gradient=new Float64Array(n);
  forward[0]=1;
  adjoint.fill(0);
  for(let s=1;s<size;s++) {
    const k=rank[s];if(k>h)continue;
    let value=0;const row=rows[k-1];
    for(let bits=s;bits;bits&=bits-1){const b=bits&-bits;value+=row[index[b]]*forward[s^b];}
    forward[s]=value;
  }
  let p=0;
  for(let s=0;s<size;s++) {
    if(rank[s]!==h)continue;
    if(n%2===0) {
      const other=forward[reverse[full^s]];
      p+=forward[s]*other;
      adjoint[s]=2*other;
    }else{
      let value=0;
      for(let bits=full^s;bits;bits&=bits-1){
        const b=bits&-bits,d=Math.abs(h-index[b]),other=forward[reverse[full^s^b]];
        value+=g[d]*other;gradient[d]+=forward[s]*other;
      }
      p+=forward[s]*value;adjoint[s]=2*value;
    }
  }
  for(let s=full;s;s--) {
    const k=rank[s],v=adjoint[s];if(k>h||!v)continue;
    for(let bits=s;bits;bits&=bits-1) {
      const b=bits&-bits,d=Math.abs(k-1-index[b]),previous=s^b;
      gradient[d]+=v*forward[previous];adjoint[previous]+=v*g[d];
    }
  }
  const w=Array.from(gradient,(v,d)=>v*g[d]/p);
  let intercept=Math.log(p/Number(natural));
  for(let d=1;d<n;d++)intercept-=w[d]*Math.log(g[d]);
  const c=Math.floor((intercept-1e-8)*TOTAL),slope=w.map(x=>Math.floor(x*SLOPE));
  const order=Array.from({length:n-1},(_,i)=>i+1).sort((a,b)=>slope[b]-slope[a]||a-b);
  return {c,slope,order,profile:g.slice()};
}
function makeBank(n,onlyFirst=null){
  const id=Array.from({length:n},(_,i)=>i),p=makeOracle(n).value(id,true);
  const raw=[reference(id,p),reference(id.map(v=>v?1:0),p)];
  for(let j=1;j<=7;j++)raw.push(reference(id.map(d=>d?Math.round(100*d**(j/8)):0),p));
  const first=[];
  for(let d=1;d<n;d++){if(onlyFirst!==null&&d!==onlyFirst)continue;let w=2;first[d]=reference(id.map(i=>!i?0:i===d?1:w++),p);}
  return{n,p:String(p),raw,first,log:id.map(d=>d?Math.floor(Math.log(d)*LOG):0)};
}
module.exports={reference,makeBank};