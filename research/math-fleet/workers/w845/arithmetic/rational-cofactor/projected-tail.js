"use strict";
function system(N) {
  const part=Array(N+1).fill(0);part[0]=1;
  for(let k=1;k<=9;k++)for(let n=k;n<=N;n++)part[n]=(part[n]+part[n-k])%4;
  const all=(1n<<BigInt(N+1))-1n;
  function pack(f){let b=0n;for(let n=0;n<=N;n++)if(f(n))b|=1n<<BigInt(n);return b;}
  const odd=pack(n=>part[n]&1), even=all^odd, desired=pack(n=>part[n]===2);
  const products=Array.from({length:10},(_,k)=>(odd^(odd<<BigInt(k)))&all);
  return {N,all,even,desired,products};
}
function columns(data,kind,maxBase,burn=0) {
  const {N,all,even,products}=data, out=[];
  for(let k=1;k<=9;k++) {
    const q=products[k];
    for(let b=2;b<=maxBase;b++) {
      if(kind==="period"){
        const oddPart=x=>{while(x%2===0)x/=2;return x;};
        if(315%(oddPart(k)*oddPart(b))!==0)continue;
        let u=q;
        for(let step=k*b;step<=N;step*=2)u=(u^(u<<BigInt(step)))&all;
        // Before the first unrestricted tail index, keep the positive
        // constant fixed and allow the other raw signs to vary freely.
        const r0=burn||kind==='period'?0:1;
        for(let r=r0;r<b;r++){
          let start=r;
          while(start<burn)start+=b;
          if(k*start<=N)out.push({k,b,r,v:(u<<BigInt(k*start))&even});
        }
      }else if(kind==="digits"){
        const u=Array(b).fill(0n),M=Math.floor(N/k);
        for(let j=1;j<=M;j++){
          const t=q<<BigInt(k*j);
          for(let v=j;v>0;v=Math.floor(v/b)){
            const d=v%b;if(d)u[d]^=t;
          }
        }
        for(let r=1;r<b;r++)out.push({k,b,r,v:u[r]&even});
      }else throw Error("unknown family");
    }
    for(let j=1;j<burn&&j*k<=N;j++)out.push({k,b:0,r:j,v:(q<<BigInt(k*j))&even});
  }
  return out;
}
function fit(N,kind,maxBase,burn=0) {
  const sys=system(N),C=columns(sys,kind,maxBase,burn),basis=new Map();
  if(kind==="period"){
    const p=sys.all^sys.even;
    for(let j=0;j<45;j++)C.push({k:0,b:0,r:j,v:(p<<BigInt(j))&sys.even});
  }
  for(const col of C){
    let v=col.v;
    while(v){const bit=v&-v,g=basis.get(bit);if(!g){basis.set(bit,v);break;}v^=g;}
  }
  let y=sys.desired;
  while(y && basis.has(y&-y))y^=basis.get(y&-y);
  const first=y?(y&-y).toString(2).length-1:null;
  return {N,kind,maxBase,burn,columns:C.length,projectedRank:basis.size,firstContradiction:first};
}
module.exports={system,columns,fit};