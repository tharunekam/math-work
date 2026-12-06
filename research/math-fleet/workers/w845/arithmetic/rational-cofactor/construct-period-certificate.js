"use strict";
const {system,columns}=require("./projected-tail");
function certificate(D,N){
  const sys=system(N),col=columns(sys,"period",D,0);
  const p=sys.all^sys.even;for(let j=0;j<45;j++)col.push({v:(p<<BigInt(j))&sys.even});
  const pos=new Map(),rows=Array(N+1).fill(0n);
  for(let n=0;n<=N;n++)pos.set(1n<<BigInt(n),n);
  col.forEach((x,i)=>{let v=x.v,bit=1n<<BigInt(i);
    while(v){const w=v&-v;rows[pos.get(w)]|=bit;v^=w;}
  });
  const piv=new Map();
  for(let n=0;n<=N;n++){
    const bit=1n<<BigInt(n);if(!(bit&sys.even))continue;
    let r=rows[n],hist=bit;
    while(r){const l=r&-r,w=piv.get(l);if(!w){piv.set(l,[r,hist]);break;}r^=w[0];hist^=w[1];}
    if(!r){let v=hist&sys.desired,t=0;while(v){v^=v&-v;t^=1;}if(t){
      const degrees=[];while(hist){const l=hist&-hist;degrees.push(pos.get(l));hist^=l;}
      return {D,first:n,columns:col.length,degrees};
    }}
  }
  return null;
}
module.exports={certificate};