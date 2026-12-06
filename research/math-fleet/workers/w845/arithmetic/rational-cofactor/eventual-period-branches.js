"use strict";
function allowedPeriods(k,D) {
  const odd=n=>{while(n%2===0)n/=2;return n;};
  const a=Array.from({length:D},(_,i)=>i+1).filter(d=>315%(odd(k)*odd(d))===0);
  return a.filter(d=>!a.some(e=>e>d&&e%d===0));
}
function insert(B,v){
  while(v){const bit=v&-v,t=B.get(bit);if(!t){B.set(bit,v);return;}v^=t;}
}
function solve(D,N,emit=true){
  const u=new Uint8Array(N+1);u[0]=1;
  for(let k=1;k<=9;k++)for(let n=k;n<=N;n++)u[n]=(u[n]+u[n-k])%4;
  let p=0n,target=0n;
  for(let n=0;n<=N;n++){const b=1n<<BigInt(n);if(u[n]&1)p|=b;else if(u[n]===2)target|=b;}
  const all=(1n<<BigInt(N+1))-1n,mask=all^p,base=new Map(),opts=Array.from({length:9},(_,j)=>allowedPeriods(j+1,D));
  for(let j=0;j<45;j++)insert(base,(p<<BigInt(j))&mask);
  function include(B,k,d){
    let q=(p^(p<<BigInt(k)))&all;
    for(let step=k*d;step<=N;step*=2)q=(q^(q<<BigInt(step)))&all;
    for(let r=0;r<d;r++)insert(B,(q<<BigInt(k*r))&mask);
  }
  for(let k=2;k<=9;k++)for(const d of opts[k-1])include(base,k,d);
  const answers=[];
  for(const d of opts[0]){
    const B=new Map(base);include(B,1,d);
    let z=target;while(z&&B.has(z&-z))z^=B.get(z&-z);
    const first=z?(z&-z).toString(2).length-1:null;
    const a={period1:d,rank:B.size,first};
    if(emit&&z){
      let h=z&-z;
      const steps=[];for(let t=1;t<=first;t*=2)steps.push(BigInt(t));
      for(let n=first-1;n>=0;n--){
        const bit=1n<<BigInt(n),col=B.get(bit);
        if(col){let v=col&h;for(const s of steps)v^=v>>s;if(v&1n)h|=bit;}
      }
      a.degrees=[];while(h){let b=h&-h;a.degrees.push(b.toString(2).length-1);h^=b;}
    }
    answers.push(a);
  }
  return {D,N,otherRank:base.size,options:opts,excluded:answers.every(a=>a.first!==null),answers};
}
module.exports={allowedPeriods,solve};