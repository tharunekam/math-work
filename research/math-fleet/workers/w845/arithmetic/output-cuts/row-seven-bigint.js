"use strict";
// Direct integer series division, then the logarithmic derivative, with
// no modular arithmetic. Input pairs are the distinct projections of
// the complete 142 packet to the six required seventh-row sites.
function derivativeOfQuotient(c,w,N){
  const f=[1n,...Array.from(w,x=>x==="+"?1n:-1n)],q=[1n],g=[0n];
  for(let n=1;n<=N;++n){
    let v=BigInt(c[n]);for(let i=1;i<=n;++i)v-=f[i]*q[n-i];q.push(v);
    let z=BigInt(n)*v;for(let i=1;i<n;++i)z-=q[i]*g[n-i];g.push(z);
  }
  return g;
}
function possibleFinal(){
  const a=[1n],u=[0n],counts=new Map();
  const required=new Set([1,7,11,13,17]);let visits=0;
  function dfs(n){
    ++visits;let drift=0n;
    for(let i=1;i<n;++i)drift-=a[i]*u[n-i];
    for(const t of [-1n,1n]){
      a[n]=t;u[n]=drift+BigInt(n)*t;
      if(required.has(n)&&u[n]!==1n)continue;
      if(n<19)dfs(n+1);
      else {const id=String(u[n]);counts.set(id,1+(counts.get(id)||0));}
    }
  }
  dfs(1);return {visits,frequencies:[...counts].sort((a,b)=>Number(a[0])-Number(b[0]))};
}
function verify(packet,rows){
  const suffix=new Map(packet.suffixes.map(x=>[x.id,x.c132to142]));
  const distinct=new Map();let pairs=0;
  for(const group of packet.groups)for(const code of group.words){
    const tail=(code%2048).toString(2).padStart(11,"0").replaceAll("0","+").replaceAll("1","-");
    const word=(rows[Math.floor(code/2048)]+tail).slice(0,133);
    for(const id of group.ids){
      ++pairs;const c=packet.base_output.concat(suffix.get(id)).slice(0,134);
      distinct.set(word+"/"+c.slice(132).join(","),{word,c});
    }
  }
  const required=new Set();
  for(const {word,c} of distinct.values()){
    const g=derivativeOfQuotient(c,word,133);
    required.add([7,49,77,91,119,133].map(n=>String(g[n])).join(","));
  }
  return {pairs,distinct:distinct.size,required:[...required],raw7:possibleFinal()};
}
module.exports={derivativeOfQuotient,possibleFinal,verify};
