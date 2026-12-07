"use strict";
function secondStageECM(N, {first, last, B1, B2, wheel=210}){
  const gcd=(a,b)=>{while(b!==0n)[a,b]=[b,a%b];return a<0n?-a:a};
  const mod=x=>(x%N+N)%N;
  const small=new Uint8Array(B2+1),powers=[],giants=new Map();
  for(let p=2;p<=B2;p++){
    if(small[p])continue;
    for(let k=p*p;k<=B2;k+=p)small[k]=1;
    if(p<=B1){let v=p;while(v*p<=B1)v*=p;powers.push(v)}
    else {let k=Math.round(p/wheel),j=Math.abs(p-k*wheel);if(!k||!j)continue;let a=giants.get(k);if(!a){a=new Set;giants.set(k,a)}a.add(j)}
  }
  const schedules=[...giants].sort((a,b)=>a[0]-b[0]),facts=[];
  function inverse(a){let u=0n,v=1n,r=N,s=mod(a);while(s){const q=r/s;[u,v]=[v,u-q*v];[r,s]=[s,r-q*s]}return [r,mod(u)]}
  for(let sigma=first;sigma<last;sigma++){
    const s=BigInt(sigma),u=mod(s*s-5n),v=4n*s,X=mod(u*u*u),Z=mod(v*v*v);
    const [den,invd]=inverse(16n*X*v);
    if(den!==1n){if(den!==N)facts.push([sigma,0,den.toString()]);continue}
    const A=mod(mod((v-u)**3n)*mod(3n*u+v)*invd);
    const dbl=([x,z])=>{const a=mod((x+z)**2n),b=mod((x-z)**2n),e=mod(a-b);return [mod(a*b),mod(e*mod(b+A*e))]};
    const plus=([x,z],[y,w],[d,t])=>{const a=mod((y-w)*(x+z)),b=mod((y+w)*(x-z));return [mod(t*mod((a+b)**2n)),mod(d*mod((a-b)**2n))]};
    const times=(P,k)=>{if(!k)return [1n,0n];let a=P,b=dbl(P);for(const bit of k.toString(2).slice(1)){if(bit==="1"){a=plus(a,b,P);b=dbl(b)}else{b=plus(a,b,P);a=dbl(a)}}return a};
    let P=[X,Z],success=false;
    for(let i=0;i<powers.length;i++){
      P=times(P,powers[i]);if(i%64!==63&&i+1!==powers.length)continue;
      const d=gcd(P[1],N);if(d!==1n){if(d<N){facts.push([sigma,1,d.toString()]);success=true}break}
    }
    if(success)break;if(gcd(P[1],N)!==1n)continue;
    const step=times(P,wheel),babies=new Map(),previous=[];let prod=1n;
    function flush(){
      const d=gcd(prod,N);if(d>1n){if(d<N){facts.push([sigma,2,d.toString()]);return true}
        for(const z of previous){const f=gcd(z,N);if(f>1n&&f<N){facts.push([sigma,2,f.toString()]);return true}}}
      prod=1n;previous.length=0;return false
    }
    let lastK=-2,G,old;
    for(const [k,js] of schedules){
      if(k===lastK+1&&lastK>=1){const next=lastK===1?dbl(G):plus(G,step,old);old=G;G=next}
      else {G=times(step,k);old=times(step,k-1)}
      lastK=k;
      for(const j of js){if(!babies.has(j))babies.set(j,times(P,j));const B=babies.get(j),d=mod(G[0]*B[1]-B[0]*G[1]);prod=mod(prod*d);previous.push(d);
        if(previous.length===128&&flush()){success=true;break}}
      if(success)break;
    }
    if(success||flush())break;
  }
  for(const [, ,d] of facts)if(N%BigInt(d)!==0n||BigInt(d)<=1n||BigInt(d)>=N)throw Error("invalid divisor");
  return {first,last,B1,B2,wheel,factors:facts};
}
module.exports = {secondStageECM};
