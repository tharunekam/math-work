"use strict";
function divisors(n){const a=[];for(let d=1;d*d<=n;d++)if(n%d===0){a.push(d);if(d*d<n)a.push(n/d);}return a.sort((a,b)=>a-b);}
function mobius(n){let e=0;for(let p=2;p*p<=n;p++)if(n%p===0){e++;n/=p;if(n%p===0)return 0;}if(n>1)e++;return e%2?-1:1;}
function totient(n){return divisors(n).reduce((v,d)=>v+mobius(d)*n/d,0);}
function spectrum(){
 const T=10080,p=Array(T).fill(0);p[0]=1;
 for(let k=1;k<=9;k++)for(let n=k;n<T;n++)p[n]^=p[n-k];
 const ds=divisors(T),squares=new Map();
 for(let d of ds){const counts=Array(d).fill(0);for(let n=0;n<T;n++)counts[n%d]+=p[n];squares.set(d,counts.reduce((a,v)=>a+BigInt(v)*BigInt(v),0n));}
 const orders=ds.map(q=>{
  const E=divisors(q).reduce((a,d)=>a+BigInt(d*mobius(q/d))*squares.get(d),0n);
  if(E<0n)throw Error("negative spectral energy");
  return {order:q,multiplicity:totient(q),energy:String(E),present:E>0n};
 });
 const support=orders.reduce((a,q)=>a+(q.present?q.multiplicity:0),0);
 let needed=0;while(needed*(needed+1)/2<support)needed++;
 const ones=p.reduce((a,b)=>a+b,0);
 if(orders.reduce((a,v)=>a+BigInt(v.energy),0n)!==BigInt(T*ones))throw Error("Parseval");
 return {T,ones,support,needed,orders};
}
module.exports={spectrum,divisors,totient,mobius};