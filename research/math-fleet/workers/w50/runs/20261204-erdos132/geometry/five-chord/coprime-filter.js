'use strict';
const {prim,gcd,quo,without,C,mul}=require('./projection.js');
const mod=1009,inv=Array(mod).fill(0);inv[1]=1;for(let j=2;j<mod;j++)inv[j]=(mod-Math.floor(mod/j)*inv[mod%j]%mod)%mod;
const cache=new WeakMap();
function reduce(a){if(cache.has(a))return cache.get(a);const b=a.map(x=>Number((x%1009n+1009n)%1009n));while(b.length&&b.at(-1)===0)b.pop();cache.set(a,b);return b}
function coprime(f,g){
 let a=reduce(f),b=reduce(g);
 if(a.length!==f.length||b.length!==g.length)return false;
 while(b.length>1){let v=a.slice(),k=v.length-b.length,I=inv[b.at(-1)];
  while(k>=0){const n=v.at(-1)*I%mod;for(let j=0;j<b.length;j++)v[k+j]=(v[k+j]-n*b[j])%mod;
   while(v.length&&v.at(-1)===0)v.pop();k=v.length-b.length;}
  a=b;b=v.map(x=>(x+mod)%mod);
 }
 return b.length===1||a.length===1;
}
function fg(f,g){if(f.length&&g.length&&coprime(f,g))return C(1);return gcd(f,g)}
function drop(p,forbid){
 p=prim(p);if(!p.length)return p;
 for(const v of forbid){if(p.length<2)break;if(!coprime(p,v))p=without(p,v)}
 return p;
}
function restrict(F,alts){
 if(alts.some(v=>!v.length))return F;
 if(F.length<2){
   if(F.length)return F;
   return alts.reduce((p,q)=>prim(mul(p,quo(q,fg(p,q)))),C(1));
 }
 let remain=F;
 for(const v of alts){if(remain.length<2)break;if(!coprime(remain,v))remain=without(remain,v)}
 return quo(F,remain);
}
module.exports={coprime,fg,drop,restrict};
