"use strict";
function pow(a,e,m){let z=1;while(e){if(e%2)z=z*a%m;a=a*a%m;e=Math.floor(e/2);}return z;}
function prime(p){if(p<2)return false;for(let j=2;j*j<=p;j++)if(p%j===0)return false;return true;}
function extend(packet,p,bound){
 const M=BigInt(packet.modulus),allowed=new Uint8Array(p).fill(1),probes=[];
 for(let q=2*p+1;q<=bound;q+=2*p){
   if(!prime(q))continue;
   const g=pow(2,Number(M%BigInt(q-1)),q);if(g===1||pow(g,p,q)!==1)continue;
   let v=1,change=false;for(let i=1;i<p;i++){
     v=v*g%q;if(allowed[i]&&pow((3*v+1)%q,(q-1)/2,q)!==1){allowed[i]=0;change=true;}
   }
   if(change)probes.push(q);
   if(allowed.indexOf(1,1)<0){
     const step={before:String(M),period:p,gain:p,primes:probes,allowed:[0]};
     return {...packet,modulus:String(M*BigInt(p)),steps:[...packet.steps,step]};
   }
 }
 return null;
}
module.exports={extend};
