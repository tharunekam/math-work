import assert from "node:assert/strict";
import {exactSpectrum} from "./exact-borel-spectrum.mjs";
function histogram(n){
 const mod=v=>(v%n+n)%n, id=(a,b,c,d)=>((a*n+b)*n+c)*n+d,seen=new Uint8Array(n**4);
 const root=id(1,0,0,1);seen[root]=1;let front=[root],H=[];
 while(front.length){H.push(front.length);const next=[];
  for(let z of front){const d=z%n;z=(z-d)/n;const c=z%n;z=(z-c)/n;const b=z%n,a=(z-b)/n;
   const v=[id(a,mod(a+b),c,mod(c+d)),id(a,mod(b-a),c,mod(d-c)),id(b,mod(-a),d,mod(-c)),id(mod(-b),a,mod(-d),c)];
   for(const t of v)if(!seen[t]){seen[t]=1;next.push(t);}
  }front=next;
 }return H;
}

let trials=0;
for(let n=3;n<=31;n++){
 const reference=histogram(n);for(const M of [4,7,10]){
  const r=exactSpectrum(n,M);assert.deepEqual(r.signed,reference);trials++;
 }
}
console.log(JSON.stringify({moduli:29,cutoffs:3,trials}));
