import assert from "node:assert/strict";
import {sixth} from "./borel-chart-kernel.mjs";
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
let count=0;
for(let n=3;n<=31;n++){
 const H=histogram(n);let pure=0;
 for(let depth=1;depth<H.length;depth++){
  const result=sixth(n,depth+6,H[depth]+1,undefined,true);
  assert.equal(result.sum,H[depth]);pure+=result.pure;count++;
 }
 assert.equal(pure,2*n-1);
}
console.log(JSON.stringify({all_signed_nonzero_ranks:count,moduli:29}));
