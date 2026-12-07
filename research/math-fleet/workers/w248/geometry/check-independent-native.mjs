import {execFileSync} from "node:child_process";import assert from "node:assert/strict";import {exactSpectrum} from "./exact-borel-spectrum.mjs";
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

let trials=0,ranks=0;for(let n=3;n<=31;n++){const h=histogram(n);ranks+=h.length-1;for(const m of [4,7,10]){const native=JSON.parse(execFileSync("./spectrum",[n,m].map(String),{encoding:"utf8"}));const js=exactSpectrum(n,m);assert.deepEqual(native,js);assert.deepEqual(js.signed,h);trials++;}}
console.log(JSON.stringify({trials,ranks}));