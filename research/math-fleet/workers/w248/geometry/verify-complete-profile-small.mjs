import assert from "node:assert/strict";
import {execFileSync} from "node:child_process";
import {fullProfile} from "./full-profile.mjs";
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
let comparisons=0,charts=0;
for(let n=3;n<=40;n++){
 const H=histogram(n),r=fullProfile(n,H,0);const c=JSON.parse(execFileSync("./full",[n,"0"].map(String),{input:H.join(","),encoding:"utf8"}));
 assert.deepEqual(c,JSON.parse(JSON.stringify(r)));for(let j=1;j<=r.initial;j++)assert(r.lower[j]>=r.need[j]&&r.lower[j]<=H[j]);
 comparisons+=r.D;charts+=r.charts.length;
}
console.log(JSON.stringify({moduli:38,comparisons,charts}));
