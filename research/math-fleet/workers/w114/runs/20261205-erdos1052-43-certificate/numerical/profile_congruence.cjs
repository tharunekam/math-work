"use strict";
const fs = require("node:fs");
const {DegreeReader}=require("./47-degree-replay.cjs");
const args=process.argv.slice(2);
const reader=new DegreeReader(fs.readFileSync(args[0],"utf8"),JSON.parse(fs.readFileSync(args[1],"utf8")));
const stack=[[{level:45,b:47,c:1,D:"268435456",X:[13,19,31,43,47]},null]];
const moduli=[8,16,32,64,128,256];
const result={total:0,zero:0,checked:0,tree:0,leaves:0,skips:{},skiptrees:{},letters:{},modChecks:{}};
for(const m of moduli){result.skips[m]=result.skiptrees[m]=result.letters[m]=result.modChecks[m]=0;}
function nodes(xs,i,p,hi,cs){
  cs[0]++;
  if(i===xs.length){cs[1]++;return;}
  nodes(xs,i+1,p,hi,cs);
  const q=xs[i]*p;
  if(6n*q-1n<=hi)nodes(xs,i+1,q,hi,cs);
}
function eligible(xs,m){
  const h=m/2,target=(m%3===1?2*m+1:m+1)/3;
  const classes=xs.map(x=>Number(x%BigInt(m))).filter(x=>x!==1&&x!==m-1);
  let found=new Set([1]);let ops=0;
  for(const x of classes){
    const prior=[...found];for(const t of prior){const u=t*x%m;found.add(u>h?m-u:u);ops++;}
  }
  return [found.has(Math.min(target,m-target)),classes.length,ops];
}
while(stack.length){
  const [s,parent]=stack.pop(),w=reader.step(s,parent);result.total++;
  if(w.terminal)continue;
  for(let i=w.children.length-1;i>=0;i--)stack.push([w.children[i],w.z]);
  if(s.c!==0)continue;
  result.zero++;
  const z=BigInt(w.z),H=BigInt(w.H),hi=z-1n>H?z-1n:H;
  if(hi<2097152n) continue;
  result.checked++;const xs=s.X.map(BigInt),cs=[0,0];nodes(xs,0,1n,hi,cs);result.tree+=cs[0];result.leaves+=cs[1];
  for(const m of moduli){const [present,letters,ops]=eligible(xs,m);result.letters[m]+=letters;result.modChecks[m]+=ops;if(!present){result.skips[m]++;result.skiptrees[m]+=cs[0];}}
}
console.log(JSON.stringify(result));
