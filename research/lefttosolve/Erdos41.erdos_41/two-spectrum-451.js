"use strict";
const fs=require("node:fs"), path=require("node:path");
const data=JSON.parse(fs.readFileSync(path.join(__dirname,"two-spectrum-451.json"),"utf8"));
const N=data.bound;
if(N!==451)throw Error("wrong bound");
function fail(){throw Error("invalid arithmetic certificate")}
function dyadic(n){let s=1;while(n%2===0){n/=2;s=-s}return s*n}
function labels(a,b,c,d,t){
  return [a,b,a+b].flatMap(x=>[c,d,c+d].map(y=>t*x*y));
}
const inputs=data.grids.map(([t,a,b,c,d])=>{
  if(![t,a,b,c,d].every(v=>Number.isSafeInteger(v)&&v>0))fail();
  const p=labels(a,b,c,d,t);
  if(Math.max(...p)>N)fail();
  let lits=[...new Set(p.map(dyadic))].sort((u,v)=>Math.abs(u)-Math.abs(v));
  if(lits.some(v=>lits.includes(-v)))fail();
  if(lits[0]<0)lits=lits.map(v=>-v);
  return lits;
});
const clauses=[];
for(const [i,sgn] of data.leaves){if(!inputs[i]||![0,1].includes(sgn))fail();clauses.push(new Set(inputs[i].map(v=>sgn?-v:v)))}
let resolutions=0;
for(const [start,...seq] of data.steps){
  if(!clauses[start]||seq.length%2)fail();const curr=new Set(clauses[start]);
  for(let j=0;j<seq.length;j+=2){
    const [ref,p]=[seq[j],seq[j+1]];
    if(!curr.has(p)||!clauses[ref]||!clauses[ref].has(-p))fail();
    curr.delete(p);for(const v of clauses[ref])if(v!==-p)curr.add(v);
    if([...curr].some(v=>curr.has(-v)))fail();
    ++resolutions;
  }
  clauses.push(curr);
}
if(clauses[clauses.length-1].size!==0)fail();
const probed=data.coloring450;
if(typeof probed!=="string"||!/^[01]{450}$/.test(probed))fail();
for(let i=1;2*i<=450;++i)if(probed[i-1]===probed[2*i-1])fail();
let patterns=0;
for(let a=1;4*a<=450;a++)for(let b=a;2*(a+b)<=450;b++)
  for(let c=1;2*c*(a+b)<=450;c++)for(let d=c;(c+d)*(a+b)<=450;d++){
    const bits=labels(a,b,c,d,1).map(v=>probed[v-1]);
    if(bits.every(v=>v===bits[0]))fail();
    ++patterns;
  }
console.log(JSON.stringify({upper:N,lower:probed.length,grids:inputs.length,leaves:data.leaves.length,
 derived:data.steps.length,resolutions,lowerGrids:patterns}));
