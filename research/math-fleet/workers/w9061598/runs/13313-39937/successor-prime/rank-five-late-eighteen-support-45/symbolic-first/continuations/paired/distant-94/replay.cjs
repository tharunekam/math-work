"use strict";
const fs=require("node:fs"),path=require("node:path"),assert=require("node:assert/strict");
const dir=__dirname,parent=path.resolve(dir,".."),data=JSON.parse(fs.readFileSync(path.join(dir,"plan.json")));
const profileFiles=fs.readdirSync(parent).filter(s=>/^profiles-\d+\.json$/.test(s)).sort();
const profiles=profileFiles.flatMap(s=>JSON.parse(fs.readFileSync(path.join(parent,s))));
const pairs=[];
for(const origin of profiles)for(const o of origin.options) {
 const j=BigInt(o.j),a=BigInt(o.firstK),b=BigInt(o.lastK);
 if(b<=BigInt(data.futureUniformUpper)||b-a>=10000000000n)continue;
 const exceptional=o.kind==="sibling"?(j%4n!==0n||BigInt(o.j2)%4n!==0n):
   (j%4n!==0n||(BigInt(o.d)*(j-1n)-1n)%16n===1n||b>108936872768829n);
 if(exceptional)pairs.push([origin.parent,o.kind,o.j,o.j2||o.d,o.firstK,o.lastK]);
}
assert.deepEqual(pairs,data.selected);
const intervals=pairs.map(x=>x.slice(-2).map(BigInt)).sort((a,b)=>a[0]<b[0]?-1:1),unions=[];
for(const [lo,hi] of intervals){const prev=unions.at(-1);if(prev&&lo<=prev[1]+1n){if(hi>prev[1])prev[1]=hi;}else unions.push([lo,hi]);}
assert.deepEqual(unions.map(a=>a.map(String)),data.unions);
const lib=path.resolve(dir,"../../../../../fast-residual-progression.cjs");
const {progressionProduct}=require(lib);const C=(2n**3328n+1n)/((2n**256n+1n)*13313n*39937n);
const gcd=(a,b)=>{while(b)[a,b]=[b,a%b];return a;};let total=0n;
for(let i=0;i<unions.length;i++) {
 const [lo,hi]=unions[i],n=hi-lo+1n;total+=n;
 assert(lo>BigInt(data.futureUniformUpper));
 const row=JSON.parse(fs.readFileSync(path.join(dir,"range-"+String(i).padStart(2,"0")+".json")));
 assert.deepEqual([row.i,row.lo,row.hi,row.len],[i,String(lo),String(hi),Number(n)]);
 assert.equal(row.blocks*row.block+row.tail,row.len);assert.equal(gcd(BigInt(row.residue),C),1n);
 if(process.argv.includes("--full")||process.argv.includes(String(i))){
  const actual=progressionProduct(C,13313n+39936n*lo,39936n,row.len,row.block);
  for(const k of ["blocks","tail","residue"])assert.equal(row[k],actual[k]);
 }
}
assert.equal(total,30540586111n);console.log(pairs.length,unions.length,String(total));
