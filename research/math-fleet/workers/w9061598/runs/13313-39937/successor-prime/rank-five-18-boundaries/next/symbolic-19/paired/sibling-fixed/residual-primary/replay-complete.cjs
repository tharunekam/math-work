"use strict";
const fs=require("node:fs"),path=require("node:path"),assert=require("node:assert/strict");
const dir=__dirname,get=f=>JSON.parse(fs.readFileSync(path.join(dir,f))),plan=get("intervals.json");
const source=get("../../intervals.json").filter(x=>x.kind==="sibling"&&Number(x.m)===26626);
assert.equal(source.length,22);
const original=source.map(z=>[Number(z.lo),Number(z.hi)]).sort((a,b)=>a[0]-b[0]),unions=[];
for(const a of original){const b=unions.at(-1);if(b&&a[0]<=b[1]+1)b[1]=Math.max(b[1],a[1]);else unions.push([...a]);}
assert.deepEqual(unions,plan.originalUnions);
const prior=path.resolve(dir,"../../../../../../rank-six-reopened/sixteen/symbolic-lower/exact-26626");
const native=["benchmark-26626.jsonl",...Array.from({length:16},(_,i)=>"single-26626-shard-"+i+".jsonl")]
 .flatMap(f=>fs.readFileSync(path.join(prior,f),"utf8").trim().split(/\r?\n/).map(s=>JSON.parse(s))).sort((a,b)=>a.firstK-b.firstK);
let cur=112770423362,candidates=0;
for(const r of native){assert.equal(r.firstK,cur);assert.equal(r.parameters,r.lastK-r.firstK+1);assert.deepEqual(r.congruenceHits,[]);assert.deepEqual(r.divisors,[]);cur=r.lastK+1;candidates+=r.candidates;}
assert.equal(cur,555135766952);assert.equal(candidates,60064551729);assert.equal(native.length,170);
const C=(2n**3328n+1n)/((2n**256n+1n)*13313n*39937n),out=[[112770423362,cur-1]];
let count=0;
for(let i=10;i<=23;i++){
 const f="part-"+String(i).padStart(2,"0")+".json",z=get(f);
 assert.equal(z.first,plan.fresh[i].first);assert.equal(z.last,plan.fresh[i].last);
 assert.equal(z.count,z.last-z.first+1);assert.equal(z.gcd,"1");assert.equal(z.blocks*z.block+z.tail,z.count);
 let a=C,b=BigInt(z.residue);while(b)[a,b]=[b,a%b];assert.equal(a,1n);
 if(process.argv.includes("--full"))assert.deepEqual(require("./root-product.cjs").check(i,z.block),z);
 out.push([z.first,z.last]);count+=z.count;
}
out.sort((a,b)=>a[0]-b[0]);assert.equal(count,22975790871);
for(const [a,b] of unions){let k=a;for(const [l,h] of out)if(l<=k&&k<=h)k=h+1;assert.ok(k>b);}
assert.equal(unions.reduce((s,[a,b])=>s+b-a+1,0),45912083500);
console.log("All 22 exceptional sibling intervals excluded, with 22975790871 new unconditional progression values.");
