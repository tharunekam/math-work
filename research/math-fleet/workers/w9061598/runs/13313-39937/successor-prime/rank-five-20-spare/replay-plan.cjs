"use strict";
const crypto=require("node:crypto"),fs=require("node:fs"),path=require("node:path"),assert=require("node:assert/strict");
const {extended,seed}=require("../replay-rank-five-2p50.cjs");
const {geometry}=require("../rank-five-18-spare/geometry.cjs");
const {subsetCheck}=require("../rank-five-shorter/compatible-subsets/subset-obstructions.cjs");
const {sources,group,certified}=require("../rank-five-shorter/compatible-subsets/replay.cjs");
const read=f=>JSON.parse(fs.readFileSync(path.join(__dirname,f),"utf8"));
const extra=read("../rank-five-shorter/symbolic/early/new-tip-root.json");
assert.deepEqual(extra.hits,[]);
const newPool=read("../rank-five-21-regular/complete.json").pool;
const roots=[...certified,extra.tip], plan=read("plan.json"), all=[], starts=[0,10,20,30,40,50,60,70,80,90,100,110,120,127,134,141,148,155,162,169];
const seen=new Map(), totals={},fresh=new Set();let caps=0,lo=0,subsets=0,cleared=0;
for(let k=1;k<starts.length;k++) {
 const rows=[];
 for(let i=starts[k-1];i<starts[k];i++)rows.push(...extended.boundedExtension(seed.kept.slice(i,i+1),21,2**50-1).survivors.filter(r=>r.length===20));
 const g=geometry(rows,newPool,s=>crypto.createHash("sha256").update(s).digest("hex")), v=subsetCheck(rows,sources,roots,group);
 assert.equal(g.wordCollisions.length,0);for(const x of g.unusedByCertifiedPool)fresh.add(x);
 for(const [a,b] of Object.entries(v.counter))totals[a]=(totals[a]||0)+b;
 for(const x of v.products){const item=seen.get(x.product)||{product:x.product,primeFactors:x.primeFactors,occurrences:0};item.occurrences+=x.occurrences;seen.set(x.product,item);}
 caps=Math.max(caps,g.conditionalDyadicCap);lo+=g.lowWordMatches;subsets+=g.subsetTests;cleared+=v.clear.length;
}
assert.deepEqual(totals,plan.components);assert.equal(caps,plan.maxCap);assert.equal(subsets,plan.subsets);assert.equal(lo,plan.lowMatches);assert.deepEqual([...fresh],plan.fresh);assert.equal(cleared,plan.partialRows);
assert.deepEqual([...seen.values()].sort((a,b)=>BigInt(a.product)<BigInt(b.product)?-1:1),plan.cases);
const union=[...plan.roots,...plan.characters.flatMap(q=>q.products)];assert.equal(union.length,seen.size);assert.equal(new Set(union).size,seen.size);
for(const q of plan.characters){assert.equal(BigInt(q.d)%4n,3n);for(const x of q.products)assert.ok(seen.get(x).primeFactors.includes(q.d)&&seen.get(x).primeFactors.every(t=>q.tips.includes(t)));}
if(process.argv.includes("--inputs"))for(const q of plan.characters)console.log([q.d,q.tips.length,...q.tips].join(" "));
