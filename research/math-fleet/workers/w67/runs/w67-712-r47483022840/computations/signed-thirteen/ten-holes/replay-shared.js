"use strict";
const {readFileSync}=require("node:fs"),path=require("node:path"),assert=require("node:assert/strict");
const {sharedSignature}=require("./shared-signatures"),{regularPairParents,fastRegularPairParents}=require("./shared-lifts");
const read=f=>JSON.parse(readFileSync(path.join(__dirname,f),"utf8"));
const aggregate=[0,0],part=[[],[]],total={parents:0,directions:0,atMost26:0,one:0,two:0};
const fn=process.argv.includes("--reference")?regularPairParents:fastRegularPairParents;
for(const p of read("shared-parents/e100-h7.json").parts){
 const parents=read("shared-parents/e100-"+String(p.offset).padStart(4,"0")+".json"),d=sharedSignature(parents);
 assert.equal(d.st.directions,p.rows);for(const k of Object.keys(total))total[k]+=d.st[k];
 for(const [c,arr]of [[1,d.one],[2,d.two]])for(const a of arr){
   const r=fn(a,c,7);assert.equal(r.lifted.length,0);aggregate[c-1]++;part[c-1].push(Object.values(r.stats));
 }
}
assert.deepEqual(total,read("shared-signature-receipt.json").sum);
for(let c=1;c<=2;c++)assert.deepEqual(part[c-1],read("shared-lift-c"+c+".json").per);
console.log(JSON.stringify({total,checkedMarkedRoots:aggregate}));
