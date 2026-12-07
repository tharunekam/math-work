const fs=require("node:fs"),zlib=require("node:zlib"),assert=require("node:assert/strict");
const parse=require("./perfect-input.js");
const text=zlib.gunzipSync(fs.readFileSync(__dirname+"/parents.txt.gz")).toString("utf8");
const {parents,records}=parse(text,fs.readFileSync(__dirname+"/orientations.tsv","utf8"));
const primary=require("./perfect-primary.js"),independent=require("./perfect-independent.js");
const saved1=require("./perfect-primary.json"),saved2=require("./perfect-independent.json");
for(let i=0;i<records.length;i++){
 const r=records[i],a=primary(r,parents[r.index]),b=independent(r,parents[r.index]);
 assert.deepEqual([a.stats.forkCompatible,a.stats.degreeCompatible,a.stats.k4Free],saved1.per[i]);
 assert.deepEqual([b.ioChoices,b.forkCompatible,b.degreeCompatible,b.tetrahedronRejected],saved2.per[i]);
 assert.equal(a.children.length,0);assert.equal(b.degreeCompatible,b.tetrahedronRejected);
}
const sig=require("./signatures.js")();assert.deepEqual(sig,require("./signatures.json"));
const dp=require("./independent-arithmetic.js")();assert.deepEqual(dp,require("./independent-arithmetic.json"));
console.log(JSON.stringify({status:"PASS",orientations:records.length,degree_candidates:saved2.total.degreeCompatible,all_histograms_excluded:dp.all_excluded},null,2));
