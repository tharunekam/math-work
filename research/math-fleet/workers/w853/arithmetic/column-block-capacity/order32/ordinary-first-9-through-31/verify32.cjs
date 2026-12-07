"use strict";
const assert=require("node:assert/strict");
const fs=require("node:fs");
const crypto=require("node:crypto");
const path=require("node:path");
const read=name=>fs.readFileSync(path.join(__dirname,name),"utf8");
const json=name=>JSON.parse(read(name));
const inputs=json("stock-inputs.json"), digests=json("digests.json");
for(const [name,value] of Object.entries(inputs)){
 const bytes=Buffer.from(value), hash=crypto.createHash("sha1").update("blob "+bytes.length+"\0").update(bytes).digest("hex");
 assert.equal(hash,digests[name],name);
}
const load=require("./loader"), stock=load({...inputs,"energy-dual-check.js":read("energy-dual-check.js")});
const {countEnergies}=require("./energy-histogram"), {inversionHistogram,brute}=require("./inverse-histogram");
const {energyOracle}=require("./energy-score");
const h=json("histogram.json");
assert.equal(stock.energy.find(r=>r.n===32).finalThreshold,186);
for(let n=2;n<=9;n++){
 const N=n-1, cap=(N**3-N)/3, exact=brute(n,cap);
 assert.deepEqual(countEnergies(n,cap).counts,exact);
 assert.deepEqual(inversionHistogram(n,cap),exact);
}
const forward=countEnergies(32,184);
assert.deepEqual(forward.counts,h.counts);assert.equal(forward.total,h.total);
assert.deepEqual(inversionHistogram(32,184),h.counts);
assert.equal(countEnergies(32,0).total,"1");
assert.equal(countEnergies(32,184,[[31]]).total,"0");
const boundary=Array(93).fill("0");boundary[91]="1";boundary[92]="28";
assert.deepEqual(countEnergies(32,184,[[14]]).counts,boundary);
const P=stock.get("./natural-normalized-21-169.json").rows.find(x=>x.order===32).permanent;
const expected=new Set(), ascending=Array.from({length:31},(_,i)=>i+1).filter(d=>d!==14);
expected.add([14,...ascending].join(","));
for(let i=0;i+1<ascending.length;i++){
 if(ascending[i+1]-ascending[i]!==1)continue;
 const word=ascending.slice();[word[i],word[i+1]]=[word[i+1],word[i]];expected.add([14,...word].join(","));
}
assert.equal(expected.size,29);
const tangent=stock.get("./four-block-certificate").tangent;
let lowest;
for(const w of json("boundary14.json").strict){
 assert(expected.delete(w.prefix.join(",")),"duplicate or unlisted boundary word");
 const f=Array(32).fill(0);w.prefix.forEach((d,i)=>f[d]=i+1);
 const z=tangent(f,w.weights,w.groups,P);
 assert.equal(z.status,"bound");const [a,b]=z.base;assert(a>b);
 assert.equal(String(a*1000000000000n/b-1000000000000n),w.excessTrillionths);
 const surplus=BigInt(w.excessTrillionths);if(lowest===undefined||lowest>surplus)lowest=surplus;
}
assert.equal(expected.size,0);assert.equal(lowest,1115257049938n);
const certificate=json("plane14.json").records[0];
const m=stock.get("./energy-dual-check").prices(certificate.profile,certificate.weights);
const oracle=energyOracle(32,184,m.cost.map(row=>row.map(Number)),Number(m.base));
assert.deepEqual(certificate.prefix,[14]);assert.equal(oracle.lower([14]),certificate.score);assert(certificate.score>0);
const bank=require("./all-first-minors"), direct=stock.get("./sparse-inner-minors");
for(const name of ["swap12.json","swap23.json"]){
 const w=json(name), z=bank.allFirstMinors(32,w.inner);assert.deepEqual(z,w);
 const indices=process.argv.includes("--all-minors")?w.first.map((_,i)=>i):[0,15,47,113,194,255];
 assert.equal(String(direct.minor(32,w.inner)),w.permanent);
 for(const i of indices){const x=w.first[i];assert.equal(String(direct.minor(32,w.inner,x.row,x.column)),x.value);}
}
console.log(JSON.stringify({n:32,threshold:186,coefficients:h.counts.length,lowProfiles:h.total,boundaryWords:29,weakestExcessTrillionths:String(lowest),singlePlaneScore:certificate.score,strictFirstDistances:[14,31],allMinorsPerBank:process.argv.includes("--all-minors")?256:6}));
