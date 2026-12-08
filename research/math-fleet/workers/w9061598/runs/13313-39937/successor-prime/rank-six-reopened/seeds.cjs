"use strict";
const fs=require("node:fs"),path=require("node:path"),crypto=require("node:crypto"),assert=require("node:assert/strict");
const s=fs.readFileSync(path.join(__dirname,"../../global/rank-six-singleton-tail.js"),"utf8");
const code=s.slice(s.indexOf("function makeModel"),s.indexOf("function run()"));
assert.equal(code.split("q>=8192").length,2);
const makeModel=Function(code.replace("q>=8192","q>=3967")+";return makeModel")();
const model=makeModel({cutoff:2**45,pathThreshold:1e11,degree:2});
const seeds=model.prefixes([[3967]],3968,2**24-1);
const prior=JSON.parse(fs.readFileSync(path.join(__dirname,"baseline.json"),"utf8"));
const hash=xs=>crypto.createHash("sha256").update(xs.map(r=>r.join(",")).join("\n")+"\n").digest("hex");
assert.deepEqual(seeds.stats,prior.stats);assert.equal(hash(seeds.kept),prior.sha256);
for(const [label,a,b] of [["only7933",true,false],["only8191",false,true],["neither",false,false]]){
 const rows=seeds.kept.filter(r=>r.includes(7933)===a&&r.includes(8191)===b);assert.equal(rows.length,prior[label].count);assert.equal(hash(rows),prior[label].sha256);
}
const h=4194304n*3968n*7934n*8192n-4196191n*3967n*7933n*8191n;assert.ok(h>0n);assert.equal(String(h),prior.bothContradiction.positiveDifference);
module.exports={seeds,makeModel,code};
