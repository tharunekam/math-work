"use strict";
const fs=require("node:fs"),path=require("node:path"),assert=require("node:assert/strict");
const {rootFilter,exactFloorRoot,checkRootProduct}=require("../rank-five-18-spare/rank-five-roots.cjs");
const read=f=>JSON.parse(fs.readFileSync(path.join(__dirname,f),"utf8"));
const C=(2n**3328n+1n)/((2n**256n+1n)*13313n*39937n),filter=rootFilter(C,63);
const roots=read("root-results.json"),plan=read("plan.json");
assert.deepEqual(roots.rows.map(r=>r.tip),plan.roots);
for(const row of roots.rows) {
 assert.deepEqual(checkRootProduct(row.tip,C,filter,exactFloorRoot),row);
 assert.deepEqual(row.hits,[]);assert.equal(row.possibleRoots,row.masked+row.exact);
}
console.log(roots.totals);
