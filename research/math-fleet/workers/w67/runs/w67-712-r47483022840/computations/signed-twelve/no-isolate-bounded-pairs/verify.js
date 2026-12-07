"use strict";
const {enumerateDegreePlacements129,options129}=require("./degrees.js");
const {balanced129Signatures}=require("./balanced.js");
const {incomingTest}=require("./incoming.js");
const {auditFixedSignature}=require("./independent.js");
const {checkPairIdentities}=require("./control.js");
const assert=require("node:assert/strict");
const expected=require("./receipt.json");
const independent=process.argv.includes("--independent"), checked=checkPairIdentities();
assert.deepEqual(checked,expected.controls);
const placements=enumerateDegreePlacements129().filter(p=>p.counts[6]===0);
assert.equal(placements.length,expected.rawDegreePlacements);
let signatures=0,nodes=0,early=0,branches=0;
for(const p of placements){const list=balanced129Signatures(p,options129).solutions;
 for(const s of list){signatures++;
   if(independent){const r=auditFixedSignature(s);assert.equal(r.possible,false);nodes+=r.nodes;}
   else {const x=incomingTest(s,null,false);if(!x.remains){early++;continue;}
     const r=incomingTest(s,null,true);assert.equal(r.remains,false);branches+=r.branches;
   }
 }
}
assert.equal(signatures,expected.filtered.assignments);
if(independent)assert.equal(nodes,expected.independentNodes);
else {assert.equal(early,expected.initialFailed);assert.equal(branches,expected.dfsBranches);}
console.log(JSON.stringify({checked,signatures,independent,early,branches,nodes,survivors:0}));
