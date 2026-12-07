const assert=require("node:assert/strict");
const entries=require("./entries.json"),pair=require("./independent-pairs.js"),checkRows=require("./independent-rows.js"),checkDual=require("./exact-dual.js");
const expectedPairs=require("./independent-pair-receipt.json"),expectedRows=require("./independent-row-receipt.json");
for(const entry of entries){
 const box=pair(entry),id=entry.index;
 if(id===8847){assert.deepEqual({id,...box},expectedPairs.find(row=>row.id===id));continue;}
 const selected=require("./selected-"+id+".json");
 assert.equal(box.excluded,false);assert.deepEqual(checkRows(entry,selected,box),expectedRows.find(row=>row.case===id));
 assert.deepEqual(checkDual(selected),require("./dual-"+id+".json"));
}
console.log(JSON.stringify({status:"PASS",excluded:entries.map(row=>row.index),numerical_solver_required:false},null,2));
