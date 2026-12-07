const assert=require("node:assert/strict"),entry=require("./entry.json"),packet=require("./selected.json");
const box=require("./independent-pairs.js")(entry);assert.equal(box.excluded,false);
assert.deepEqual(require("./independent-rows.js")(entry,packet,box),require("./coefficient-receipt.json"));
assert.deepEqual(require("./exact-dual.js")(packet),require("./exact-receipt.json"));
console.log(JSON.stringify({status:"PASS",case:0,rows:38,gap:"340032"}));
