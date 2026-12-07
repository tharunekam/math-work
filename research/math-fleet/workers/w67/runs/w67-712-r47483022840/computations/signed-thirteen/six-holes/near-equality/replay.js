const assert=require("node:assert/strict");
const primary=require("./classify.js")(),other=require("./independent.js")();
assert.deepEqual(primary,require("./roster.json"));assert.deepEqual(other,require("./independent.json").canonical_keys);
assert.deepEqual(other,primary.roster.map(r=>r.special_count+"|"+r.canonical_key).sort());
console.log(JSON.stringify({status:"PASS",canonical_types:other.length,proper_colourings:primary.families.map(r=>r.proper_colourings)}));
