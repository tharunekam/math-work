const assert=require("node:assert/strict");
const fs=require("node:fs");
const entries=require("./canonical-48.json");
const lines=fs.readFileSync(process.argv[2],"utf8").trim().split("\n");
for(const entry of entries){const row=lines[entry.index].split(" ").map(Number);assert.deepEqual(row,[entry.special_count,...entry.signatures]);}
console.log(JSON.stringify({records:entries.length,all_zero_based_indices_match:true}));
