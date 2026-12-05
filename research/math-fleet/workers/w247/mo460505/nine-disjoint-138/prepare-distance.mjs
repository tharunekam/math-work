import fs from 'node:fs';
import assert from 'node:assert/strict';
const id=Number(process.argv[2]);
const models=JSON.parse(fs.readFileSync(new URL('packings.json',import.meta.url),'utf8'));
const model=models.find(w=>w.source_design===id);assert(model);
const key=r=>r.slice().sort((a,b)=>a-b).join(',');
const fixed=new Set(model.disjoint_blocks.map(key));
for(const r of model.blocks)console.log(Number(fixed.has(key(r))),...r);
