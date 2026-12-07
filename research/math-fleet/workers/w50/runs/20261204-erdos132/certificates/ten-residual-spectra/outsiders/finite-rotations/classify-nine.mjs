import fs from "node:fs";
import {createHash} from "node:crypto";
import assert from "node:assert/strict";
import {finiteNine} from "./nine-rotation-core.mjs";
const here=new URL('./',import.meta.url),read=path=>JSON.parse(fs.readFileSync(new URL(path,here),'utf8'));
const models=read('../nine-labels/inputs.json'), manifest=read('nine-rotation-manifest.json');
const reports=finiteNine(models);
assert.equal(reports.length,manifest.models.length);
for (let i=0;i<reports.length;i++) {
  const doc=JSON.stringify(reports[i]);
  assert.equal(createHash('sha256').update(doc).digest('hex'),manifest.models[i].sha256);
  if(process.argv[2]) {fs.mkdirSync(process.argv[2],{recursive:true});fs.writeFileSync(process.argv[2]+'/case-'+reports[i].word+'-'+reports[i].branch+'.json',doc+'\n');}
}
console.log(JSON.stringify(manifest.by_sites));
