import {readFileSync, mkdtempSync, writeFileSync, rmSync} from 'node:fs';
import {tmpdir} from 'node:os';
import {join} from 'node:path';
import {fileURLToPath} from 'node:url';
import {spawnSync} from 'node:child_process';

const [data,collectionSource,summarySource]=process.argv.slice(2);
const collection=JSON.parse(readFileSync(collectionSource,'utf8')).cores;
const summary=JSON.parse(readFileSync(summarySource,'utf8'));
const full=summary.columns, misses=new Set();
if(full.length!==24||new Set(full).size!==24||collection.length!==24)throw Error('fixed family');
const tmp=mkdtempSync(join(tmpdir(),'crossing-core-'));
try {
  const file=join(tmp,'input.json'), verifier=fileURLToPath(new URL('./verify-excluded-core.mjs',import.meta.url));
  for(const proof of collection) {
    const set=new Set(proof.fixed_columns_present), absent=full.filter(c=>!set.has(c));
    if(set.size!==23||absent.length!==1||misses.has(absent[0])||proof.target_total!==35)throw Error('uncovered branch');
    misses.add(absent[0]);writeFileSync(file,JSON.stringify(proof));
    const run=spawnSync(process.execPath,[verifier,data,file],{encoding:'utf8'});
    if(run.error||run.status!==0)throw Error('independent proof rejected '+absent[0]+' '+run.stderr);
    const row=JSON.parse(run.stdout), archived=summary.checked.find(r=>r.omitted===absent[0]);
    for(const key of Object.keys(row))if(row[key]!==archived[key])throw Error('receipt differs '+key);
  }
  console.log(JSON.stringify({source_columns:24,maximum_in_a_34_cover:22,checked_omissions:misses.size}));
} finally {
  rmSync(tmp,{recursive:true,force:true});
}
