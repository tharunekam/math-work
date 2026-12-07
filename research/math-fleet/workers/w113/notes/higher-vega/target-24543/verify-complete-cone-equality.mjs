import assert from 'node:assert/strict';
import {createHash} from 'node:crypto';
import {readFileSync} from 'node:fs';
import {fileURLToPath} from 'node:url';
import {join} from 'node:path';
import {spawnSync} from 'node:child_process';

const here=fileURLToPath(new URL('.',import.meta.url));
const bytes=name=>readFileSync(join(here,name));
const json=name=>JSON.parse(bytes(name));
const digest=data=>createHash('sha256').update(data).digest('hex');
const summary=json('original-price-equality-summary.json'),ix=json('signed-code-index-205.json');
const complete=ix.cones.filter(row=>row.status==='complete');
assert.equal(ix.source_commit,summary.original_upper_commit);
const [requested='all',sourceDir]=process.argv.slice(2);
const selected=requested==='all'?complete:complete.filter(row=>row.index===Number(requested));
assert.ok(selected.length>0);
const totals={},answers=[];
for(const row of selected){
 const index=row.index,part=Math.floor(index/40),pack='original-price-equality-'+part+'.json';
 assert.equal(digest(bytes(pack)),summary.policy_parts[part]);
 const data=json(pack);assert.equal(data.physical_upper_source,ix.source_commit);
 const evidence=data.records.find(r=>r.index===index);assert.ok(evidence);
 const args=['--max-old-space-size=180','--max-semi-space-size=4','--optimize-for-size',join(here,'verify-priced-cone-rigidity.mjs'),join(here,pack),String(index)];
 if(sourceDir)args.push(join(sourceDir,'root-'+index+'.json'));
 const result=spawnSync(process.execPath,args,{encoding:'utf8',maxBuffer:8*1024*1024});
 if(result.error)throw result.error;
 assert.equal(result.status,0,'Signed cone '+index+' failed: '+result.stderr);
 const v=JSON.parse(result.stdout);assert.equal(v.index,index);
 assert.deepEqual(v.equality,evidence.verified);assert.ok(!v.original.pending);
 for(const [k,n] of Object.entries(v.equality))totals[k]=(totals[k]||0)+n;
 answers.push(index);process.stdout.write(JSON.stringify(v)+'\n');
}
if(requested==='all'){
 assert.equal(answers.length,summary.verified_signed_cones);assert.deepEqual(totals,summary.contact_totals);
 console.log(JSON.stringify({verified:answers.length,equality:totals}));
}
