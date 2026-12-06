'use strict';
const assert=require('node:assert/strict'), fs=require('node:fs'), cp=require('node:child_process');
const src=process.argv[2], n=Number(process.argv[3]), threshold=Number(process.argv[4]);
const solver=require(process.argv[5]);
const data=fs.readFileSync(src,'utf8').trim().split(/\s+/), permitted=[];
for (const [i,word] of data.entries()) {
 const T=solver.family(n,word), result=solver.rowBoundProof(T,threshold);
 if(result.witness) {
   solver.audit(T,result.witness);
   permitted.push(word);
 }
}
const child=cp.spawnSync('./arc-filter',[n,threshold],{input:data.join('\n')+'\n',encoding:'utf8',maxBuffer:2**28});
assert.equal(child.status,0);
assert.equal(child.stdout,permitted.length ? permitted.join('\n')+'\n' : '');
console.log(JSON.stringify({n,threshold,parents:data.length,feasible:permitted.length,c_output:child.stderr.trim()}));
