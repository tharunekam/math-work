'use strict';
const fs=require('node:fs'), path=require('node:path'), crypto=require('node:crypto');
const assert=require('node:assert/strict');
const input=JSON.parse(fs.readFileSync(path.join(__dirname,'inputs.json'),'utf8'));
function read(x) {
  const bytes=fs.readFileSync(path.join(__dirname,'sources',x.dir,x.path));
  const oid=crypto.createHash('sha1').update('blob '+bytes.length+'\0').update(bytes).digest('hex');
  assert.equal(oid,x.sha);
  return JSON.parse(bytes);
}
if(process.argv.includes('--full')){
  const cp=require('node:child_process');
  for(const [where,file,...args] of input.commands){
    const comparing=where.endsWith('/per-shell');
    const p=cp.spawnSync(process.execPath,[file,...args],{cwd:path.join(__dirname,'sources',where),stdio:comparing?'pipe':'inherit',encoding:'utf8',maxBuffer:64*1024*1024});
    if(p.error)throw p.error;
    if(p.status!==0)throw Error([where,file,...args].join(' ')+' exited '+p.status+' '+(p.stderr||''));
    if(comparing)assert.deepEqual(JSON.parse(p.stdout),read(input.energies[args[0]]));
  }
}
const ledger=require('./verify').allCases(input.energies,read);
assert.deepEqual(ledger,JSON.parse(fs.readFileSync(path.join(__dirname,'expected.json'),'utf8')));
console.log(JSON.stringify({order:ledger.n,finiteClasses:ledger.finiteEnergyClasses,first:2,last:138,highFrom:ledger.highEnergyFrom,remaining:ledger.unresolved,sourceRecalculation:process.argv.includes('--full')}));
