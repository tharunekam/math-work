'use strict';
const assert=require('node:assert/strict'),cp=require('node:child_process'),path=require('node:path');
const a=[];for(let i=0;i<7;i++){const k='./part-'+i;a.push(...require(k+'/bank.json'));const r=cp.spawnSync(process.execPath,[path.join(__dirname,k,'run.js'),...process.argv.slice(2)],{stdio:'inherit'});if(r.status!==0)process.exit(r.status||1);}assert.deepEqual(a,require('./bank.json'));assert.equal(a.length,131);console.log(JSON.stringify({order:46,total:131}));
