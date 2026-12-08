'use strict';
const a=require('node:assert/strict'),fs=require('node:fs'),p=require('node:path'),cp=require('node:child_process');
const rd=k=>JSON.parse(fs.readFileSync(p.join(__dirname,k),'utf8'));
const original=require('./kernel/original/order45'),raw=require('./kernel/original/input').raw(),b=original.open(raw),c=rd('cases.json'),d=rd('inputs/d.json'),low=rd('inputs/low.json'),bundle={d,low,p:Object.fromEntries(['row','lag','gram'].map(k=>[k,rd('inputs/'+k+'.json')]))};
const full=process.argv.includes('--full-inputs'),index=process.argv.indexOf('--shard'),only=index<0?null:process.argv[index+1],records=process.argv.includes('--original-records');
if(!only||full||only==='high')require('./high/run').run();if(full)a.deepEqual(b.inputs(),bundle);
const counts=require('./kernel/original/prefix-area-counts').counts(44,116),completed=[],claimed=Object.keys(c).map(Number).sort((a,b)=>a-b);
if(only&&only!=='high')a(claimed.includes(Number(only)));
for(const L of claimed){if(only&&String(L)!==only)continue;
 const {mode,expected}=c[L];a.equal(counts[L],expected.population);
 if(mode==='graph'){const core=require('./engine');const r=core.reconstruct(L,{raw,b,bundle},require('./kernel/graph'),require('./kernel/grid500'),original,null,null,20000);
 const v=core.certify(L,r,L===12?rd('kernel/endpoint/receipt.json'):null,counts[L]);for(const [key,x]of Object.entries(expected))a.deepEqual(v[key],x);
 if(full&&L===12)cp.execFileSync(process.execPath,[p.join(__dirname,'kernel/endpoint/verify.cjs')],{stdio:'inherit'});
 if(records)console.log(JSON.stringify({L,...r}));}
 else if(mode==='capped-spectral'){const v=require('./energy-spectra/run').run(L,full);a.deepEqual(v,expected);if(records)console.log(JSON.stringify(v));}
 else if(mode==='transfer'){const f=p.join(__dirname,'finite-checks',String(L),'run.js');const r=cp.execFileSync(process.execPath,[f,...(full?['--full-inputs']:[])],{encoding:'utf8'}).trim().split('\n');a.deepEqual(JSON.parse(r.at(-1)),expected);}
 else if(mode==='spectral'){const z=require('./spectral/run').run(rd('spectral-records/'+L+'/scope.json'),rd('spectral-records/'+L+'/result.json'));a.equal(z.L,L);a.equal(z.directedMinimum,expected.minimum);a.equal(z.cells,expected.count);}
 else {const v=require('./scalar').calc(b,bundle,L,mode);if(mode==='coarse')a.equal(v.c[0][2],expected.slack);else if(mode==='primitive')a.equal(v.p.failures.length,expected.failures);else a.equal(v.z.lower,expected.minimum);if(records)console.log(JSON.stringify(v));}
 completed.push(L);}
const open=Array.from({length:58},(_,i)=>2*i+2).filter(k=>!claimed.includes(k));let total=1n;for(let i=1n;i<=44n;i++)total*=i;
const remaining=open.reduce((v,e)=>v+BigInt(counts[e]),0n);const result={order:45,checkedThisRun:completed,claimed,uniformEvenFrom:118,open,allAssignments:String(total),unresolved:String(remaining),strictAtLeast:String(total-remaining-1n)};console.log(JSON.stringify(result));
