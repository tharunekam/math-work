'use strict';
const a=require('node:assert/strict'),cp=require('node:child_process'),path=require('node:path'),prior=require('./previous/index.json'),r=require('./final.json'),count=require('./previous/counts/count'),blocks=require('./previous/counts/blocks'),hist=blocks(47,36),p0=prior.unclosed;
a.equal(prior.order,47);a.equal(prior.L,36);a.equal(prior.domain,r.domain);a.equal(hist.total,r.domain);a.equal(count(47,36),r.domain);a.equal(String(hist.polynomial[36]),r.domain);
a.deepEqual(p0.map(v=>v[0]),r.joins.map(v=>v.prefix));let added=0n;
for(let i=0;i<p0.length;i++){const j=r.joins[i],name='./'+j.name,domain=count(47,36,j.prefix);a.equal(domain,j.words);a.equal(domain,p0[i][1]);added+=BigInt(domain);
 if(j.kind==='combined'){const x=require(name+'/case.json');a.deepEqual(x.prefix,j.prefix);a.equal(x.domain,domain);a.deepEqual(x.missing,[]);}
 if(j.kind==='single'){const x=require(name+'/receipt.json');a.deepEqual(x.prefix,j.prefix);a.equal(x.domain,domain);}
 if(j.kind==='expansion'){const q=require(name+'/child/result.json'),graphs=require(name+'/graphs.json');a.deepEqual(q.pair,j.prefix);let z=0n;for(const leaf of q.leaves){a.equal(leaf.mass,count(47,36,leaf.prefix));z+=BigInt(leaf.mass);if(leaf.remaining.length)a.ok(graphs.some(g=>g.prefix.join()===leaf.prefix.join()));}a.equal(String(z),domain);}
 const res=cp.spawnSync(process.execPath,['run.js',...(process.argv.includes('--full-inputs')?['--full-inputs']:[])],{cwd:path.join(__dirname,j.name),stdio:'inherit'});a.equal(res.status,0);}
const base=cp.spawnSync(process.execPath,['run.js',...(process.argv.includes('--full-inputs')?['--full-inputs']:[])],{cwd:path.join(__dirname,'previous'),stdio:'inherit'});a.equal(base.status,0);
a.equal(String(added),prior.pending);a.equal(String(BigInt(prior.strict)+added),r.domain);a.equal(r.strict,r.domain);a.equal(r.open,'0');console.log(JSON.stringify({n:47,L:36,strict:r.strict,open:r.open}));
