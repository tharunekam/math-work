'use strict';
const fs=require('node:fs'),path=require('node:path'),z=require('node:zlib'),cp=require('node:child_process'),crypto=require('node:crypto');
const dir=__dirname,repo=process.argv[2],dig=JSON.parse(fs.readFileSync(path.join(dir,'digests.json'),'utf8')),f={};
if(!repo||process.argv.length<4)throw Error('node replay.cjs MATH_WORK_CHECKOUT parcel.json.gz [...]');
for(const [k,sha] of Object.entries(dig)){const b=cp.execFileSync('git',['-C',repo,'cat-file','blob',sha]);if(crypto.createHash('sha1').update('blob '+b.length+'\0').update(b).digest('hex')!==sha)throw Error('source');f[k]=b.toString();}
const a=require('./loader')(f),seen=[],fac=[1n];for(let i=1;i<=28;i++)fac[i]=fac[i-1]*BigInt(i);let strict=0n,iden=0n,open=0n,leaves=0;
for(const name of process.argv.slice(3)){const doc=JSON.parse(z.gunzipSync(fs.readFileSync(name)));if(doc.references.length||doc.receipt.n!==29)throw Error('ordinary order29 required');for(const {p,r,ends=[]} of doc.rows){if(ends.length)throw Error('ordinary cut required');const pre=p.fixedPrefix||[p.first];if(p.n!==29||p.analyticEnergy!=='reflection-scale-panel'||seen.some(q=>q.slice(0,Math.min(q.length,pre.length)).join()===pre.slice(0,Math.min(q.length,pre.length)).join()))throw Error('overlapping prefix');seen.push(pre);
const q=a.check(p);if(JSON.stringify(q)!==JSON.stringify(r)||fac[28-pre.length]!==BigInt(q.strict)+BigInt(q.identity)+BigInt(q.open))throw Error('incorrect receipt');strict+=BigInt(q.strict);iden+=BigInt(q.identity);open+=BigInt(q.open);leaves+=q.leaves;}}
console.log(JSON.stringify({n:29,scopes:seen.length,leaves,strict:String(strict),identity:String(iden),open:String(open)}));
