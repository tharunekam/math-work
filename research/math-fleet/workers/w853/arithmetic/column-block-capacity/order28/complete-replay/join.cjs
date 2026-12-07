'use strict';
const fs=require('node:fs'),path=require('node:path'),zlib=require('node:zlib'),cp=require('node:child_process'),crypto=require('node:crypto');
const dir=__dirname,repo=process.argv[2];if(!repo)throw Error('node join.cjs PATH_TO_GIT_CHECKOUT');const manifest=JSON.parse(fs.readFileSync(path.join(dir,'manifest.json'),'utf8'));
const from=f=>JSON.parse(fs.readFileSync(path.join(dir,f),'utf8')),rows=[],references=new Map();
const old=from('prior/energy/order28-hybrid-outer-energy/packets.json'),rr=from('prior/energy/order28-hybrid-outer-energy/receipts.json');
if(old.length!==rr.length)throw Error('early packet count');old.forEach((p,i)=>rows.push({p,r:rr[i]}));
for(let k=9;k<=12;k++)rows.push(from('prior/nine/order28-hybrid-first9-12/first-'+k+'.json'));
for(const k of [7,8])rows.push(from('prior/seven/order28-hybrid-seven/first-'+k+'.json'));
for(const k of [1,2]){rows.push(...from('prior/seven/order28-hybrid-seven/inner-'+k+'.json'));rows.push(...from('prior/triples/order28-hybrid-first-two/first-'+k+'.json'));}
for(const item of manifest.parcels){
 const b=fs.readFileSync(path.join(dir,'data',item.name+'.json.gz'));
 const blob=crypto.createHash('sha1').update('blob '+b.length+'\0').update(b).digest('hex');if(blob!==item.sha)throw Error('changed parcel '+item.name);
 const p=JSON.parse(zlib.gunzipSync(b));if(p.naturalPermanent!==manifest.naturalPermanent)throw Error('natural mismatch');rows.push(...p.rows);
 for(const r of p.references){const key=r.inner.join(),before=references.get(key);if(before&&JSON.stringify(r)!==JSON.stringify(before))throw Error('inconsistent exact reference');references.set(key,r);}}
const ids=from('digests.json'),files={};for(const [k,sha] of Object.entries(ids)){const b=cp.execFileSync('git',['-C',repo,'cat-file','blob',sha]);if(crypto.createHash('sha1').update('blob '+b.length+'\0').update(b).digest('hex')!==sha)throw Error('source blob mismatch');files[k]=b.toString('utf8');}
const api=require('./loader')(files),result=require('./verify.cjs').run({naturalPermanent:manifest.naturalPermanent,rows,references:[...references.values()]},api,require('./mix.cjs'),require('./exact-anchor.cjs'),require('./mixed-check.cjs'));
const prepared=manifest.expected;
for(const key of ['records','leaves','strict','identity','open'])if(result[key]!==prepared[key])throw Error('join receipt mismatch '+key);
if(manifest.complete){const byPrefix=rows.map(x=>({prefix:x.p.fixedPrefix||[x.p.first],strict:String(BigInt(x.r.strict)+BigInt((x.ends||[]).length)),identity:x.r.identity,open:String(BigInt(x.r.open)-BigInt((x.ends||[]).length)),leaves:x.r.leaves})); const certified=require('./prefix-trie.cjs').independentJoin(byPrefix); if(certified.strict!==result.strict||certified.leaves!==result.leaves)throw Error('separate trie join disagrees');let fac=1n;for(let k=2;k<=27;k++)fac*=BigInt(k);if(BigInt(result.strict)+1n!==fac||result.identity!=='1'||result.open!=='0')throw Error('global coverage');}
console.log(JSON.stringify({...result,prefixes:undefined,complete:manifest.complete}));
