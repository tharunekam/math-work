'use strict';
const fs=require('node:fs'),path=require('node:path'),zlib=require('node:zlib'),crypto=require('node:crypto'),cp=require('node:child_process');
const dir=__dirname,repo=process.argv[2];if(!repo)throw Error('node join.cjs MATH_WORK_CHECKOUT');
const mf=JSON.parse(fs.readFileSync(path.join(dir,'manifest.json'),'utf8')),dig=JSON.parse(fs.readFileSync(path.join(dir,'digests.json'),'utf8')),files={};
function hash(b){return crypto.createHash('sha1').update('blob '+b.length+'\0').update(b).digest('hex');}
for(const [k,s] of Object.entries(dig)){const b=cp.execFileSync('git',['-C',repo,'cat-file','blob',s]);if(hash(b)!==s)throw Error('source digest');files[k]=b.toString('utf8');}
const refs=new Map(),rows=[],units=[];
for(const x of mf.parcels){const b=fs.readFileSync(path.join(dir,'data',x.name+'.json.gz'));if(hash(b)!==x.sha)throw Error('changed parcel '+x.name);const p=JSON.parse(zlib.gunzipSync(b));if(p.naturalPermanent!==mf.naturalPermanent)throw Error('natural reference');
 for(const r of p.references){const key=r.inner.join(),prior=refs.get(key);if(prior&&JSON.stringify(prior)!==JSON.stringify(r))throw Error('changed reference');refs.set(key,r);}rows.push(...p.rows);
 for(const u of p.rows)units.push({prefix:u.p.fixedPrefix||[u.p.first],leaves:u.r.leaves,strict:String(BigInt(u.r.strict)+BigInt((u.ends||[]).length)),identity:u.r.identity,open:String(BigInt(u.r.open)-BigInt((u.ends||[]).length))});}
const api=require('./loader')(files),result=require('./verify.cjs').run({naturalPermanent:mf.naturalPermanent,rows,references:[...refs.values()]},api,require('./mix.cjs'),require('./exact-anchor.cjs'),require('./mixed-check.cjs'));
for(const k of ['records','leaves','strict','identity','open'])if(result[k]!==mf.expected[k])throw Error('receipt mismatch '+k);
if(mf.complete){const trie=require('./prefix-trie.cjs').independentJoin(units,29);if(trie.strict!==result.strict||trie.leaves!==result.leaves)throw Error('trie disagreement');}
console.log(JSON.stringify({...result,prefixes:undefined,complete:mf.complete}));