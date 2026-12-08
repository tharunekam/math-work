'use strict';
const fs=require('node:fs'),path=require('node:path'),crypto=require('node:crypto'),zlib=require('node:zlib'),assert=require('node:assert/strict');
const {check272}=require('./check272joint.cjs'),{lattice,registry}=require('./physical.cjs'),{coloured}=require('./deep.cjs'),{system,grow}=require('./restoration.cjs');
const root=__dirname,load=p=>fs.readFileSync(path.join(root,p)),j=p=>JSON.parse(load(p)),req=j('request.json'),parents=load('marked-272-high.txt').toString('ascii').trim().split(/\s+/),K=lattice(16);
function digest(buf){return crypto.createHash('sha256').update(buf).digest('hex');}
function blob(buf){return crypto.createHash('sha1').update('blob '+buf.length+'\0').update(buf).digest('hex');}
for(const [file,oid]of Object.entries(req.files))assert.equal(blob(load(file)),oid);
assert.equal(req.ids.length,634);assert.equal(new Set(req.ids).size,634);assert.equal(parents.length,899);
for(const id of req.ids){const g=system(15,parents[id]);assert.equal(272-Math.min(...g.degree),219);assert.equal(283-g.degree[0]-g.degree[1],174);}
const out=path.resolve('output');fs.mkdirSync(out,{recursive:true});const shards=Array.from({length:req.shards},(_,s)=>req.ids.filter((_,j)=>j%req.shards===s));
function write(name,value){const raw=Buffer.from(JSON.stringify(value)+'\n'),z=zlib.gzipSync(raw,{level:7,mtime:0});fs.writeFileSync(path.join(out,name+'.json.gz'),z);return {bytes:raw.length,sha256:digest(raw),archivedSha256:digest(z)};}
if(process.argv[2]==='leaf'){
 const s=Number(process.argv[3]);assert.ok(Number.isInteger(s)&&s>=0&&s<req.shards);const rows=[];
 for(const id of shards[s]){const r=check272(id,parents[id]);r.followup={};for(const[t,x]of r.tests.entries())if(x.flag)r.followup[t]=coloured(K,Uint8Array.from(r.distinct[t],Number));rows.push(r);}
 const stats=write('shard-'+s,rows);fs.writeFileSync(path.join(out,'receipt-'+s+'.json'),JSON.stringify({shard:s,head:process.env.GITHUB_SHA,node:process.version,ids:shards[s],archive:stats})+'\n');console.log(JSON.stringify({shard:s,parents:rows.length,archive:stats}));
}else if(process.argv[2]==='merge'){
 const reg=registry(K),certified=new Set,seen=new Set,origins=[],possible=[],summary={shards:req.shards,parents:0,spokeLayouts:0,ternaryNodes:0,binaryNodes:0,physicalLinks:0,withinParentClasses:0,reopened:0};
 for(let s=0;s<req.shards;s++){const z=fs.readFileSync('leaves/shard-'+s+'.json.gz'),raw=zlib.gunzipSync(z),rows=JSON.parse(raw),receipt=JSON.parse(fs.readFileSync('leaves/receipt-'+s+'.json'));
  assert.equal(receipt.head,process.env.GITHUB_SHA);assert.equal(receipt.archive.archivedSha256,digest(z));assert.equal(receipt.archive.sha256,digest(raw));assert.deepEqual(rows.map(r=>r.id),shards[s]);assert.deepEqual(receipt.ids,shards[s]);
  for(const r of rows){assert.ok(!seen.has(r.id));seen.add(r.id);assert.equal(r.word,parents[r.id]);assert.equal(r.physical.length,r.ternary.positive);assert.equal(r.physical.length,r.binary.positive);assert.equal(r.ternary.patterns,r.binary.patterns);
    const local=registry(K);for(const link of r.physical){assert.equal(link.length,105);const w=Uint8Array.from(grow(r.word,link,15),Number);assert.equal(w.reduce((a,b)=>a+b),334);assert.ok(!w.some((v,k)=>v&&K.other[k].some(t=>t.every(j=>w[j]))));local.insert(w);}
    assert.deepEqual(local.words.map(w=>w.join('')),r.distinct);assert.equal(r.tests.length,r.distinct.length);
    for(const[i,w]of local.words.entries()){const [added,id]=reg.insert(w);if(added)origins[id]=[];origins[id].push([r.id,i]);const a=r.tests[i];if(a.flag){assert.ok(r.followup[i]);summary.reopened++;}const terminal=a.flag?r.followup[i]:a;if(!terminal.flag)certified.add(id);else possible.push([id,r.id,i,terminal]);}
    summary.parents++;summary.spokeLayouts+=r.ternary.patterns;summary.ternaryNodes+=r.ternary.nodes;summary.binaryNodes+=r.binary.nodes;summary.physicalLinks+=r.physical.length;summary.withinParentClasses+=r.distinct.length;
  }}
 assert.equal(seen.size,634);summary.globalClasses=reg.words.length;summary.certifiedTerminalExclusions=certified.size;summary.unresolvedClasses=reg.words.length-certified.size;
 const data=write('complete',{summary,words:reg.words.map(w=>w.join('')),origins,remaining:possible.filter(r=>!certified.has(r[0]))});
 fs.writeFileSync(path.join(out,'complete-receipt.json'),JSON.stringify({head:process.env.GITHUB_SHA,node:process.version,summary,data},null,2)+'\n');console.log(JSON.stringify(summary));
}else throw Error('expected leaf or merge');
