'use strict';
const fs=require('node:fs'),path=require('node:path');
const {frame,check}=require('./euclidean-translation-certificates.cjs');
const {smallK}=require('./verify-principal-and-cusp-through-50.cjs');
const read=k=>JSON.parse(fs.readFileSync(path.join(__dirname,k),'utf8')),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
function verify(){const index=read('odd-levels-1341-7001-split-frames.json'),rows=[];
 for(const [file,start,end,count] of index.shards){const a=read(file);if(a[0].n!==start||a.at(-1).n!==end||a.length!==count)throw Error('missing range');rows.push(...a);}
 if(rows.length!==2831)throw Error('level count');
 for(const [i,{n,best:b,ks}]of rows.entries()){
  if(n!==1341+2*i)throw Error('missing modulus');const f=frame(n,b.z,b.x);if(!f)throw Error('Euclidean frame');
  const u=(f.b%n+n)%n,e=Math.min(u,n-u);if(f.cost!==b.frameCost||e!==b.absoluteResidue||f.cost>e||b.sign!==(u===e?1:-1)||b.cutoff!==Math.ceil((e+f.cost)/2)||b.cost>b.cutoff)throw Error('invalid cutoff');check(n,b.sign*b.cutoff,b.z,b.x,b.tail,b.cost);
  const cand=[];for(let k=0;k<b.cutoff;k++)if(!smallK(n,k).diameterTooLarge)cand.push(k);if(!eq(ks,cand))throw Error('volume');
 }
 const maxCutoff=Math.max(...rows.map(r=>r.best.cutoff)),possibleExponents=rows.reduce((s,r)=>s+r.ks.length,0);
 if(index.maxCutoff!==maxCutoff||index.possibleExponents!==possibleExponents||!eq(rows.filter(r=>r.best.cutoff===maxCutoff).map(r=>r.n),index.worst))throw Error('index');
 return {rows,maxCutoff,possibleExponents};}
if(require.main===module){const {rows,...z}=verify();console.log(JSON.stringify({levels:rows.length,...z}));}module.exports={verify};
