'use strict';
const fs=require('node:fs'),path=require('node:path'),assert=require('node:assert/strict'),cp=require('node:child_process'),base='./base',K=base+'/kernel',B=base+'/stock';
const st=require(B+'/loader')({...require(B+'/stock-inputs.json'),'energy-dual-check.js':fs.readFileSync(path.join(__dirname,B,'energy-dual-check.js'),'utf8')});
const O=st.get('natural-occupancy-21-36.json').find(x=>x.n===31),L=st.get('tangent').logBounds,as=require(B+'/energy-dual').assign,rows=require(K+'/gram/covariance/rows.json');
const gram=require(K+'/gram/source/gram'),train=require(K+'/training/train'),price=require(K+'/price'),solve=require(base+'/generator/solve'),audit=require(base+'/audit');
cp.execFileSync(process.execPath,[path.join(__dirname,K,'gram/covariance/run.js'),...(process.argv.includes('--full-inputs')?['--full-inputs']:[])]);
assert.ok(gram(rows,8,31,523,1000).positive);
let queue=[];for(let d=10;d<=30;d++)for(let k=9;k<d;k++)queue.push({d,k,start:[]});
let total=0n,leaves=0,parts=0;const counts=[];for(let depth=1;queue.length&&depth<=18;depth++){const next=[];for(const req of queue){const v=solve(O,rows,L,as,train,price,8,523,1000,req.d,req.k,req.start,depth),r=audit(O,rows,L,as,price,v);if(req.count!==undefined)assert.equal(BigInt(r.certified)+BigInt(r.open),BigInt(req.count));total+=BigInt(r.certified);leaves+=r.strictLeaves;parts++;for(const u of v.open)next.push({d:v.d,k:v.k,start:u.fixed,count:u.count});}queue=next;counts.push(queue.length);}
assert.deepEqual(counts,[8,9,10,11,12,12,12,12,12,12,11,11,4,4,2,2,2,0]);assert.equal(total,1124000727777607679999n);assert.equal(leaves,2154);assert.equal(parts,377);console.log(JSON.stringify({n:31,prefix:[1,2,3,4,5,6,7,8],strict:String(total),equal:'1',positiveLeaves:leaves,caseAudits:parts,open:0}));
