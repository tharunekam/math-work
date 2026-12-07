// node verify-direct-25011.mjs rows.bin c25 [compact result]
import assert from "node:assert/strict";
import {readFileSync,readdirSync,writeFileSync} from "node:fs";
import {join} from "node:path";
import {inflateSync} from "node:zlib";
import {createHash} from "node:crypto";
const N=2187,[bank,folder,dest]=process.argv.slice(2);
const raw=readFileSync(bank), sha=b=>createHash('sha256').update(b).digest('hex');
assert.equal(sha(raw),'1d3051bff86a057d68b3fc561c6115905b9fc2115d6d1ce052eed967df4fa5f5');
const edges=new Map,proofs=[],sum=createHash('sha256');
for(const name of readdirSync(folder).filter(n=>/^physical-\d+-\d+\.json$/.test(n)).sort()){
  const j=JSON.parse(readFileSync(join(folder,name))),b=inflateSync(Buffer.from(j.zlib_base64,'base64'));
  assert.equal(sha(b),j.raw_sha256);assert.equal(j.first_record,proofs.length);sum.update(b);
  for(let i=0;i<b.length;i+=36){
    const a=b.readUInt32LE(i),c=b.readUInt32LE(i+4),k=proofs.length;
    const pos=Array.from({length:6},(_,h)=>b.readUInt16LE(i+12+2*h)),neg=Array.from({length:6},(_,h)=>b.readUInt16LE(i+24+2*h));
    proofs.push([a,c,b.readUInt32LE(i+8),pos,neg]);
    for(const [u,v] of [[a,c],[c,a]]){
      if(!edges.has(u))edges.set(u,new Map);
      assert(!edges.get(u).has(v));edges.get(u).set(v,k);
    }
  }
  assert.equal(j.past_last_record,proofs.length);
}
assert.equal(proofs.length,25011);assert.equal(sum.digest('hex'),'27157fc879d38c776544016a6f991e6e6ee6826bd626cfc6b0f18a0228df8d1d');
const excluded=[],remaining=Array(36).fill(0),before=new Set,after=new Set;
for(let i=0;i<raw.length;i+=55){
  const sup=raw[i],id=raw.readUInt16LE(i+1);
  const numerator=new Map,keys=[],physical=[];
  for(let j=0;j<13;++j){
    const d=raw.readUInt16LE(i+3+4*j),t=raw.readUInt16LE(i+5+4*j);
    physical.push(d*N+t);
    if(t===0)keys.push(d*N);
    else if(!numerator.has(t)||d<numerator.get(t))numerator.set(t,d);
  }
  for(const [t,d] of numerator)keys.push(d*N+t);
  assert.equal(keys.length,7);for(const k of physical)before.add(k);
  let bad=[];
  for(let a=0;a<keys.length;++a)for(let b=0;b<a;++b){
    const number=edges.get(keys[a])?.get(keys[b]);if(number!==undefined)bad.push([number,proofs[number]]);
  }
  if(bad.length)excluded.push({native:[sup,id],reasons:bad});
  else{++remaining[sup];for(const k of physical)after.add(k);}
}
const ans={inputRows:raw.length/55,directlyRejected:excluded,remaining_by_support:remaining,remaining_native_rows:remaining.reduce((a,b)=>a+b),input_cells:before.size,output_cells:after.size,lost_physical_cells:[...before].filter(x=>!after.has(x)).sort((a,b)=>a-b).map(x=>[Math.floor(x/N),x%N])};
if(dest)writeFileSync(dest,JSON.stringify(ans)+'\n');
console.log(JSON.stringify({inputRows:ans.inputRows,excluded:excluded.map(x=>x.native),remaining:ans.remaining_native_rows,lost_cells:ans.lost_physical_cells}));
