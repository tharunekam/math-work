import {readFileSync} from 'node:fs';
import {createHash} from 'node:crypto';
import assert from 'node:assert/strict';
import {maskCapacities} from '../catalogue_search.mjs';
import {boundaryPrefixMax,popcount} from '../../boundary/prefix_maxima.mjs';

function makeTailEnumerator(caps, capacities, pop) {
  const all=2**23-1,early=[],rows=Array.from({length:23},()=>[]);
  for(let d=1;3*d<45;d++)for(let a=0;a+3*d<45;a++){
    if(a+3*d<22)continue;
    const c=a+2*d;let p=0,t=0;
    for(const j of [a,a+d,c])if(j<22)p|=1<<j;else t|=1<<(j-22);
    (c<22?early:rows[c-22]).push([p,t,1<<(a+3*d-22)]);
  }
  return (q,emit)=>{
    let barred=0,nodes=0;
    for(const [need,,ban] of early)if((q&need)===need)barred|=ban;
    const rules=rows.map(rs=>rs.filter(([need])=>(need&q)===need));
    function visit(open,chosen,remaining){
      nodes++;
      if(remaining===0){emit(q+2**22*chosen);return;}
      if(!open||popcount(open)<remaining)return;
      const first=31-Math.clz32(open&-open),width=32-Math.clz32(open)-first;
      if(caps[width]<remaining ||
         capacities[open&0xfffff]+popcount(open>>>20)<remaining ||
         capacities[open>>>3]+popcount(open&7)<remaining)return;
      const bit=open&-open, rest=open^bit, next=chosen|bit;
      let allowed=rest;
      for(const[,need,ban] of rules[first])if((next&need)===need)allowed&=~ban;
      visit(rest,chosen,remaining);visit(allowed,next,remaining-1);
    }
    visit(all&~barred,0,pop-popcount(q));return nodes;
  };
}

const plan=JSON.parse(readFileSync(new URL('manifest.json',import.meta.url)));
const caps=JSON.parse(readFileSync(new URL('../maxima-through-45.json',import.meta.url))).caps;
const cap=maskCapacities(20),visit=makeTailEnumerator(caps,cap,21),out=new Float64Array(plan.masks);
let at=0,nodes=0,positive=0;
const emit=w=>{if(at>=out.length)throw Error('unexpected 21-point word');out[at++]=w};
for(let first=0;first<2**22;first+=65536){
  const maxima=boundaryPrefixMax({start:first,stop:first+65536},cap).maxima;
  for(let j=0;j<maxima.length;j++)if(maxima[j]>=21){positive++;nodes+=visit(first+j,emit);}
}
assert.equal(at,out.length);assert.equal(nodes,plan.exact_tail_search_nodes);assert.equal(positive,plan.fixed_prefix22_count);
out.sort();const h=createHash('sha256'),buf=Buffer.alloc(8);
let previous=0;
for(const item of plan.chunks){
  assert.equal(previous,item.prior);const encoded=[];
  for(let j=item.first;j<item.stop;j++){
    const w=out[j];let delta=w-previous;assert(delta>0);previous=w;
    buf.writeBigUInt64LE(BigInt(w));h.update(buf);
    while(delta>=128){encoded.push(128+(delta%128));delta=Math.floor(delta/128);}encoded.push(delta);
  }
  const raw=Buffer.from(encoded);assert.equal(raw.length,item.bytes);
  assert.equal(createHash('sha256').update(raw).digest('hex'),item.sha256);
  assert(readFileSync(new URL(item.name,import.meta.url)).equals(raw));
  assert.equal(previous,item.last);
}
assert.equal(h.digest('hex'),plan.unpacked_uint64_le_sha256);
console.log(JSON.stringify({words:at,nodes,positive,exit_status:0}));
