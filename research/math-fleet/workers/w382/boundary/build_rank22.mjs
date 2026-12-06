/** Rebuild the monotone rank certificate from the frozen population-22 census. */
import assert from "node:assert/strict";
import {readFileSync} from "node:fs";
import {createHash} from "node:crypto";
import {physicalWords} from "../census/physical_words.mjs";
import {numericTriple} from "./prefix_maxima.mjs";

function reflect45(w) {
  let reversed=0;
  for(let site=0;site<45;site++){reversed=2*reversed+w%2;w=Math.floor(w/2);}
  return reversed;
}

function rankDirections(bans, ends, sites, details=false) {
  const width=sites.length, size=2**width, full=size-1;
  const high=new Uint16Array(1<<11),low=new Uint16Array(1<<11);
  const wide=width>16;
  const hi=wide ? new Uint32Array(1<<11):high, lo=wide ? new Uint32Array(1<<11):low;
  for(let m=0;m<2048;m++)for(let i=0;i<width;i++){
    const p=sites[i];
    if(p<11)lo[m]|=((m>>>p)&1)*2**i;else hi[m]|=((m>>>(p-11))&1)*2**i;
  }
  const compact=m=>lo[m&2047]|hi[m>>>11];
  const ins=new Uint32Array(ends.length),outs=new Uint32Array(ends.length);
  let active=Uint32Array.from({length:ends.length},(_,i)=>i);
  for(let i=0;i<active.length;i++){ins[i]=compact(ends[i]);outs[i]=full^compact(bans[i]);}
  const table=new Uint8Array(size),ranks=[];
  for(let stage=1;active.length;stage++){
    if(stage===255)throw Error('class count overflow');
    for(const i of active)table[ins[i]]=stage;
    for(let b=1;b<size;b*=2)for(let a=0;a<size;a+=2*b)for(let i=a+b;i<a+2*b;i++)if(table[i-b]>table[i])table[i]=table[i-b];
    const next=active.filter(i=>table[outs[i]]===stage);
    ranks.push(next.length);
    if(next.length===active.length)return {resolved:false,ranks};
    active=next;
  }
  if(details)for(let i=0;i<ends.length;i++)if(table[outs[i]]>=table[ins[i]])throw Error('no strict rank at '+i);
  return {resolved:true,ranks,table:details?table:undefined};
}
const record = JSON.parse(readFileSync(new URL("rank22.json", import.meta.url)));
const words = [];
physicalWords(22, w => words.push(w));
const bans = words.map(numericTriple());
const ends = words.map(w => reflect45(w) % 2**22);
const result = rankDirections(bans, ends, record.sites, true);
assert(result.resolved);
assert.deepEqual(result.ranks, record.counts_after_each_iteration);
assert.equal(createHash("sha256").update(result.table).digest("hex"), record.rank_uint8_sha256);
console.log(JSON.stringify({rank:record.rank_uint8_sha256, survivors:result.ranks}));
