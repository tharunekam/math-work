import {readFileSync} from 'node:fs';
import {createHash} from 'node:crypto';
import assert from 'node:assert/strict';
import {boundaryPrefixMax,numericTriple,popcount} from './prefix_maxima.mjs';
import {crossingRules,screenEarly} from './screen_prefixes.mjs';
import {maskCapacities} from '../census/catalogue_search.mjs';

class SHA256 {
  constructor(){ this.hash=createHash('sha256'); this.buffer=Buffer.alloc(8); }
  number(x){ this.buffer.writeBigUInt64LE(BigInt(x)); this.hash.update(this.buffer); }
  digest(){ return this.hash.digest('hex'); }
}

function compatibleCompletions(leftWords, maxima, population, caps, fastBan) {
  const full=2**22-1,rules=crossingRules(22),rightRules=Array.from({length:23},()=>[]);
  const init=[];
  for(let d=1;3*d<45;d++)for(let a=0;a+3*d<45;a++){
    const end=a+3*d, third=a+2*d;
    if(end<22)continue;
    let prefix=0,tail=0;
    for(const p of [a,a+d,third])if(p<22)prefix|=1<<p;else tail|=1<<(p-22);
    (third<22?init:rightRules[third-22]).push([prefix,tail,1<<(end-22)]);
  }
  const cache=new Map(), firstEnds=Array(90).fill(0);
  let filtered=0,successfulPrefixes=0,subwords=0,nodes=0,pairs=0,maxEnd=-1,maxPerLeft=0;
  const residual=[];
  function completions(q){
    if(cache.has(q))return cache.get(q);
    const out=[];
    let barred=0;
    for(const [p,,b] of init)if((p&q)===p)barred|=b;
    const allowedRows=rightRules.map(rows=>rows.filter(([p])=>(q&p)===p));
    function walk(i,k,prior,bans){
      nodes++;
      if(k===0){out.push(q+2**22*prior);return;}
      if(i===23||caps[23-i]<k)return;
      walk(i+1,k,prior,bans);
      if(bans&(1<<i))return;
      const next=prior|(1<<i);
      let no=bans;
      for(const [,need,forbid] of allowedRows[i])if((next&need)===need)no|=forbid;
      walk(i+1,k-1,next,no);
    }
    walk(0,population-popcount(q),0,barred);
    if(out.length===0)throw Error('attainability-table false positive');
    cache.set(q,out);return out;
  }
  const hash=new SHA256();
  for(const left of leftWords){
    const available=full^fastBan(left),lo=left|0,hi=Math.floor(left/2**32);
    const edges=rules.filter(([l,h,r])=>(lo&l)===l&&(hi&h)===h&&(available&r)===r).map(x=>x[2]);
    let here=0;
    for(let q=available;;q=(q-1)&available){
      subwords++;
      if(maxima[q]>=population&&!edges.some(r=>(q&r)===r)){
        successfulPrefixes++;
        for(const right of completions(q)){
          const board=BigInt(left)|(BigInt(right)<<45n);
          let first=90,a0=-1,d0=0;
          // The first 67 sites passed all original constraints. Search each
          // subsequent endpoint and keep an explicit increasing progression.
          for(let end=67;end<90&&first===90;end++){
            for(let d=1;3*d<=end;d++){
              const a=end-3*d;if(a>=45)continue;
              const s=BigInt(d),row=(1n|(1n<<s)|(1n<<(2n*s))|(1n<<(3n*s)))<<BigInt(a);
              if((board&row)===row){first=end;a0=a;d0=d;break;}
            }
          }
          if(first===90)throw Error('physical counterexample '+left+' '+right);
          firstEnds[first]++;maxEnd=Math.max(first,maxEnd);pairs++;here++;
          for(const n of [left,right,a0,d0])hash.number(n);
          residual.push([left,right,a0,d0]);
        }
      }
      if(q===0)break;
    }
    maxPerLeft=Math.max(here,maxPerLeft);
    if(here)filtered++;
  }
  return {report:{left_population:22,right_population:population,initial_left:leftWords.length,
    left_with_pairs_past_site66:filtered,submasks_visited:subwords,compatible_left_early_pairs:successfulPrefixes,
    distinct_early_occupied:cache.size,completion_states:nodes,pairs_past_site66:pairs,
    maximum_pairs_per_left:maxPerLeft,last_required_end:maxEnd,first_end_histogram:firstEnds,
    witness_sha256:hash.digest()},residual};
}

const limits=JSON.parse(readFileSync(new URL('../census/maxima-through-45.json',import.meta.url))).caps;
const source=readFileSync(new URL('../census/population22.u64le',import.meta.url));
assert.equal(createHash('sha256').update(source).digest('hex'),'cf25d3078d127dd9d089da067b4fa8ea7e65aacd9eed8bb18eb7717f230101f0');
const words=Array.from({length:source.length/8},(_,i)=>Number(source.readBigUInt64LE(8*i)));
const cap=maskCapacities(20),maxima=new Uint8Array(2**22);
for(let start=0;start<maxima.length;start+=65536)maxima.set(boundaryPrefixMax({start,stop:start+65536},cap).maxima,start);
assert.equal(createHash('sha256').update(maxima).digest('hex'),'eba00c734cf7321450c3bb0b455aaf8305a2c5d1c3f85572a2374338b348c2b2');
for(const k of [22,21]){
  const screened=screenEarly(words,maxima,k,numericTriple());
  const result=compatibleCompletions(screened.survivors.map(x=>x[0]),maxima,k,limits,numericTriple());
  const expected=JSON.parse(readFileSync(new URL('complete-22-'+k+'.json',import.meta.url)));
  const tsv='left\tright\tstart\tstep\n'+result.residual.map(row=>row.join('\t')).join('\n')+'\n';
  assert.deepEqual(result.report,expected);
  assert.equal(tsv,readFileSync(new URL('complete-22-'+k+'.tsv',import.meta.url),'utf8'));
  console.log(JSON.stringify(result.report));
}
