/** Independently reconstruct every 45-site dense census fibre from the two
 * physical subintervals of lengths 22 and 23. */
import assert from 'node:assert/strict';
import {readFileSync} from 'node:fs';
import {fileURLToPath} from 'node:url';
import {physicalWords as physical} from './physical_words.mjs';
import {popcount} from '../boundary/prefix_maxima.mjs';
import {exactCap23} from '../boundary/raw_split.mjs';
function censusInput(population) {
  const split=2**22, offset=new Uint32Array(split+1);
  physical(population,w=>{offset[(w%split)+1]++;});
  for(let i=0;i<split;i++)offset[i+1]+=offset[i];
  const tails=new Uint32Array(offset[split]),write=offset.slice();
  physical(population,w=>{const l=w%split;tails[write[l]++]=Math.floor(w/split);});
  return {offset,tails};
}
function tailPool(k) {
  const words=[];
  for(let w=0;w<2**23;w++){
    if(popcount(w)!==k)continue;
    let free=true;
    for(let d=1;3*d<23;d++)if(w&(w>>>d)&(w>>>(2*d))&(w>>>(3*d))){free=false;break;}
    if(free)words.push(w);
  }
  return words;
}
function packedCensus(pop,k,source,cap) {
  const words=tailPool(k),len=words.length,goal=pop-k;
  const where=new Int32Array(2**23).fill(-1);
  const buckets=Array.from({length:23},()=>new Uint32Array(Math.ceil(len/32)));
  for(let i=0;i<len;i++){
    let x=words[i];where[x]=i;
    while(x){const bit=x&-x;buckets[31-Math.clz32(bit)][i>>>5]|=1<<(i&31);x^=bit;}
  }
  function int(a){let s='';for(let j=a.length-1;j>=0;j--)s+=a[j].toString(16).padStart(8,'0');return BigInt('0x'+(s||'0'));}
  const columns=buckets.map(int),all=(1n<<BigInt(len))-1n;
  const crossing=Array.from({length:22},()=>[]),internal=Array.from({length:22},()=>[]);
  for(let d=1;3*d<45;d++)for(let a=0;a<22&&a+3*d<45;a++){
    const row=[a,a+d,a+2*d,a+3*d];
    if(row[3]<22)internal[row[1]].push([2**row[1]+2**row[2]+2**row[3],2**a]);
    else{let required=0,bad=all;for(const p of row){if(p<22)required|=1<<p;else bad&=columns[p-22];}if(bad)crossing[a].push([required,bad]);}
  }
  const stats={population:pop,tail_population:k,left_demand:goal,original_tail_masks:len,states:0,empty:0,rank:0,
    completed_left:0,nonempty_left:0,physical_words:0,cross_updates:0,maximum_tail_options:0};
  function visit(n,left,banned,need,candidates) {
    stats.states++;
    if(!candidates){stats.empty++;return;}
    if(need===0){
      stats.completed_left++;
      let bits=0n;const a=source.offset[left],b=source.offset[left+1];
      for(let i=a;i<b;i++){
        const suffix=source.tails[i],idx=where[suffix];
        if(idx<0)throw Error('external word has wrong tail rank');
        bits|=1n<<BigInt(idx);
      }
      if(bits!==candidates)throw Error('unlisted or spurious actual suffix: '+[left,pop,k]);
      stats.nonempty_left++;stats.physical_words+=b-a;
      stats.maximum_tail_options=Math.max(stats.maximum_tail_options,b-a);
      return;
    }
    if(cap[((2**n)-1)&~banned]<need){stats.rank++;return;}
    const j=n-1;
    visit(j,left,banned,need,candidates);
    if(!(banned&(1<<j))){
      const next=left|(1<<j);let blocked=banned,survive=candidates;
      for(const [req,bad] of crossing[j])if((next&req)===req){stats.cross_updates++;survive&=~bad;if(!survive)break;}
      if(survive)for(const [req,b] of internal[j])if((next&req)===req)blocked|=b;
      visit(j,next,blocked,need-1,survive);
    }
  }
  if(goal>=0 && goal<=13)visit(22,0,0,goal,all);
  return stats;
}
export function verify(population) {
  assert([21,22].includes(population));
  const baseline=censusInput(population),cap=exactCap23(),rows=[];
  for(let k=14;k>=population-13;k--)rows.push(packedCensus(population,k,baseline,cap));
  const expected=JSON.parse(readFileSync(new URL('two-block-census.json',import.meta.url)))[population];
  assert.deepEqual(expected,rows);
  assert.equal(rows.reduce((a,r)=>a+r.physical_words,0),baseline.tails.length);
  return {population,profiles:baseline.tails.length,search_states:rows.reduce((a,r)=>a+r.states,0)};
}
if(process.argv[1]===fileURLToPath(import.meta.url))console.log(JSON.stringify(verify(Number(process.argv[2]))));
