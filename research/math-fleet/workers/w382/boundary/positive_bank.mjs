import assert from 'node:assert/strict';
import {readFileSync} from 'node:fs';
import {fileURLToPath} from 'node:url';
import {physicalWords as physical} from '../census/physical_words.mjs';
import {popcount} from './prefix_maxima.mjs';
import {exactCap23} from './raw_split.mjs';
import {coreSolver} from './positive_suffix.mjs';

function supportBank(population,rounds,salt,already,initial,notifyProgress){
  const N=population===21?8281508:265779, blocks=Math.ceil(N/32);
  const words=new Float64Array(N),planes=Array.from({length:45},()=>new Uint32Array(blocks));
  const remaining=new Uint32Array(blocks);remaining.fill(0xffffffff);
  if(N%32)remaining[blocks-1]=2**(N%32)-1;
  let index=0;
  physical(population,w=>{
    words[index]=w;const b=index>>>5,flag=1<<(index&31);
    let lo=w|0,hi=Math.floor(w/2**32);
    for(;lo;lo&=lo-1)planes[31-Math.clz32(lo&-lo)][b]|=flag;
    for(;hi;hi&=hi-1)planes[63-Math.clz32(hi&-hi)][b]|=flag;
    index++;
  });
  if(index!==N)throw Error('truncated population');
  function take(core){
    const bits=[];for(let j=0;j<45;j++)if(Math.floor(core/2**j)%2)bits.push(planes[j]);
    let total=0,fresh=0;
    for(let b=0;b<blocks;b++){
      let m=0xffffffff;for(const p of bits)m&=p[b];
      total+=popcount(m);fresh+=popcount(remaining[b]&m);remaining[b]&=~m;
    }
    return {total,fresh};
  }
  let covered=0;for(const row of already){const c=take(row.core);covered+=c.fresh;}
  if(covered!==initial)throw Error('prior coverage mismatch');
  let seed=salt>>>0;
  const solve=coreSolver(population,exactCap23()),order=Array.from({length:45},(_,i)=>i),found=[];
  for(let k=0;k<rounds&&covered<N;k++){
    seed=(Math.imul(seed,1664525)+1013904223)>>>0;
    let i=seed%N;while(!((remaining[i>>>5]>>>(i&31))&1))i=(i+1)%N;
    const row=solve.core(words[i],order),hit=take(row.core);
    if(!hit.fresh)throw Error('selected uncovered source not captured');
    covered+=hit.fresh;found.push({...row,source_index:i,individual:hit.total,newly_covered:hit.fresh,cumulative:covered});
    if(notifyProgress)notifyProgress(found,covered);
  }
  return {population,seed:salt,physical_inputs:N,prior_covered:initial,covered,rows:found};
}

export {supportBank};
if(process.argv[1]===fileURLToPath(import.meta.url)){
  const pop=Number(process.argv[2]);
  assert([21,22].includes(pop));
  const read=path=>JSON.parse(readFileSync(new URL(path,import.meta.url)));
  const manifest=read('positive-bank/manifest.json');
  const start=read('direct/positive-first.json');
  const prior=pop===21?start.cores.slice():[];
  let covered=pop===21?start.distinct_census_count:0;
  for(const file of manifest[String(pop)]){
    const expected=read('positive-bank/'+file);
    const result=supportBank(pop,expected.rows.length,expected.seed,prior,covered);
    assert.deepEqual(result,expected);
    prior.push(...result.rows);covered=result.covered;
    console.log(JSON.stringify({population:pop,file,covered,cores:prior.length}));
  }
}
