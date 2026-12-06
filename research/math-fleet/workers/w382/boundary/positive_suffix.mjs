import assert from 'node:assert/strict';
import {readFileSync} from 'node:fs';
import {fileURLToPath} from 'node:url';
import {popcount} from './prefix_maxima.mjs';
import {exactCap23} from './raw_split.mjs';
import {dynamicMiddle} from './dynamic_suffix.mjs';
import {lastBlock} from './complete_suffix.mjs';
import {physicalWords} from '../census/physical_words.mjs';

function coreSolver(population,capacity) {
  const finish=lastBlock(capacity);
  const scan=dynamicMiddle(population,capacity,(w,q,m,k)=>finish(w,q,m,k));
  function rejects(word){
    try{scan.check(word);return {rejected:true};}
    catch(err){
      const prefix='physical 41-site witness: ';
      if(!String(err.message).startsWith(prefix))throw err;
      const [w,q,r]=err.message.slice(prefix.length).split(',').map(Number);
      if(w!==word||popcount(q)+popcount(r)!==41-population)throw Error('invalid demand witness');
      witnessValid(word,q,r);return {rejected:false,q,r};
    }
  }
  function witnessValid(w,q,r){
    const x=BigInt(w)|(BigInt(q)<<45n)|(BigInt(r)<<67n);
    for(let d=1n;3n*d<90n;d++)if(x&(x>>d)&(x>>(2n*d))&(x>>(3n*d)))throw Error('invalid physical witness');
  }
  function core(word,order){
    let minimal=word;const witnesses=[];
    if(!rejects(word).rejected)throw Error('unbounded original word');
    for(const site of order)if(Math.floor(minimal/2**site)%2){
      const trial=minimal-2**site,test=rejects(trial);
      if(test.rejected)minimal=trial;else witnesses.push([site,test.q,test.r]);
    }
    if(!rejects(minimal).rejected)throw Error('invalid minimal support');
    for(const [site,q,r] of witnesses){
      if(Math.floor(minimal/2**site)%2!==1)throw Error('bad necessity witness');
      witnessValid(minimal-2**site,q,r);
    }
    return {source:word,core:minimal,size:popcount(minimal|0)+popcount(Math.floor(minimal/2**32)),witnesses};
  }
  return {core,rejects};
}

export {coreSolver};
if(process.argv[1]===fileURLToPath(import.meta.url)){
  const plan=JSON.parse(readFileSync(new URL('direct/positive-first.json',import.meta.url)));
  const solver=coreSolver(plan.population,exactCap23());
  const counts=plan.cores.map(()=>0);
  for(const row of plan.cores)assert.deepEqual(solver.core(row.source,plan.order),row);
  let any=0;
  physicalWords(plan.population,w=>{
    const low=w|0,high=Math.floor(w/2**32);let hits=0;
    for(let i=0;i<plan.cores.length;i++){
      const mask=plan.cores[i].core,a=mask|0,b=Math.floor(mask/2**32);
      if((low&a)===a && (high&b)===b){counts[i]++;hits++;}
    }
    if(hits)any++;
  });
  assert.deepEqual(counts,plan.individual_census_counts);
  assert.equal(any,plan.distinct_census_count);
  console.log(JSON.stringify({counts,distinct:any}));
}
