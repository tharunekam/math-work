'use strict';
const {searchTwoFree}=require('./search.cjs');
function classify(shards){const {free,cap,patterns:M}=shards[0];if(shards.length!==M)throw Error('missing anchor');const high=Math.max(...shards.map(r=>r.high)),top=shards.find(r=>r.high===high).best;let count=0n,pairs=0,states=0;for(const [i,q]of shards.entries()){if(q.first!==i||q.stop!==i+1||q.free!==free||q.cap!==cap||q.horizon<=high||(q.successes[high+1]||0)!==0)throw Error('missing or incomplete shard');count+=BigInt(q.higherSpecifications);pairs+=q.successes[high]||0;states+=q.states}if(count!==BigInt(M)**7n)throw Error('configurations');let v=Array(high+1).fill(0n);v[0]=1n;for(let k=1;k<=9;k++){const word=top.rows[k-1],period=k===1||k===free?null:top.higherPeriods[k-2],t=v.slice();if(word.length!==Math.floor(high/k))throw Error('length');if(period&&(period.length>cap||period[0]!==1))throw Error('period');for(let j=1;j<=word.length;j++){const sign=word[j-1]==='+'?1:-1;if(period&&sign!==period[j%period.length])throw Error('period mismatch');for(let n=j*k;n<=high;n++)t[n]+=BigInt(sign)*v[n-j*k]}v=t}if(v.some(x=>x< -1n||x>1n))throw Error('integer witness');return {free:[1,free],cap,shards:M,specifications:String(count),trieStates:states,maximumUnshifted:high,firstUnavoidableShifted:high+10,maximizers:pairs,witness:top,exactCoefficients:v.map(Number)}}
const assert=require('node:assert/strict');
const results=[];
for(const [cap,free] of [[3,2],...[2,3,4,5,6,7,8,9].map(f=>[4,f])]){
 const source=require('./cap-'+cap+'-free-'+free+'.json');
 if(process.argv.includes('--full'))for(const old of source){const q=searchTwoFree(cap,old.horizon,free,old.first,old.stop);assert.deepEqual({...old,anchor:free===2?3:2},q);}
 results.push(classify(source));
}
assert.deepEqual(results,require('./classification.json'));
console.log(JSON.stringify(results.map(r=>({free:r.free,cap:r.cap,maximum:r.maximumUnshifted,maximizers:r.maximizers}))));
