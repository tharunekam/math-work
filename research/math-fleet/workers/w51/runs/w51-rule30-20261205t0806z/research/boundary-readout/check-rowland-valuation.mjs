import assert from 'node:assert/strict';
import {readFile} from 'node:fs/promises';

export function replayRightRuns(limit) {
  let row=1n;
  const dyadic=[], counts=[], tests=[];
  for(let d=1;d<=limit;d++) {
    const white=(~row)&(-~row);
    const length=white.toString(2).length-1;
    const next=row^((row<<1n)|(row<<2n));
    const correction=next^1n;
    const first=(correction&-correction).toString(2).length-1;
    if(first!==length)throw Error('Rightmost run and first mismatch disagree');
    const order=31-Math.clz32(d&-d);
    if(d===2**order)dyadic[order]=length;
    if(length!==dyadic[order])throw Error('Odd-multiplier identity failed');
    counts[order]=(counts[order]||0)+1;
    if(d<=64)tests.push(length);
    row=next;
  }
  for(let j=1;j<dyadic.length;j++)if(dyadic[j]<=dyadic[j-1])throw Error('Dyadic records are not increasing');
  return {rows:limit,index:"OEIS a(d) is the length of the black run at the right edge of singleton generation d-1, with d>=1",dyadic,counts,first64:tests};
}

const prior=JSON.parse(await readFile(new URL('./rowland-valuation-prior-art.json',import.meta.url),'utf8'));
assert.deepEqual(replayRightRuns(prior.replay.rows),prior.replay);
console.log(JSON.stringify({rows:prior.replay.rows,dyadic:prior.replay.dyadic}));
