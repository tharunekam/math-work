import assert from 'node:assert/strict';
import {readFileSync} from 'node:fs';
import {exactOpposites} from './hypergraph.mjs';
import {ascendingOpposites} from './ascending.mjs';
const read=n=>JSON.parse(readFileSync(new URL(n,import.meta.url),'utf8'));
const prior=read('../parity/even14.json'),expected=read('classification.json');
let pending=prior.words.slice(),maxima=[],maximizers=[],report=[];
for(let goal=17;pending.length;goal--){
  if(goal<14)throw Error('missing maximum');
  const a=exactOpposites(pending,goal),b=ascendingOpposites(pending,goal);
  for(let i=0;i<a.length;i++){
    assert.deepEqual(a[i].answers,b[i].answers);
    if(!a[i].count)continue;
    maxima.push({left:a[i].word,right_max:goal,attainers:a[i].count});
    if(goal===16)for(const w of a[i].answers)maximizers.push({left:a[i].word,right:w,whole:(BigInt(a[i].word)+(BigInt(w)<<45n)).toString()});
  }
  report.push([goal,pending.length,b.reduce((n,r)=>n+r.nodes,0)]);
  pending=a.filter(r=>!r.count).map(r=>r.word);
}
maxima.sort((a,b)=>a.left-b.left);
assert.deepEqual(maxima,expected.right_capacities);assert.deepEqual(maximizers,expected.maximizers);
assert.deepEqual(report,expected.second_enumeration);
console.log(JSON.stringify({left:maxima.length,maximum:39,witnesses:maximizers.length,searches:report}));
