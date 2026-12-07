'use strict';
const assert=require('node:assert/strict');
const {models,choose}=require('./pasch-cone-fillings.cjs');
const {sourceFactors}=require('./coupled-pasch-marks.cjs');
const m=models[0],local=sourceFactors(m), pairs=new Set(), cases=new Map();
for(const f of local.tables) {
  for(const pair of choose(f.ids,2)) {
    const key=pair.join(',');assert.ok(!pairs.has(key));pairs.add(key);
  }
  for(let code=0;code<256;code++)if(f.values[code]>=0) {
    const mark=f.ids.map((id,j)=>m.lines[id][((code>>(2*j))&3)-1]);
    const s=mark.filter(x=>x!==undefined).length,d=f.values[code];let c=0;
    for(const [i,j] of choose([0,1,2,3],2)) {
      const p=m.lines[f.ids[i]].find(x=>m.lines[f.ids[j]].includes(x));
      assert.notEqual(p,undefined);
      if(mark[i]!==undefined && mark[j]!==undefined && (mark[i]===p)!==(mark[j]===p))c++;
    }
    assert.ok(2*s<=4+c+4*d);
    const k=[s,d].join(',');
    if(!cases.has(k))cases.set(k,new Set());cases.get(k).add(c);
  }
}
assert.equal(pairs.size,78);
const rows=[...cases].map(([k,values])=>({s:+k.split(',')[0],d:+k.split(',')[1],c:[...values].sort((a,b)=>a-b)}))
  .sort((a,b)=>a.s-b.s||a.d-b.d);
console.log(JSON.stringify({distinctCoveredLinePairs:pairs.size,localCases:rows,
  zeroDoubleMeanSquareCutoff:[143,2],zeroDoubleVarianceCutoff:[117,4],
  twoExtremeTypeProfilesRequireDoubledQuadrangles:78*2926},null,2));
