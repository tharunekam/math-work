'use strict';
const assert = require('node:assert/strict');
const {models}=require('./pasch-cone-fillings.cjs');
const pts=Array.from({length:13},(_,i)=>i);
function splitCliques(model) {
  const split=pts.map(()=>Array(13).fill(false));
  for (const a of pts) for(let b=0;b<a;b++) {
    const c=model.op[a][b],u=pts.find(y=>![a,b,c].includes(y)),orbit=[u];
    for(let i=0;i<orbit.length;i++)for(const center of [a,b]){
      const v=model.op[center][orbit[i]];
      if(!orbit.includes(v))orbit.push(v);
    }
    assert.ok([4,6,10].includes(orbit.length));
    split[a][b]=split[b][a]=orbit.length!==10;
  }
  const counts={};
  for(let mask=1;mask<8192;mask++) {
    const s=pts.filter(x=>mask>>x&1);
    if(s.every((a,i)=>s.slice(0,i).every(b=>split[a][b])))counts[s.length]=(counts[s.length]||0)+1;
  }
  return counts;
}
const cliques=models.map(splitCliques);
assert.deepEqual(cliques,[{1:13,2:39,3:26},{1:13,2:24,3:2}]);
const q=11, psl=q**3*(q**3-1)*(q**2-1);
assert.equal(psl,212427600);
assert.ok(psl%13!==0);
console.log(JSON.stringify({cliques,projectiveGroupOrder:psl,orderModulo13:psl%13},null,2));
