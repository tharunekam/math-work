'use strict';
const assert=require('node:assert/strict');
const {models,range}=require('./pasch-cone-fillings.cjs');
const {sourceFactors,maximum}=require('./coupled-pasch-marks.cjs');
const m=models[0], local=sourceFactors(m), result=[];
for(const [low,high,want] of [[-1,-1,[0,0]],[1,-1,[13,0]],[-1,1,[0,11]],[1,3,[11,11]]]) {
  const w=maximum(local,(_,d)=>d===3?high:low,400);
  assert.equal(w.D,0);
  assert.deepEqual([w.r-w.h,w.h],want);
  result.push({lowMarked:w.r-w.h,highMarked:w.h,marks:w.marks});
}
// At a cyclic line of local Pasch degree d, exactly 3d exterior roots
// make the second line touch. Every fixed endpoint occurs d times.
for(const [i,l] of m.lines.entries()) {
  const d=local.degree[i], roots=new Set(), endpoints=new Map(l.map(p=>[p,0]));
  for(const z of range(13).filter(x=>!l.includes(x))) {
    const neg=l.map(x=>m.op[z][x]);
    for(let v=0;v<3;v++) {
      const other=[0,1,2].filter(j=>j!==v);
      if(m.op[neg[other[0]]][neg[other[1]]]!==l[v])continue;
      assert.ok(!roots.has(z));roots.add(z);endpoints.set(l[v],endpoints.get(l[v])+1);
    }
  }
  assert.equal(roots.size,3*d);assert.ok([...endpoints.values()].every(n=>n===d));
}
console.log(JSON.stringify({meanMarked:[78,5],meanHighRange:[[15,2],[117,10]],
  zeroDoubleRequiresMeanSquareAtMost:[155,2],zeroDoubleRequiresVarianceAtMost:[141,4],
  zeroDoubleCornerAssignments:result},null,2));
