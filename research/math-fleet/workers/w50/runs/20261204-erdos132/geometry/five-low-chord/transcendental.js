'use strict';
const {lowChordLiftModel,lowChordLiftWords}=require('./lifted-words.js');
const {probeLowChordPlanes}=require('./plane-probes.js');
const {lowChordProbeClique}=require('./probe-clique.js');
const {certifyLowChordLifts}=require('./exact-lifts.js');
const assert=require('node:assert/strict');
function enumerate() {
  return [[6,1],[7,1],[7,2],[7,3]].map(([order,gap])=>{
    const M=lowChordLiftModel(order,gap),R=lowChordLiftWords(M),rows=probeLowChordPlanes(M,R);
    const lift=certifyLowChordLifts(order,gap,M,R,rows);
    const sizes=rows.filter(q=>q.probe).map(q=>lowChordProbeClique(M,q.probe));
    assert.equal(R.independent+R.constant+R.univ.length+Array.from(R.planes.values()).reduce((n,q)=>n+q.length,0),32768);
    const maximum=Math.max(lift.freeBound,5+Math.max(...sizes));
    assert.ok(maximum<17);
    return {order,gap,prime:M.prime,independent:R.independent,inconsistent:R.constant,universal:R.univ.length,
      planes:rows.length,...lift,largestProbeClique:Math.max(...sizes),maximum};
  });
}
module.exports={enumerate};
if(require.main===module)console.log(JSON.stringify(enumerate(),null,2));
